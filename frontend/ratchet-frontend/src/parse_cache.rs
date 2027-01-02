//! Header/body split parse cache (rattle-inspired).
//!
//! Rattle's parser skips function bodies (`parse_file`
//! parses items, `parse_body` is called on demand), so
//! bodies are the unit of incrementality. Here: a file is
//! split into top-level items by a lightweight lexer; fn
//! bodies (free, impl, trait, inline-mod nested) are
//! blanked in a header source that preserves every byte
//! position (body bytes become spaces, newlines kept), so
//! syn spans in the header parse are exact. Bodies are
//! stored in a per-file fragment on disk keyed by file
//! content hash; a warm emit syn-parses only headers and
//! materializes a body only when codegen actually needs
//! it (cache miss). A fragment is stored only after
//! validation against a full syn parse of the same file
//! (item structure, fn identities, body hashes), so a
//! splitter misunderstanding is an honest cache miss,
//! never a silent miscompile. Disable with
//! RATCHET_FRONTEND_NO_PARSE_CACHE=1.

use crate::hash::{fast_hash, FastHasher};
use quote::ToTokens;
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub const PARSE_CACHE_VERSION: u32 = 4;

/// Where a lazy body text lives.
#[derive(Clone, Debug)]
pub enum BodySource {
    Text(Rc<str>),
    /// Byte range inside a fragment file on disk; read
    /// only when the body is materialized.
    Fragment { path: PathBuf, offset: u64, len: u64 },
}

#[derive(Clone, Debug)]
pub struct BodyInfo {
    pub hash: u64,
    /// Line of the body brace (1-based), for span-faithful
    /// materialization.
    pub line: usize,
    pub source: BodySource,
    /// Generic-argument const expr texts inside the body
    /// (turbofish specialization scan), exact from the
    /// validating full parse.
    pub turbo: Vec<String>,
    /// Sorted distinct identifiers in the body: stub
    /// render dependency selection needs body idents
    /// without materializing (or even reading) the body.
    pub idents: Vec<String>,
}

impl BodyInfo {
    pub fn text(&self) -> Result<String, String> {
        match &self.source {
            BodySource::Text(t) => Ok(t.to_string()),
            BodySource::Fragment { path, offset, len } => {
                use std::io::{Read, Seek, SeekFrom};
                let mut f = std::fs::File::open(path)
                    .map_err(|e| format!("open parse fragment {}: {e}", path.display()))?;
                f.seek(SeekFrom::Start(*offset))
                    .map_err(|e| format!("seek parse fragment: {e}"))?;
                let mut buf = vec![0u8; *len as usize];
                f.read_exact(&mut buf)
                    .map_err(|e| format!("read parse fragment: {e}"))?;
                String::from_utf8(buf).map_err(|e| format!("parse fragment utf8: {e}"))
            }
        }
    }

    /// Parse the body into a syn Block with line numbers
    /// preserved (newline padding).
    pub fn materialize(&self) -> Result<syn::Block, String> {
        let text = self.text()?;
        let padded = format!("{}{}", "\n".repeat(self.line.saturating_sub(1)), text);
        syn::parse_str::<syn::Block>(&padded)
            .map_err(|e| format!("materialize body at line {}: {e}", self.line))
    }
}

/// Identity of a fn body: name + sig-ident position.
/// Positions are exact in both header and full parses;
/// duplicates with different hashes are ambiguity and the
/// caller falls back to a full parse.
pub type BodyKey = (String, usize, usize);

#[derive(Clone, Debug)]
pub struct BodyEntry {
    pub container: String,
    pub info: BodyInfo,
}

#[derive(Clone)]
pub struct FileFragment {
    pub header_src: String,
    /// Token hash of the header items, computed once at
    /// fragment build and persisted with the fragment, so
    /// header_hash is body-length-insensitive in one-shot
    /// emits too (not just resident sessions) without
    /// re-tokenizing every header on every emit.
    pub header_token_hash: u64,
    pub bodies: Vec<(BodyKey, BodyEntry)>,
}

// Resident-session memos (serve/watch only; see
// resident.rs): fragments and parsed header items keyed
// by the same content hashes as the disk fragment cache,
// so a warm session emit skips fragment file reads and
// header syn parses for unchanged files.
thread_local! {
    static FRAG_MEMO: std::cell::RefCell<
        crate::resident::BoundedMemo<(PathBuf, PathBuf, u64), Rc<FileFragment>>,
    > = std::cell::RefCell::new(crate::resident::BoundedMemo::new(512, 64 << 20));
    static HEADER_ITEMS_MEMO: std::cell::RefCell<
        crate::resident::BoundedMemo<(PathBuf, u64), Rc<Vec<syn::Item>>>,
    > = std::cell::RefCell::new(crate::resident::BoundedMemo::new(512, 64 << 20));
}

fn fragment_approx_bytes(frag: &FileFragment) -> usize {
    frag.header_src.len()
        + frag
            .bodies
            .iter()
            .map(|(_, e)| match &e.info.source {
                BodySource::Text(t) => t.len() + 128,
                BodySource::Fragment { len, .. } => *len as usize + 128,
            })
            .sum::<usize>()
        + 4096
}

pub fn load_fragment_memo(cache_dir: &Path, canon: &Path, file_hash: u64) -> Option<FileFragment> {
    if !crate::resident::enabled() {
        return load_fragment(cache_dir, canon, file_hash);
    }
    let key = (cache_dir.to_path_buf(), canon.to_path_buf(), file_hash);
    if let Some(f) = FRAG_MEMO.with(|m| m.borrow_mut().get(&key)) {
        return Some((*f).clone());
    }
    let frag = load_fragment(cache_dir, canon, file_hash)?;
    FRAG_MEMO.with(|m| {
        let bytes = fragment_approx_bytes(&frag);
        m.borrow_mut().insert(key, Rc::new(frag.clone()), bytes);
    });
    Some(frag)
}

pub fn note_fragment(cache_dir: &Path, canon: &Path, file_hash: u64, frag: &FileFragment) {
    if crate::resident::enabled() {
        FRAG_MEMO.with(|m| {
            m.borrow_mut().insert(
                (cache_dir.to_path_buf(), canon.to_path_buf(), file_hash),
                Rc::new(frag.clone()),
                fragment_approx_bytes(frag),
            );
        });
    }
}

/// Token hash of header items: whitespace-insensitive, so
/// a body edit that only changes blanked-body length keeps
/// the same header hash (header_src itself does not).
/// Item start lines are included: definition-site
/// locations (KDB) embed them, so a body edit that shifts
/// later items by a line is a header change.
pub fn compute_header_token_hash(items: &[syn::Item]) -> u64 {
    use syn::spanned::Spanned as _;
    let mut h = FastHasher::new();
    for item in items {
        h.write_u64(item.span().start().line as u64);
        h.write_str(&item.to_token_stream().to_string());
    }
    h.finish()
}

/// Parsed header items for (canon, header_src), memoized
/// in resident mode. None = header parse failed (caller
/// falls back to full parse, as before).
pub fn header_items(canon: &Path, header_src: &str) -> Option<Vec<syn::Item>> {
    if crate::resident::enabled() {
        let key = (canon.to_path_buf(), fast_hash(header_src.as_bytes()));
        if let Some(items) = HEADER_ITEMS_MEMO.with(|m| m.borrow_mut().get(&key)) {
            return Some((*items).clone());
        }
        let file = syn::parse_file(header_src).ok()?;
        HEADER_ITEMS_MEMO.with(|m| {
            // syn items are several times the source size.
            let bytes = header_src.len().saturating_mul(4) + 4096;
            m.borrow_mut().insert(key, Rc::new(file.items.clone()), bytes);
        });
        return Some(file.items);
    }
    syn::parse_file(header_src).ok().map(|f| f.items)
}

pub fn cache_enabled() -> bool {
    std::env::var_os("RATCHET_FRONTEND_NO_PARSE_CACHE").is_none()
}

/// Fragment storage dir: shared across output dirs
/// ($XDG_CACHE_HOME or ~/.cache, ratchet-frontend/parse,
/// like the expand/module caches), so a fresh output dir
/// still parses headers only instead of full-parsing
/// every file (~3s on Nova TB). Fragments are keyed by
/// canonical path + file content hash and validated
/// against a full syn parse at build; decode re-checks
/// version, file hash, and checksum, so sharing carries
/// the same trust as the per-output cache did. Override
/// with RATCHET_FRONTEND_PARSE_CACHE_DIR; disable sharing
/// (per-output dir) with
/// RATCHET_FRONTEND_NO_SHARED_PARSE_CACHE=1.
fn fragment_dir(cache_dir: &Path) -> PathBuf {
    if std::env::var_os("RATCHET_FRONTEND_NO_SHARED_PARSE_CACHE").is_none() {
        if let Some(d) = std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DIR") {
            return PathBuf::from(d);
        }
        if let Some(x) = std::env::var_os("XDG_CACHE_HOME") {
            if !x.is_empty() {
                return PathBuf::from(x).join("ratchet-frontend/parse");
            }
        }
        if let Some(h) = std::env::var_os("HOME") {
            if !h.is_empty() {
                return PathBuf::from(h).join(".cache/ratchet-frontend/parse");
            }
        }
    }
    cache_dir.join("parse")
}

fn fragment_path(cache_dir: &Path, canon: &Path, file_hash: u64) -> PathBuf {
    let mut h = FastHasher::new();
    h.write_str(&canon.to_string_lossy());
    // Per-content files: a toggle edit (A->B->A) hits the
    // retained fragment instead of re-splitting/re-parsing
    // the file after a session restart.
    fragment_dir(cache_dir)
        .join(format!("{:016x}_{file_hash:016x}.frag", h.finish()))
}

fn legacy_fragment_path(cache_dir: &Path, canon: &Path) -> PathBuf {
    let mut h = FastHasher::new();
    h.write_str(&canon.to_string_lossy());
    cache_dir
        .join("parse")
        .join(format!("{:016x}.frag", h.finish()))
}

/// Load a fragment for `canon` if it matches `file_hash`.
pub fn load_fragment(cache_dir: &Path, canon: &Path, file_hash: u64) -> Option<FileFragment> {
    let path = fragment_path(cache_dir, canon, file_hash);
    if let Ok(data) = std::fs::read(&path) {
        if let Some(frag) = decode_fragment(&data, file_hash, &path) {
            return Some(frag);
        }
    }
    let legacy = legacy_fragment_path(cache_dir, canon);
    let data = std::fs::read(&legacy).ok()?;
    decode_fragment(&data, file_hash, &legacy)
}

/// Build (and store) a fragment for a file that was just
/// full-parsed into `full_items`. Returns the fragment
/// (bodies in memory) or None if the splitter disagrees
/// with syn in any way (honest miss; caller uses the full
/// parse it already has).
pub fn build_fragment(
    cache_dir: Option<&Path>,
    canon: &Path,
    src: &str,
    file_hash: u64,
    full_items: &[syn::Item],
) -> Option<FileFragment> {
    let t0 = std::time::Instant::now();
    let split = match split_file(src) {
        Some(v) => v,
        None => {
            if std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DEBUG").is_some() {
                eprintln!("parse-cache miss (split): {}", canon.display());
            }
            return None;
        }
    };
    let t_split = t0.elapsed();
    // Validate against syn: header items must match full
    // items in kind, name, signatures, and all non-body
    // tokens (recursive through inline mods).
    let header_file = syn::parse_file(&split.header_src).ok()?;
    let t_header = t0.elapsed();
    if !items_match(&header_file.items, full_items) {
        if std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DEBUG").is_some() {
            eprintln!("parse-cache miss (items_match): {}", canon.display());
        }
        return None;
    }
    let t_match = t0.elapsed();
    // Body identities/hashes from syn must match splitter.
    let mut syn_bodies: Vec<(BodyKey, String, u64, Vec<String>, Vec<String>)> = Vec::new();
    collect_syn_bodies(full_items, &mut syn_bodies);
    if syn_bodies.len() != split.bodies.len() {
        if std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DEBUG").is_some() {
            eprintln!("parse-cache miss (body count {} vs {}): {}", syn_bodies.len(), split.bodies.len(), canon.display());
        }
        return None;
    }
    let mut turbo_by_key: std::collections::HashMap<BodyKey, Vec<String>> = Default::default();
    let mut idents_by_key: std::collections::HashMap<BodyKey, Vec<String>> = Default::default();
    for (key, _container, hash, turbo, idents) in &syn_bodies {
        turbo_by_key.insert(key.clone(), turbo.clone());
        idents_by_key.insert(key.clone(), idents.clone());
        let _ = hash;
    }
    let syn_by_key: std::collections::HashMap<&BodyKey, u64> =
        syn_bodies.iter().map(|(k, _, h, _, _)| (k, *h)).collect();
    let mut bodies = Vec::new();
    for b in &split.bodies {
        let key = (b.name.clone(), b.line, b.col);
        if syn_by_key.get(&key) != Some(&b.hash) {
            if std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DEBUG").is_some() {
                eprintln!("parse-cache miss (body key/hash {:?} split {:016x} syn {:?}): {}", key, b.hash, syn_by_key.get(&key), canon.display());
            }
            return None;
        }
        bodies.push((
            key.clone(),
            BodyEntry {
                container: b.container.clone(),
                info: BodyInfo {
                    hash: b.hash,
                    line: b.body_line,
                    source: BodySource::Text(Rc::from(b.text.as_str())),
                    turbo: turbo_by_key.get(&key).cloned().unwrap_or_default(),
                    idents: idents_by_key.get(&key).cloned().unwrap_or_default(),
                },
            },
        ));
    }
    if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() && t0.elapsed().as_secs_f64() > 0.05 {
        eprintln!("timing fragment {} split {:.3} header {:.3} match {:.3} bodies {:.3}", canon.display(), t_split.as_secs_f64(), (t_header-t_split).as_secs_f64(), (t_match-t_header).as_secs_f64(), (t0.elapsed()-t_match).as_secs_f64());
    }
    let frag = FileFragment {
        header_token_hash: compute_header_token_hash(&header_file.items),
        header_src: split.header_src,
        bodies,
    };
    if let Some(dir) = cache_dir {
        let _ = store_fragment(dir, canon, file_hash, &frag);
    }
    Some(frag)
}

fn attrs_hash(attrs: &[syn::Attribute]) -> u64 {
    let mut h = FastHasher::new();
    for a in attrs {
        hash_token_stream(&mut h, a.to_token_stream());
    }
    h.finish()
}

fn tok_hash<T: ToTokens>(t: &T) -> u64 {
    let mut h = FastHasher::new();
    hash_token_stream(&mut h, t.to_token_stream());
    h.finish()
}

fn sig_hash(attrs: &[syn::Attribute], vis: Option<&syn::Visibility>, sig: &syn::Signature) -> u64 {
    let mut h = FastHasher::new();
    for a in attrs {
        hash_token_stream(&mut h, a.to_token_stream());
    }
    if let Some(v) = vis {
        hash_token_stream(&mut h, v.to_token_stream());
    }
    hash_token_stream(&mut h, sig.to_token_stream());
    h.finish()
}

/// Structural equality of header vs full items, ignoring
/// fn bodies (blank in header, real in full).
fn items_match(header: &[syn::Item], full: &[syn::Item]) -> bool {
    if header.len() != full.len() {
        return false;
    }
    header.iter().zip(full.iter()).all(|(h, f)| item_match(h, f))
}

fn item_match(h: &syn::Item, f: &syn::Item) -> bool {
    use syn::Item::*;
    match (h, f) {
        (Fn(a), Fn(b)) => sig_hash(&a.attrs, Some(&a.vis), &a.sig) == sig_hash(&b.attrs, Some(&b.vis), &b.sig),
        (Impl(a), Impl(b)) => {
            if attrs_hash(&a.attrs) != attrs_hash(&b.attrs)
                || tok_hash(&a.generics) != tok_hash(&b.generics)
                || tok_hash(&a.self_ty) != tok_hash(&b.self_ty)
                || a.trait_.is_some() != b.trait_.is_some()
                || a.items.len() != b.items.len()
            {
                return false;
            }
            if let (Some((_, pa, _)), Some((_, pb, _))) = (&a.trait_, &b.trait_) {
                if tok_hash(pa) != tok_hash(pb) {
                    return false;
                }
            }
            a.items.iter().zip(b.items.iter()).all(|(x, y)| match (x, y) {
                (syn::ImplItem::Fn(fa), syn::ImplItem::Fn(fb)) => {
                    sig_hash(&fa.attrs, Some(&fa.vis), &fa.sig)
                        == sig_hash(&fb.attrs, Some(&fb.vis), &fb.sig)
                }
                _ => tok_hash(x) == tok_hash(y),
            })
        }
        (Trait(a), Trait(b)) => {
            if a.ident != b.ident
                || attrs_hash(&a.attrs) != attrs_hash(&b.attrs)
                || tok_hash(&a.generics) != tok_hash(&b.generics)
                || a.items.len() != b.items.len()
            {
                return false;
            }
            a.items.iter().zip(b.items.iter()).all(|(x, y)| match (x, y) {
                (syn::TraitItem::Fn(fa), syn::TraitItem::Fn(fb)) => {
                    sig_hash(&fa.attrs, None, &fa.sig) == sig_hash(&fb.attrs, None, &fb.sig)
                        && fa.default.is_some() == fb.default.is_some()
                }
                _ => tok_hash(x) == tok_hash(y),
            })
        }
        (Mod(a), Mod(b)) => {
            if a.ident != b.ident || attrs_hash(&a.attrs) != attrs_hash(&b.attrs) {
                return false;
            }
            match (&a.content, &b.content) {
                (Some((_, ai)), Some((_, bi))) => items_match(ai, bi),
                (None, None) => true,
                _ => false,
            }
        }
        _ => tok_hash(h) == tok_hash(f),
    }
}

struct TurboCollector {
    exprs: Vec<String>,
}
impl<'ast> syn::visit::Visit<'ast> for TurboCollector {
    fn visit_generic_argument(&mut self, arg: &'ast syn::GenericArgument) {
        if let syn::GenericArgument::Const(e) = arg {
            self.exprs.push(e.to_token_stream().to_string());
        }
        syn::visit::visit_generic_argument(self, arg);
    }
    fn visit_path_segment(&mut self, seg: &'ast syn::PathSegment) {
        // Record `Name::<args>` / `Name<args>` segments
        // (prefixed `seg:`) so generic-struct
        // specialization can collect instantiations that
        // appear only in bodies (`Packer::<2>::new()` in a
        // plain method), without materializing the body.
        if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
            if !ab.args.is_empty() {
                self.exprs
                    .push(format!("seg:{}", seg.to_token_stream()));
            }
        }
        syn::visit::visit_path_segment(self, seg);
    }
}

pub fn body_token_hash(block: &syn::Block) -> u64 {
    let mut h = FastHasher::new();
    hash_token_stream(&mut h, block.to_token_stream());
    h.finish()
}

pub fn hash_token_stream(h: &mut FastHasher, ts: proc_macro2::TokenStream) {
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Group(g) => {
                h.write_u64(g.delimiter() as u64 + 1);
                hash_token_stream(h, g.stream());
                h.write_u64(0xff);
            }
            proc_macro2::TokenTree::Ident(id) => h.write_str(&id.to_string()),
            proc_macro2::TokenTree::Punct(p) => {
                // No spacing: syn-constructed tokens and
                // lexed tokens differ in joint/alone marks.
                h.write_u64(p.as_char() as u64);
            }
            proc_macro2::TokenTree::Literal(l) => h.write_str(&l.to_string()),
        }
    }
}

fn collect_idents_ts(ts: proc_macro2::TokenStream, out: &mut Vec<String>) {
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Group(g) => collect_idents_ts(g.stream(), out),
            proc_macro2::TokenTree::Ident(id) => out.push(id.to_string()),
            _ => {}
        }
    }
}

fn collect_syn_bodies(
    items: &[syn::Item],
    out: &mut Vec<(BodyKey, String, u64, Vec<String>, Vec<String>)>,
) {
    fn push(
        out: &mut Vec<(BodyKey, String, u64, Vec<String>, Vec<String>)>,
        container: &str,
        sig: &syn::Signature,
        block: &syn::Block,
    ) {
        let pos = sig.ident.span().start();
        let mut tc = TurboCollector { exprs: Vec::new() };
        syn::visit::Visit::visit_block(&mut tc, block);
        let mut idents: Vec<String> = Vec::new();
        collect_idents_ts(block.to_token_stream(), &mut idents);
        idents.sort();
        idents.dedup();
        out.push((
            (sig.ident.to_string(), pos.line, pos.column),
            container.to_string(),
            body_token_hash(block),
            tc.exprs,
            idents,
        ));
    }
    for item in items {
        match item {
            syn::Item::Fn(f) => push(out, "", &f.sig, &f.block),
            syn::Item::Impl(imp) => {
                let container = match &*imp.self_ty {
                    syn::Type::Path(tp) => tp
                        .path
                        .segments
                        .last()
                        .map(|s| s.ident.to_string())
                        .unwrap_or_default(),
                    _ => String::new(),
                };
                for ii in &imp.items {
                    if let syn::ImplItem::Fn(f) = ii {
                        push(out, &container, &f.sig, &f.block);
                    }
                }
            }
            syn::Item::Trait(t) => {
                for ti in &t.items {
                    if let syn::TraitItem::Fn(f) = ti {
                        if let Some(b) = &f.default {
                            push(out, &t.ident.to_string(), &f.sig, b);
                        }
                    }
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_syn_bodies(sub, out);
                }
            }
            _ => {}
        }
    }
}

// ---------- fragment serialization ----------

fn put_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn put_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn put_str(buf: &mut Vec<u8>, s: &str) {
    put_u64(buf, s.len() as u64);
    buf.extend_from_slice(s.as_bytes());
}

fn store_fragment(
    cache_dir: &Path,
    canon: &Path,
    file_hash: u64,
    frag: &FileFragment,
) -> Result<(), String> {
    let path = fragment_path(cache_dir, canon, file_hash);
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("mkdir parse cache: {e}"))?;
    }
    let mut buf = Vec::new();
    buf.extend_from_slice(b"HBFRAG01");
    put_u32(&mut buf, PARSE_CACHE_VERSION);
    put_u64(&mut buf, file_hash);
    put_str(&mut buf, &frag.header_src);
    put_u64(&mut buf, frag.header_token_hash);
    put_u64(&mut buf, frag.bodies.len() as u64);
    for ((name, line, col), entry) in &frag.bodies {
        put_str(&mut buf, name);
        put_u64(&mut buf, *line as u64);
        put_u64(&mut buf, *col as u64);
        put_str(&mut buf, &entry.container);
        put_u64(&mut buf, entry.info.hash);
        put_u64(&mut buf, entry.info.line as u64);
        put_u64(&mut buf, entry.info.turbo.len() as u64);
        for t in &entry.info.turbo {
            put_str(&mut buf, t);
        }
        put_u64(&mut buf, entry.info.idents.len() as u64);
        for t in &entry.info.idents {
            put_str(&mut buf, t);
        }
        let text = entry.info.text()?;
        put_str(&mut buf, &text);
    }
    let checksum = fast_hash(&buf);
    put_u64(&mut buf, checksum);
    static TMP_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let tmp = path.with_extension(format!(
        "frag.tmp{}-{}",
        crate::hash::process_id(),
        TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::write(&tmp, &buf).map_err(|e| format!("write parse fragment: {e}"))?;
    std::fs::rename(&tmp, &path).map_err(|e| format!("rename parse fragment: {e}"))?;
    // Bound growth from retained per-content fragments.
    if let Some(parent) = path.parent() {
        if let Ok(rd) = std::fs::read_dir(parent) {
            let mut files: Vec<(std::time::SystemTime, PathBuf)> = rd
                .flatten()
                .filter_map(|e| {
                    let md = e.metadata().ok()?;
                    if md.is_file() {
                        Some((
                            md.modified()
                                .unwrap_or(std::time::SystemTime::UNIX_EPOCH),
                            e.path(),
                        ))
                    } else {
                        None
                    }
                })
                .collect();
            if files.len() > 8192 {
                files.sort_by_key(|(t, _)| *t);
                for (_, p) in &files[..files.len() - 8192] {
                    let _ = std::fs::remove_file(p);
                }
            }
        }
    }
    Ok(())
}

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let s = self.data.get(self.pos..self.pos + n)?;
        self.pos += n;
        Some(s)
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn str(&mut self) -> Option<String> {
        let n = self.u64()? as usize;
        String::from_utf8(self.take(n)?.to_vec()).ok()
    }
    /// Returns (offset, len) of a length-prefixed string
    /// without copying it.
    fn str_range(&mut self) -> Option<(u64, u64)> {
        let n = self.u64()?;
        let offset = self.pos as u64;
        self.take(n as usize)?;
        Some((offset, n))
    }
}

fn decode_fragment(data: &[u8], file_hash: u64, path: &Path) -> Option<FileFragment> {
    if data.len() < 8 {
        return None;
    }
    let (payload, tail) = data.split_at(data.len() - 8);
    let checksum = u64::from_le_bytes(tail.try_into().ok()?);
    if fast_hash(payload) != checksum {
        return None;
    }
    let mut r = Reader { data: payload, pos: 0 };
    if r.take(8)? != b"HBFRAG01" {
        return None;
    }
    if r.u32()? != PARSE_CACHE_VERSION {
        return None;
    }
    if r.u64()? != file_hash {
        return None;
    }
    let header_src = r.str()?;
    let header_token_hash = r.u64()?;
    let n = r.u64()? as usize;
    let mut bodies = Vec::with_capacity(n);
    for _ in 0..n {
        let name = r.str()?;
        let line = r.u64()? as usize;
        let col = r.u64()? as usize;
        let container = r.str()?;
        let hash = r.u64()?;
        let body_line = r.u64()? as usize;
        let nt = r.u64()? as usize;
        let mut turbo = Vec::with_capacity(nt);
        for _ in 0..nt {
            turbo.push(r.str()?);
        }
        let ni = r.u64()? as usize;
        let mut idents = Vec::with_capacity(ni);
        for _ in 0..ni {
            idents.push(r.str()?);
        }
        let (offset, len) = r.str_range()?;
        bodies.push((
            (name, line, col),
            BodyEntry {
                container,
                info: BodyInfo {
                    hash,
                    line: body_line,
                    source: BodySource::Fragment {
                        path: path.to_path_buf(),
                        offset,
                        len,
                    },
                    turbo,
                    idents,
                },
            },
        ));
    }
    if r.pos != payload.len() {
        return None;
    }
    Some(FileFragment { header_src, header_token_hash, bodies })
}

// ---------- lexer / splitter ----------

#[derive(Clone, Debug)]
enum Tok {
    Ident(String),
    Punct(char),
    Literal,
    Group(u8, Vec<Tree>), // delimiter byte: ( [ {
}

#[derive(Clone, Debug)]
struct Tree {
    tok: Tok,
    start: usize,
    end: usize,
    line: usize,
    col: usize,
}

struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
    line_start: usize,
}

impl<'a> Lexer<'a> {
    fn col(&self, pos: usize) -> usize {
        // syn/proc-macro2 columns are byte offsets for
        // ASCII; validation against syn rejects fragments
        // where this diverges (non-ASCII before a fn name).
        pos - self.line_start
    }
    fn bump(&mut self) {
        if self.pos < self.src.len() {
            if self.src[self.pos] == b'\n' {
                self.line += 1;
                self.line_start = self.pos + 1;
            }
            self.pos += 1;
        }
    }
    fn bump_n(&mut self, n: usize) {
        for _ in 0..n {
            self.bump();
        }
    }
    fn peek(&self, off: usize) -> u8 {
        self.src.get(self.pos + off).copied().unwrap_or(0)
    }

    fn skip_ws_comments(&mut self) -> Option<()> {
        loop {
            match self.peek(0) {
                b' ' | b'\t' | b'\r' | b'\n' => self.bump(),
                b'/' if self.peek(1) == b'/' => {
                    while self.pos < self.src.len() && self.peek(0) != b'\n' {
                        self.bump();
                    }
                }
                b'/' if self.peek(1) == b'*' => {
                    // Block comment, nested. Doc comments
                    // (///, /**) are attributes to syn but
                    // stay in the header text either way.
                    let mut depth = 0usize;
                    loop {
                        if self.pos >= self.src.len() {
                            return None;
                        }
                        if self.peek(0) == b'/' && self.peek(1) == b'*' {
                            depth += 1;
                            self.bump_n(2);
                        } else if self.peek(0) == b'*' && self.peek(1) == b'/' {
                            depth -= 1;
                            self.bump_n(2);
                            if depth == 0 {
                                break;
                            }
                        } else {
                            self.bump();
                        }
                    }
                }
                _ => return Some(()),
            }
        }
    }

    /// If at a string/char/raw-string literal start,
    /// consume it and return true.
    fn lex_literal(&mut self) -> Option<bool> {
        let start = self.pos;
        let b = self.peek(0);
        // Raw string: r#*"..."#* , br#*, cr#*
        let raw_prefix = if b == b'r' && (self.peek(1) == b'"' || self.peek(1) == b'#') {
            Some(1)
        } else if (b == b'b' || b == b'c')
            && self.peek(1) == b'r'
            && (self.peek(2) == b'"' || self.peek(2) == b'#')
        {
            Some(2)
        } else {
            None
        };
        if let Some(prefix) = raw_prefix {
            let mut i = self.pos + prefix;
            let mut hashes = 0usize;
            while self.src.get(i) == Some(&b'#') {
                hashes += 1;
                i += 1;
            }
            if self.src.get(i) == Some(&b'"') {
                self.bump_n(i - self.pos + 1);
                loop {
                    if self.pos >= self.src.len() {
                        return None;
                    }
                    if self.peek(0) == b'"'
                        && (0..hashes).all(|k| self.peek(1 + k) == b'#')
                    {
                        self.bump_n(1 + hashes);
                        return Some(true);
                    }
                    self.bump();
                }
            }
            // r#ident raw identifier, handled by ident path.
            if prefix == 1 && hashes == 1 {
                return Some(false);
            }
            return None;
        }
        // Plain / byte / C string.
        if b == b'"' || ((b == b'b' || b == b'c') && self.peek(1) == b'"') {
            if b != b'"' {
                self.bump();
            }
            self.bump(); // opening quote
            loop {
                match self.peek(0) {
                    0 => return None,
                    b'\\' => self.bump_n(2),
                    b'"' => {
                        self.bump();
                        return Some(true);
                    }
                    _ => self.bump(),
                }
            }
        }
        // Char / byte char.
        if b == b'\'' || (b == b'b' && self.peek(1) == b'\'') {
            let q = if b == b'b' { self.pos + 1 } else { self.pos };
            // Char literal: 'x', '\n', '\u{..}', '\''.
            // Lifetime: 'a not followed by closing quote.
            let mut i = q + 1;
            if self.src.get(i) == Some(&b'\\') {
                i += 1;
                match self.src.get(i) {
                    Some(b'u') => {
                        i += 1;
                        if self.src.get(i) == Some(&b'{') {
                            while i < self.src.len() && self.src[i] != b'}' {
                                i += 1;
                            }
                            i += 1;
                        }
                    }
                    Some(_) => i += 1,
                    None => return None,
                }
            } else {
                // One (possibly multi-byte) char.
                if i >= self.src.len() {
                    return None;
                }
                let end = (i + 4).min(self.src.len());
                let s = std::str::from_utf8(&self.src[i..end]).ok()?;
                let ch = s.chars().next()?;
                if ch == '\'' {
                    return Some(false);
                }
                i += ch.len_utf8();
            }
            if self.src.get(i) == Some(&b'\'') {
                self.bump_n(i + 1 - start);
                return Some(true);
            }
            return Some(false); // lifetime
        }
        Some(false)
    }

    fn lex_trees(&mut self, close: Option<u8>) -> Option<Vec<Tree>> {
        let mut out = Vec::new();
        loop {
            self.skip_ws_comments()?;
            if self.pos >= self.src.len() {
                if close.is_some() {
                    return None;
                }
                return Some(out);
            }
            let start = self.pos;
            let line = self.line;
            let col = self.col(start);
            let b = self.peek(0);
            if let Some(c) = close {
                if b == c {
                    return Some(out);
                }
            }
            match b {
                b'(' | b'[' | b'{' => {
                    let close_b = match b {
                        b'(' => b')',
                        b'[' => b']',
                        _ => b'}',
                    };
                    self.bump();
                    let inner = self.lex_trees(Some(close_b))?;
                    // consume closer
                    if self.peek(0) != close_b {
                        return None;
                    }
                    self.bump();
                    out.push(Tree {
                        tok: Tok::Group(b, inner),
                        start,
                        end: self.pos,
                        line,
                        col,
                    });
                }
                b')' | b']' | b'}' => return None,
                _ => {
                    if self.lex_literal()? {
                        out.push(Tree {
                            tok: Tok::Literal,
                            start,
                            end: self.pos,
                            line,
                            col,
                        });
                        continue;
                    }
                    // Raw identifier r#name.
                    if b == b'r' && self.peek(1) == b'#' && is_ident_start(self.peek(2)) {
                        self.bump_n(2);
                        let id_start = self.pos;
                        while is_ident_cont(self.peek(0)) {
                            self.bump();
                        }
                        let name = String::from_utf8_lossy(&self.src[id_start..self.pos])
                            .to_string();
                        out.push(Tree {
                            tok: Tok::Ident(name),
                            start,
                            end: self.pos,
                            line,
                            col,
                        });
                        continue;
                    }
                    if is_ident_start(b) || b >= 0x80 {
                        // Bounded slice: idents are short;
                        // validating the rest of a multi-MB
                        // generated file per ident is O(n^2).
                        let mut end = (self.pos + 256).min(self.src.len());
                        while end > self.pos && (self.src[end - 1] & 0xC0) == 0x80 {
                            end -= 1;
                        }
                        if end > self.pos && self.src[end - 1] >= 0xC0 {
                            end -= 1;
                        }
                        let s = std::str::from_utf8(&self.src[self.pos..end]).ok()?;
                        let mut chars = s.char_indices();
                        let mut end = 0;
                        for (i, ch) in &mut chars {
                            if ch == '_' || ch.is_alphanumeric() {
                                end = i + ch.len_utf8();
                            } else {
                                break;
                            }
                        }
                        if end == 0 {
                            return None;
                        }
                        let name = s[..end].to_string();
                        self.bump_n(end);
                        out.push(Tree {
                            tok: Tok::Ident(name),
                            start,
                            end: self.pos,
                            line,
                            col,
                        });
                        continue;
                    }
                    if b.is_ascii_digit() {
                        while {
                            let c = self.peek(0);
                            c.is_ascii_alphanumeric()
                                || c == b'_'
                                || (c == b'.' && self.peek(1).is_ascii_digit())
                        } {
                            self.bump();
                        }
                        out.push(Tree {
                            tok: Tok::Literal,
                            start,
                            end: self.pos,
                            line,
                            col,
                        });
                        continue;
                    }
                    if b == b'\'' && is_ident_start(self.peek(1)) {
                        // Lifetime.
                        self.bump();
                        let id_start = self.pos;
                        while is_ident_cont(self.peek(0)) {
                            self.bump();
                        }
                        let name = format!(
                            "'{}",
                            String::from_utf8_lossy(&self.src[id_start..self.pos])
                        );
                        out.push(Tree {
                            tok: Tok::Ident(name),
                            start,
                            end: self.pos,
                            line,
                            col,
                        });
                        continue;
                    }
                    self.bump();
                    out.push(Tree {
                        tok: Tok::Punct(b as char),
                        start,
                        end: self.pos,
                        line,
                        col,
                    });
                }
            }
        }
    }
}

fn is_ident_start(b: u8) -> bool {
    b == b'_' || b.is_ascii_alphabetic()
}
fn is_ident_cont(b: u8) -> bool {
    b == b'_' || b.is_ascii_alphanumeric()
}

struct SplitBody {
    container: String,
    name: String,
    line: usize,
    col: usize,
    body_line: usize,
    hash: u64,
    text: String,
}

struct SplitFile {
    header_src: String,
    bodies: Vec<SplitBody>,
}

/// Keywords that start an item whose brace group ends it.
fn item_kind(trees: &[Tree]) -> Option<&'static str> {
    let mut i = 0;
    while i < trees.len() {
        match &trees[i].tok {
            // Attribute: # [ ... ]
            Tok::Punct('#') => {
                i += 1;
                if matches!(trees.get(i).map(|t| &t.tok), Some(Tok::Group(b'[', _))) {
                    i += 1;
                }
            }
            Tok::Ident(id) => match id.as_str() {
                "fn" => return Some("fn"),
                "impl" => return Some("impl"),
                "trait" => return Some("trait"),
                "mod" => return Some("mod"),
                "struct" => return Some("struct"),
                "enum" => return Some("enum"),
                "union" => return Some("union"),
                "const" => {
                    // const fn vs const item.
                    if matches!(trees.get(i + 1).map(|t| &t.tok), Some(Tok::Ident(n)) if n == "fn")
                    {
                        return Some("fn");
                    }
                    return Some("const");
                }
                "static" | "type" | "use" => return Some("semi"),
                "extern" => {
                    // extern block or extern fn.
                    for t in &trees[i + 1..] {
                        if let Tok::Ident(n) = &t.tok {
                            if n == "fn" {
                                return Some("fn");
                            }
                            if n == "crate" {
                                return Some("semi");
                            }
                        }
                    }
                    return Some("extern");
                }
                "macro_rules" => return Some("macro"),
                "pub" | "async" | "unsafe" | "default" | "final" | "abstract" | "override" => {
                    i += 1;
                }
                _ => {
                    // Macro invocation: ident ! group
                    if matches!(trees.get(i + 1).map(|t| &t.tok), Some(Tok::Punct('!'))) {
                        return Some("macro");
                    }
                    // Path-qualified macro: a :: b ! group
                    let mut j = i;
                    loop {
                        if matches!(trees.get(j + 1).map(|t| &t.tok), Some(Tok::Punct(':')))
                            && matches!(trees.get(j + 2).map(|t| &t.tok), Some(Tok::Punct(':')))
                            && matches!(trees.get(j + 3).map(|t| &t.tok), Some(Tok::Ident(_)))
                        {
                            j += 3;
                        } else {
                            break;
                        }
                    }
                    if j > i
                        && matches!(trees.get(j + 1).map(|t| &t.tok), Some(Tok::Punct('!')))
                    {
                        return Some("macro");
                    }
                    return None;
                }
            },
            Tok::Punct(_) | Tok::Literal | Tok::Group(_, _) => return None,
        }
    }
    None
}

/// Split a token-tree sequence into items. Each item is a
/// slice of trees; returns None on anything unexpected.
fn split_items(trees: &[Tree]) -> Option<Vec<&[Tree]>> {
    let mut items = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < trees.len() {
        match &trees[i].tok {
            Tok::Punct(';') => {
                items.push(&trees[start..=i]);
                i += 1;
                start = i;
            }
            Tok::Group(b'{', _) => {
                let kind = item_kind(&trees[start..i]);
                let has_eq = trees[start..i]
                    .iter()
                    .any(|t| matches!(t.tok, Tok::Punct('=')));
                // Const-generic default / const expr brace
                // (`= { N + 1 }`, `<{ N }>`): not a body.
                let prev_is_expr = i > start
                    && matches!(trees[i - 1].tok, Tok::Punct('=') | Tok::Punct('<'));
                let ends = if prev_is_expr {
                    false
                } else { match kind {
                    Some("fn" | "impl" | "trait" | "mod" | "enum" | "struct" | "union"
                        | "macro" | "extern") => true,
                    Some("const" | "semi") => false,
                    _ => !has_eq,
                } };
                if ends {
                    // Optional trailing ; for macro items.
                    let mut end = i;
                    if kind == Some("macro")
                        && matches!(trees.get(i + 1).map(|t| &t.tok), Some(Tok::Punct(';')))
                    {
                        end = i + 1;
                    }
                    items.push(&trees[start..=end]);
                    i = end + 1;
                    start = i;
                } else {
                    i += 1;
                }
            }
            _ => i += 1,
        }
    }
    if start < trees.len() {
        // Trailing tokens that form no item (inner attrs
        // are consumed as their own item via ; or group;
        // anything else is unexpected).
        let rest = &trees[start..];
        let only_attrs = rest.iter().all(|t| {
            matches!(t.tok, Tok::Punct('#') | Tok::Punct('!') | Tok::Group(b'[', _))
        });
        if !only_attrs {
            return None;
        }
        items.push(rest);
    }
    Some(items)
}

fn fn_name(item: &[Tree]) -> Option<&Tree> {
    let mut seen_fn = false;
    for t in item {
        if let Tok::Ident(id) = &t.tok {
            if seen_fn {
                return Some(t);
            }
            if id == "fn" {
                seen_fn = true;
            }
        }
    }
    None
}

/// Best-effort container name for an impl/trait item
/// (identity is name+position; container is a hint).
fn container_name(item: &[Tree], kind: &str) -> String {
    if kind == "trait" {
        let mut seen = false;
        for t in item {
            if let Tok::Ident(id) = &t.tok {
                if seen {
                    return id.clone();
                }
                if id == "trait" {
                    seen = true;
                }
            }
        }
        return String::new();
    }
    // impl: after `for` if present, else after `impl`
    // (skipping a leading <...> generic list).
    let mut idx = None;
    for (i, t) in item.iter().enumerate() {
        if let Tok::Ident(id) = &t.tok {
            if id == "for" {
                idx = Some(i + 1);
                break;
            }
        }
    }
    let mut i = match idx {
        Some(i) => i,
        None => {
            let mut i = 0;
            while i < item.len() {
                if matches!(&item[i].tok, Tok::Ident(id) if id == "impl") {
                    i += 1;
                    break;
                }
                i += 1;
            }
            // Skip <...> generics.
            if matches!(item.get(i).map(|t| &t.tok), Some(Tok::Punct('<'))) {
                let mut depth = 0i32;
                while i < item.len() {
                    match &item[i].tok {
                        Tok::Punct('<') => depth += 1,
                        Tok::Punct('>') => {
                            depth -= 1;
                            if depth == 0 {
                                i += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
            }
            i
        }
    };
    // Path: take last segment before <, (, or brace.
    let mut name = String::new();
    while i < item.len() {
        match &item[i].tok {
            Tok::Ident(id) => {
                name = id.clone();
                i += 1;
            }
            Tok::Punct(':') => i += 1,
            _ => break,
        }
    }
    name
}

fn process_items(
    trees: &[Tree],
    src: &str,
    header: &mut [u8],
    bodies: &mut Vec<SplitBody>,
) -> Option<()> {
    for item in split_items(trees)? {
        let kind = item_kind(item);
        // The item's brace group, if it ends with one.
        let brace = item.iter().rposition(|t| matches!(t.tok, Tok::Group(b'{', _)));
        match kind {
            Some("fn") => {
                let bi = brace?;
                if bi != item.len() - 1 {
                    return None;
                }
                let name_tree = fn_name(item)?;
                let name = match &name_tree.tok {
                    Tok::Ident(id) => id.clone(),
                    _ => return None,
                };
                blank_body(&item[bi], src, header, bodies, String::new(), name, name_tree)?;
            }
            Some("impl" | "trait" | "mod") => {
                if let Some(bi) = brace {
                    if bi != item.len() - 1 {
                        return None;
                    }
                    let container = container_name(item, kind.unwrap());
                    if let Tok::Group(_, inner) = &item[bi].tok {
                        process_container_items(inner, src, header, bodies, &container, kind.unwrap())?;
                    }
                }
                // mod foo; / trait without body: nothing.
            }
            _ => {}
        }
    }
    Some(())
}

fn process_container_items(
    trees: &[Tree],
    src: &str,
    header: &mut [u8],
    bodies: &mut Vec<SplitBody>,
    container: &str,
    kind: &str,
) -> Option<()> {
    for item in split_items(trees)? {
        let ikind = item_kind(item);
        let brace = item.iter().rposition(|t| matches!(t.tok, Tok::Group(b'{', _)));
        match ikind {
            Some("fn") => {
                if let Some(bi) = brace {
                    if bi != item.len() - 1 {
                        return None;
                    }
                    let name_tree = fn_name(item)?;
                    let name = match &name_tree.tok {
                        Tok::Ident(id) => id.clone(),
                        _ => return None,
                    };
                    blank_body(
                        &item[bi],
                        src,
                        header,
                        bodies,
                        container.to_string(),
                        name,
                        name_tree,
                    )?;
                }
                // Trait fn declaration without body: keep.
            }
            Some("impl" | "trait" | "mod") if kind == "mod" => {
                if let Some(bi) = brace {
                    if bi != item.len() - 1 {
                        return None;
                    }
                    let sub = container_name(item, ikind.unwrap());
                    if let Tok::Group(_, inner) = &item[bi].tok {
                        process_container_items(inner, src, header, bodies, &sub, ikind.unwrap())?;
                    }
                }
            }
            _ => {}
        }
    }
    Some(())
}

fn blank_body(
    brace: &Tree,
    src: &str,
    header: &mut [u8],
    bodies: &mut Vec<SplitBody>,
    container: String,
    name: String,
    name_tree: &Tree,
) -> Option<()> {
    let text = src.get(brace.start..brace.end)?.to_string();
    // Token hash must match syn's body_token_hash: lex the
    // body text with proc-macro2 and hash its token trees.
    let ts: proc_macro2::TokenStream = text.parse().ok()?;
    let mut h = FastHasher::new();
    hash_token_stream(&mut h, ts);
    let hash = h.finish();
    bodies.push(SplitBody {
        container,
        name,
        line: name_tree.line,
        col: name_tree.col,
        body_line: brace.line,
        hash,
        text,
    });
    // Blank in header, preserving length and newlines so
    // every span position is unchanged.
    for i in brace.start..brace.end {
        if header[i] != b'\n' {
            header[i] = b' ';
        }
    }
    header[brace.start] = b'{';
    header[brace.end - 1] = b'}';
    Some(())
}

fn split_file(src: &str) -> Option<SplitFile> {
    // Shebang / inner attrs are preserved verbatim in the
    // header; the lexer treats #! as puncts and the item
    // splitter keeps attr-only trailing items.
    let mut lexer = Lexer {
        src: src.as_bytes(),
        pos: 0,
        line: 1,
        line_start: 0,
    };
    let trees = match lexer.lex_trees(None) {
        Some(t) => t,
        None => {
            if std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DEBUG").is_some() {
                eprintln!("parse-cache split lex fail at byte {} line {}", lexer.pos, lexer.line);
            }
            return None;
        }
    };
    let mut header = src.as_bytes().to_vec();
    let mut bodies = Vec::new();
    if process_items(&trees, src, &mut header, &mut bodies).is_none() {
        if std::env::var_os("RATCHET_FRONTEND_PARSE_CACHE_DEBUG").is_some() {
            eprintln!("parse-cache split process fail bodies {}", bodies.len());
        }
        return None;
    }
    let header_src = String::from_utf8(header).ok()?;
    Some(SplitFile { header_src, bodies })
}

#[cfg(test)]
mod turbo_segment_tests {
    use super::TurboCollector;

    #[test]
    fn records_generic_path_segments() {
        let block: syn::Block = syn::parse_str(
            "{ let mut p = Packer::<2>::new(); let q: Unpacker<1> = f(); p.put(1, 2); }",
        )
        .unwrap();
        let mut tc = TurboCollector { exprs: Vec::new() };
        syn::visit::Visit::visit_block(&mut tc, &block);
        assert!(
            tc.exprs.iter().any(|e| e.starts_with("seg:") && e.contains("Packer")),
            "exprs: {:?}",
            tc.exprs
        );
        assert!(
            tc.exprs.iter().any(|e| e.starts_with("seg:") && e.contains("Unpacker")),
            "exprs: {:?}",
            tc.exprs
        );
        // Const generic arguments are still recorded bare.
        assert!(tc.exprs.iter().any(|e| e == "2"), "exprs: {:?}", tc.exprs);
    }
}
