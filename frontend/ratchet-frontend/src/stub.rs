use crate::codegen;
use crate::hash::{FastMap, FastSet};
use crate::codegen::CodegenOutput;
use crate::layouts::{rust_type, LayoutPlan};
use crate::model::{ActionDef, ActionKind, HelperDef, Model, SelfKind, SrcLoc, StructDef};
use crate::types::Ty;
use proc_macro2::TokenStream;
use quote::{quote, ToTokens};
use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};
use std::path::Path;
use std::time::Instant;
use syn::parse::Parser;

/// Path of the `ratchet` crate the generated stub depends
/// on. `RATCHET_FRONTEND_RATCHET_PATH` overrides (browser/
/// WASI hosts, vendored sources); otherwise derived from
/// the frontend's own manifest dir, lexically normalized
/// so `..` components do not escape a WASI preopen, and
/// canonicalized when the host filesystem allows it.
fn ratchet_crate_path() -> std::path::PathBuf {
    if let Some(p) = std::env::var_os("RATCHET_FRONTEND_RATCHET_PATH") {
        return std::path::PathBuf::from(p);
    }
    let joined = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../crates/ratchet");
    let mut norm = std::path::PathBuf::new();
    for c in joined.components() {
        match c {
            std::path::Component::ParentDir => {
                norm.pop();
            }
            std::path::Component::CurDir => {}
            other => norm.push(other.as_os_str()),
        }
    }
    norm.canonicalize().unwrap_or(norm)
}

fn attr_tokens(attr: &syn::Attribute) -> TokenStream {
    match &attr.meta {
        syn::Meta::List(l) => l.tokens.clone(),
        _ => TokenStream::new(),
    }
}


/// Append a token stream without an intermediate String
/// allocation (stub render writes ~19 MB of tokens).
fn push_tokens(out: &mut String, ts: &TokenStream) {
    use std::fmt::Write as _;
    let _ = write!(out, "{ts}");
}

fn write_if_changed(path: &Path, content: &str) -> Result<(), String> {
    if crate::resident::written_matches(path, content) {
        return Ok(());
    }
    if std::fs::read_to_string(path).map(|old| old == content).unwrap_or(false) {
        crate::resident::note_written(path, content);
        return Ok(());
    }
    std::fs::write(path, content).map_err(|e| format!("write {}: {e}", path.display()))?;
    crate::resident::note_written(path, content);
    Ok(())
}

/// Quote one path for a GNU ld / LLD response file: whitespace
/// separates entries, double quotes group, backslash escapes
/// inside quotes.
fn rsp_quote(path: &Path) -> String {
    let s = path.to_string_lossy();
    if s.chars().any(|c| c.is_whitespace() || c == '"' || c == '\\') {
        format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
    } else {
        s.into_owned()
    }
}

/// Touch every tests/**/*.rs (and src/main.rs / examples/*.rs
/// if present) so cargo relinks final binaries against changed
/// objects without recompiling the stub lib crate. Touching
/// src/lib.rs would recompile the whole stub, defeating the
/// response file; a lib-only crate has no final binary to
/// relink, and the next bin/test/example link picks the
/// objects up through the stable link arg.
fn touch_relink_sources(out_dir: &Path) {
    fn touch(path: &Path) {
        if let Ok(f) = std::fs::OpenOptions::new().write(true).open(path) {
            let _ = f.set_modified(std::time::SystemTime::now());
        }
    }
    fn walk(dir: &Path) {
        if let Ok(rd) = std::fs::read_dir(dir) {
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    walk(&p);
                } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
                    touch(&p);
                }
            }
        }
    }
    walk(&out_dir.join("tests"));
    walk(&out_dir.join("examples"));
    let main_rs = out_dir.join("src/main.rs");
    if main_rs.exists() {
        touch(&main_rs);
    }
}

const MANIFEST_VERSION: u32 = 8;
// 53: canonical tuple destructure rewriting in retained
// bodies (tuple args, pure-ret tuples, container-of-tuple
// for loops; stub text changes under the same hashes).
// 64: pure::Type::method UFCS conversion in retained
// bodies; cl_pure plain methods collected in core emit.
const STUB_MODULE_CACHE_VERSION: &str = "64-loc1";

fn model_shape_hash(model: &Model) -> u64 {
    use std::fmt::Write as _;
    let mut s = String::new();
    for (name, sd) in &model.structs {
        let _ = write!(
            s,
            "S{}|{}|{}|{}|{}|{}|{}|",
            name,
            sd.is_component,
            sd.rust_name,
            sd.rust_path,
            sd.is_generic,
            sd.type_params.join(","),
            sd.const_params.join(",")
        );
        for f in &sd.fields {
            let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
        }
    }
    for (name, ed) in &model.enums {
        let _ = write!(
            s,
            "E{}|{}|{}|{}|",
            name,
            ed.rust_path,
            ed.is_generic,
            ed.type_params.join(",")
        );
        for v in &ed.variants {
            let _ = write!(s, "{v};");
        }
        for (v, ts) in &ed.variant_fields {
            let _ = write!(s, "{v}:");
            for t in ts {
                let _ = write!(s, "{},", t.key());
            }
        }
    }
    for (name, c) in &model.consts {
        let _ = write!(s, "C{}:{}:{}:{};", name, c.ty.key(), c.value, c.value_known);
    }
    for inst in &model.instantiations {
        let _ = write!(
            s,
            "I{}|{}|{}|",
            inst.comp_name,
            inst.mangled,
            inst.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(",")
        );
        for (n, t, v) in &inst.const_args {
            let _ = write!(s, "{}:{}={},", n, t.key(), v);
        }
    }
    for (name, c) in &model.components {
        let _ = write!(
            s,
            "K{}|{}|{}|{}|{}|{}|{}|{}|",
            name,
            c.module_path.join("::"),
            c.rust_path,
            c.rust_name,
            c.synth,
            c.is_generic,
            c.type_params.join(","),
            c.const_params.join(",")
        );
        for f in &c.fields {
            let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
        }
        for a in &c.actions {
            let _ = write!(
                s,
                "{}:{:?}:{:?}:{}:{};",
                a.name,
                a.kind,
                a.self_kind,
                a.args
                    .iter()
                    .map(|(n, t)| format!("{n}:{}", t.key()))
                    .collect::<Vec<_>>()
                    .join(","),
                a.ret.key()
            );
        }
    }
    for (name, h) in &model.helper_fns {
        let _ = write!(
            s,
            "H{}|{:?}|{}|{}|{}|",
            name,
            h.module,
            h.is_generic,
            h.ret.key(),
            h.args
                .iter()
                .map(|(n, t)| format!("{n}:{}", t.key()))
                .collect::<Vec<_>>()
                .join(",")
        );
    }
    for (name, hs) in &model.helper_overloads {
        let _ = write!(s, "O{}|", name);
        for h in hs {
            let _ = write!(
                s,
                "{:?}:{}:{}:{}|",
                h.module,
                h.is_generic,
                h.ret.key(),
                h.args
                    .iter()
                    .map(|(n, t)| format!("{n}:{}", t.key()))
                    .collect::<Vec<_>>()
                    .join(",")
            );
        }
    }
    for f in &model.plain_fns {
        let _ = write!(s, "F{};", f);
    }
    crate::hash::fast_hash_str(&s)
}

fn cg_helper_hash(cg: &CodegenOutput) -> u64 {
    let mut keys: Vec<&String> = cg.compiled_helpers.keys().collect();
    keys.sort();
    let mut insts: Vec<&str> = cg
        .helper_instances
        .iter()
        .map(|i| i.wrapper_name.as_str())
        .collect();
    insts.sort();
    let mut s = String::new();
    for k in keys {
        s.push_str(k);
        s.push('|');
    }
    for i in insts {
        s.push_str(i);
        s.push('|');
    }
    // Fallback sets decide whether action/plain bodies are
    // retained as rustc fallbacks in module text, so they
    // must key the module cache too.
    let mut fb: Vec<&String> = cg.fallback_actions.iter().collect();
    fb.sort();
    for i in fb {
        s.push_str("A:");
        s.push_str(i);
        s.push('|');
    }
    let mut fb: Vec<&String> = cg.fallback_plain_methods.iter().collect();
    fb.sort();
    for i in fb {
        s.push_str("P:");
        s.push_str(i);
        s.push('|');
    }
    crate::hash::fast_hash_str(&s)
}

fn collect_idents(ts: TokenStream, out: &mut FastSet<String>) {
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Group(g) => collect_idents(g.stream(), out),
            proc_macro2::TokenTree::Ident(id) => {
                out.insert(id.to_string());
            }
            _ => {}
        }
    }
}

/// Precomputed module tree index: children, item indices,
/// per-module source hashes, and components by module, all
/// in one pass. Previously every module re-scanned all
/// module_items (children, own items, source hash, cl_pure
/// check) and dispatch generation re-scanned all
/// components per module: O(modules x items).
struct ModuleIndex {
    children: FastMap<Vec<String>, Vec<String>>,
    items: FastMap<Vec<String>, Vec<usize>>,
    source_hash: FastMap<Vec<String>, u64>,
    subtree_hash: FastMap<Vec<String>, u64>,
    struct_item_names: FastSet<String>,
    comps_by_module: FastMap<Vec<String>, Vec<String>>,
    /// Identifiers mentioned in each module's own items:
    /// the dependency names for the per-module patch cache
    /// key (see DepHashes).
    idents: FastMap<Vec<String>, FastSet<String>>,
}

impl ModuleIndex {
    fn build(model: &Model) -> Self {
        let mut children: FastMap<Vec<String>, Vec<String>> = FastMap::default();
        let mut items: FastMap<Vec<String>, Vec<usize>> = FastMap::default();
        let mut hashers: FastMap<Vec<String>, crate::hash::FastHasher> = FastMap::default();
        let mut struct_item_names: FastSet<String> = FastSet::default();
        let mut idents: FastMap<Vec<String>, FastSet<String>> = FastMap::default();
        let mut scratch = String::new();
        for (idx, (path, item)) in model.module_items.iter().enumerate() {
            items.entry(path.clone()).or_default().push(idx);
            for depth in 0..path.len() {
                let parent = path[..depth].to_vec();
                let child = &path[depth];
                let entry = children.entry(parent).or_default();
                if !entry.contains(child) {
                    entry.push(child.clone());
                }
            }
            let h = hashers.entry(path.clone()).or_default();
            hash_item_source(
                h,
                item,
                model,
                &mut scratch,
                idents.entry(path.clone()).or_default(),
            );
            if let syn::Item::Struct(s) = item {
                struct_item_names.insert(s.ident.to_string());
            }
        }
        // Modules with no direct items still need entries.
        let mut all_paths: Vec<Vec<String>> = children.keys().cloned().collect();
        all_paths.push(Vec::new());
        for (parent, cs) in &children {
            for c in cs {
                let mut cp = parent.clone();
                cp.push(c.clone());
                all_paths.push(cp);
            }
        }
        let source_hash: FastMap<Vec<String>, u64> = hashers
            .into_iter()
            .map(|(p, h)| (p, h.finish()))
            .collect();
        fn subtree(
            path: &[String],
            children: &FastMap<Vec<String>, Vec<String>>,
            source_hash: &FastMap<Vec<String>, u64>,
            memo: &mut FastMap<Vec<String>, u64>,
        ) -> u64 {
            if let Some(v) = memo.get(path) {
                return *v;
            }
            let mut h = crate::hash::FastHasher::new();
            for seg in path {
                h.write_str(seg);
            }
            h.write_u64(source_hash.get(path).copied().unwrap_or(0));
            if let Some(cs) = children.get(path) {
                for c in cs {
                    let mut cp = path.to_vec();
                    cp.push(c.clone());
                    h.write_u64(subtree(&cp, children, source_hash, memo));
                }
            }
            let v = h.finish();
            memo.insert(path.to_vec(), v);
            v
        }
        let mut subtree_hash: FastMap<Vec<String>, u64> = FastMap::default();
        for p in &all_paths {
            subtree(p, &children, &source_hash, &mut subtree_hash);
        }
        let mut comps_by_module: FastMap<Vec<String>, Vec<String>> = FastMap::default();
        for comp in model.components.values() {
            comps_by_module
                .entry(comp.module_path.clone())
                .or_default()
                .push(comp.name.clone());
        }
        ModuleIndex {
            children,
            items,
            source_hash,
            subtree_hash,
            struct_item_names,
            comps_by_module,
            idents,
        }
    }

    fn children_of(&self, path: &[String]) -> &[String] {
        self.children.get(path).map(|v| v.as_slice()).unwrap_or(&[])
    }
}

/// Per-name dependency hashes for the patched module-text
/// cache. Previously the module cache key included the
/// global model shape + codegen hashes, so any shape/const/
/// fallback change anywhere invalidated every module's
/// patched text (signature-miss render re-patched all ~108
/// Nova modules, ~3s with expand cache warm). Now each
/// module's key hashes only model/codegen entries named by
/// identifiers in its own items (plus components defined in
/// the module and type names in their fields/actions).
/// Entries are registered under every name a module could
/// reference them by (bare and qualified-last-segment).
/// Disable with RATCHET_FRONTEND_NO_PATCH_CACHE=1 (falls
/// back to the global hashes).
struct DepHashes {
    per_name: FastMap<String, u64>,
    global: u64,
    disabled: bool,
}

impl DepHashes {
    fn build(model: &Model, cg: &codegen::CodegenOutput, index: &ModuleIndex) -> Self {
        use std::fmt::Write as _;
        let global = model_shape_hash(model) ^ cg_helper_hash(cg).rotate_left(32);
        if std::env::var_os("RATCHET_FRONTEND_NO_PATCH_CACHE").is_some() {
            return DepHashes { per_name: FastMap::default(), global, disabled: true };
        }
        let mut acc: FastMap<String, crate::hash::FastHasher> = FastMap::default();
        let add = |acc: &mut FastMap<String, crate::hash::FastHasher>,
                       name: &str,
                       text: &str| {
            acc.entry(name.to_string()).or_default().write_str(text);
        };
        let mut s = String::new();
        for (name, sd) in &model.structs {
            s.clear();
            let _ = write!(s, "S{}|{}|{}|{}|{}|{}|", sd.is_component, sd.rust_name, sd.rust_path, sd.is_generic, sd.type_params.join(","), sd.const_params.join(","));
            for f in &sd.fields {
                let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
            }
            add(&mut acc, name, &s);
            if let Some(bare) = name.rsplit("::").next() {
                if bare != name {
                    add(&mut acc, bare, &s);
                }
            }
        }
        for (name, ed) in &model.enums {
            s.clear();
            let _ = write!(s, "E{}|{}|{}|", ed.rust_path, ed.is_generic, ed.type_params.join(","));
            for v in &ed.variants {
                let _ = write!(s, "{v};");
            }
            for (v, ts) in &ed.variant_fields {
                let _ = write!(s, "{v}:");
                for t in ts {
                    let _ = write!(s, "{},", t.key());
                }
            }
            add(&mut acc, name, &s);
            if let Some(bare) = name.rsplit("::").next() {
                if bare != name {
                    add(&mut acc, bare, &s);
                }
            }
        }
        for (name, c) in &model.consts {
            s.clear();
            let _ = write!(s, "C{}:{}:{}:{};", name, c.ty.key(), c.value, c.value_known);
            add(&mut acc, name, &s);
            if let Some(bare) = name.rsplit("::").next() {
                if bare != name {
                    add(&mut acc, bare, &s);
                }
            }
        }
        for (name, p) in &model.const_paths {
            add(&mut acc, name, p);
            if let Some(bare) = name.rsplit("::").next() {
                if bare != name {
                    add(&mut acc, bare, p);
                }
            }
        }
        for inst in &model.instantiations {
            s.clear();
            let _ = write!(s, "I{}|{}|{}|", inst.comp_name, inst.mangled, inst.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","));
            for (n, t, v) in &inst.const_args {
                let _ = write!(s, "{}:{}={},", n, t.key(), v);
            }
            add(&mut acc, &inst.comp_name, &s);
            add(&mut acc, &inst.mangled, &s);
        }
        for si in &model.struct_instantiations {
            s.clear();
            let _ = write!(s, "SI{}|{}|{}|{:?};", si.base, si.mangled, si.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","), si.const_args);
            add(&mut acc, &si.base, &s);
            add(&mut acc, &si.mangled, &s);
        }
        for (name, c) in &model.components {
            s.clear();
            let _ = write!(s, "K{}|{}|{}|{}|{}|{}|{}|", c.module_path.join("::"), c.rust_path, c.rust_name, c.synth, c.is_generic, c.type_params.join(","), c.const_params.join(","));
            for f in &c.fields {
                let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
            }
            for a in &c.actions {
                let _ = write!(s, "{}:{:?}:{:?}:{}:{};", a.name, a.kind, a.self_kind, a.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), a.ret.key());
            }
            add(&mut acc, name, &s);
        }
        for (name, h) in &model.helper_fns {
            s.clear();
            let _ = write!(s, "H{:?}|{}|{}|{}|", h.module, h.is_generic, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
            add(&mut acc, name, &s);
        }
        for (name, hs) in &model.helper_overloads {
            for h in hs {
                s.clear();
                let _ = write!(s, "O{:?}:{}:{}:{}|", h.module, h.is_generic, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
                add(&mut acc, name, &s);
            }
        }
        for f in &model.plain_fns {
            add(&mut acc, f, "F;");
        }
        for ((cname, mname), pm) in &model.plain_methods {
            s.clear();
            let _ = write!(s, "PM{}:{:?}:{}:{};", mname, pm.self_kind, pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), pm.ret.key());
            add(&mut acc, cname, &s);
        }
        for ((cname, mname), pm) in &model.generic_plain_methods {
            s.clear();
            let _ = write!(s, "GPM{}:{:?}:{}:{};", mname, pm.self_kind, pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), pm.ret.key());
            add(&mut acc, cname, &s);
        }
        for (name, g) in &model.generic_structs {
            s.clear();
            let _ = write!(s, "GS{}|{:?};", g.is_enum, g.params);
            add(&mut acc, name, &s);
            if let Some(bare) = name.rsplit("::").next() {
                if bare != name {
                    add(&mut acc, bare, &s);
                }
            }
        }
        for (name, target) in &model.type_aliases {
            add(&mut acc, name, target);
        }
        for (name, a) in &model.alias_defs {
            s.clear();
            let _ = write!(s, "AL{}|{}|{}|{:?};", a.module_path.join("::"), a.rust_path, a.target_name, a.params);
            add(&mut acc, name, &s);
        }
        for name in &index.struct_item_names {
            add(&mut acc, name, "SIN;");
        }
        // Codegen outcome entries, registered under every
        // underscore-separated token of the key so a module
        // mentioning the type/function name picks it up.
        let add_key_tokens = |acc: &mut FastMap<String, crate::hash::FastHasher>, key: &str, tag: &str| {
            for tok in key.split(|ch: char| !ch.is_alphanumeric() && ch != '_') {
                if !tok.is_empty() {
                    acc.entry(tok.to_string()).or_default().write_str(tag);
                    acc.entry(tok.to_string()).or_default().write_str(key);
                }
            }
            for tok in key.split('_') {
                if !tok.is_empty() {
                    acc.entry(tok.to_string()).or_default().write_str(tag);
                    acc.entry(tok.to_string()).or_default().write_str(key);
                }
            }
        };
        for k in cg.compiled_helpers.keys() {
            add_key_tokens(&mut acc, k, "CH:");
        }
        for inst in &cg.helper_instances {
            add_key_tokens(&mut acc, &inst.wrapper_name, "HI:");
            add(&mut acc, &inst.name, &inst.wrapper_name);
            if let Some(m) = &inst.module {
                add(&mut acc, &inst.name, m);
            }
            for (n, t, v) in &inst.const_args {
                s.clear();
                let _ = write!(s, "{}:{}={};", n, t.key(), v);
                add(&mut acc, &inst.name, &s);
            }
        }
        for k in &cg.fallback_actions {
            add_key_tokens(&mut acc, k, "FA:");
        }
        for k in &cg.fallback_plain_methods {
            add_key_tokens(&mut acc, k, "FP:");
        }
        DepHashes {
            per_name: acc.into_iter().map(|(k, h)| (k, h.finish())).collect(),
            global,
            disabled: false,
        }
    }

    /// Dependency hash for one module's patched text.
    fn module_dep_hash(&self, model: &Model, index: &ModuleIndex, path: &[String], pure: bool) -> u64 {
        if self.disabled {
            return self.global;
        }
        let mut names: FastSet<String> = FastSet::default();
        fn collect_subtree(
            index: &ModuleIndex,
            path: &[String],
            names: &mut FastSet<String>,
        ) {
            if let Some(ids) = index.idents.get(path) {
                names.extend(ids.iter().cloned());
            }
            if let Some(cs) = index.children.get(path) {
                for c in cs {
                    let mut cp = path.to_vec();
                    cp.push(c.clone());
                    collect_subtree(index, &cp, names);
                }
            }
        }
        if pure {
            collect_subtree(index, path, &mut names);
        } else if let Some(ids) = index.idents.get(path) {
            names.extend(ids.iter().cloned());
        }
        // Components defined here: dispatch/patch inputs
        // include their field/action type names.
        if let Some(comps) = index.comps_by_module.get(path) {
            for cname in comps {
                names.insert(cname.clone());
                if let Some(c) = model.components.get(cname) {
                    let ty_names = |key: &str, names: &mut FastSet<String>| {
                        for tok in key.split(|ch: char| !ch.is_alphanumeric() && ch != '_') {
                            if !tok.is_empty() {
                                names.insert(tok.to_string());
                            }
                        }
                    };
                    for f in &c.fields {
                        ty_names(&f.ty.key(), &mut names);
                    }
                    for a in &c.actions {
                        for (_, t) in &a.args {
                            ty_names(&t.key(), &mut names);
                        }
                        ty_names(&a.ret.key(), &mut names);
                    }
                }
            }
        }
        let mut sorted: Vec<&String> = names.iter().collect();
        sorted.sort();
        let mut h = crate::hash::FastHasher::new();
        h.write_str(env!("RATCHET_EXPANDER_HASH"));
        for var in [
            "RATCHET_FRONTEND_SKIP_HELPERS",
            "RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS",
            "RATCHET_FRONTEND_TRACE_HELPERS",
        ] {
            h.write_u64(std::env::var_os(var).is_some() as u64);
        }
        for n in sorted {
            if let Some(v) = self.per_name.get(n) {
                h.write_str(n);
                h.write_u64(*v);
            }
        }
        h.finish()
    }
}

fn module_cache_key(
    model: &Model,
    index: &ModuleIndex,
    path: &[String],
    dep_hash: u64,
    pure: bool,
) -> u64 {
    let mut h = crate::hash::FastHasher::new();
    h.write_str(STUB_MODULE_CACHE_VERSION);
    for seg in path {
        h.write_str(seg);
    }
    // Rendered text embeds item source paths (KDB
    // definition-site file!() rewrite), so identical
    // module content at a different path is a
    // different entry.
    if let Some(idxs) = index.items.get(path) {
        let mut last_file = u32::MAX;
        for &idx in idxs {
            // Definition lines are embedded in rendered
            // text; a body edit that shifts later items
            // must not hit a pre-shift entry (source hash
            // blanks compiled bodies).
            {
                use syn::spanned::Spanned as _;
                h.write_u64(model.module_items[idx].1.span().start().line as u64);
            }
            let fid = model.item_files.get(idx).copied().unwrap_or(u32::MAX);
            if fid != last_file {
                last_file = fid;
                if let Some((p, _)) = model.source_files.get(fid as usize) {
                    h.write_str(&display_source_path(model, p));
                }
            }
        }
    }
    h.write_u64(dep_hash);
    h.write_u64(if pure {
        index.subtree_hash.get(path).copied().unwrap_or(0)
    } else {
        index.source_hash.get(path).copied().unwrap_or(0)
    });
    h.finish()
}

/// Shared persistent text caches (module texts and split
/// crate texts).
///
/// Previously each module/crate had a single-slot file in
/// the output dir: a toggle edit (A->B->A) or a fresh
/// output dir evicted every entry, so the first
/// signature-miss render after a session restart or in a
/// fresh out dir re-patched all ~108 Nova modules (expand
/// cache hits, ~1s of split texts; ~20s one-shot fresh
/// with a cold expand cache). Entries are now per-key
/// files in a shared cache dir (like the expand cache),
/// so any previously rendered state hits in any output
/// dir. Keys are unchanged: dep hash (expander hash, env
/// flags, per-name model/codegen deps) + module source
/// hash + path + cache version, so sharing carries the
/// same trust as the per-output cache did. Legacy
/// single-slot files in the output dir are still read
/// (and migrated into the shared cache on hit).
/// Override dir with RATCHET_FRONTEND_MODULE_CACHE_DIR,
/// disable sharing with RATCHET_FRONTEND_NO_MODULE_CACHE=1
/// (per-output per-key files only).
fn shared_text_cache_dir(cache_dir: &Path, kind: &str) -> std::path::PathBuf {
    if std::env::var_os("RATCHET_FRONTEND_NO_MODULE_CACHE").is_none() {
        if let Some(d) = std::env::var_os("RATCHET_FRONTEND_MODULE_CACHE_DIR") {
            return std::path::PathBuf::from(d).join(kind);
        }
        if let Some(x) = std::env::var_os("XDG_CACHE_HOME") {
            if !x.is_empty() {
                return std::path::PathBuf::from(x)
                    .join("ratchet-frontend")
                    .join(kind);
            }
        }
        if let Some(h) = std::env::var_os("HOME") {
            if !h.is_empty() {
                return std::path::PathBuf::from(h)
                    .join(".cache/ratchet-frontend")
                    .join(kind);
            }
        }
    }
    cache_dir.join(kind)
}

thread_local! {
    /// Writes since last prune, per shared-cache dir.
    static PRUNE_COUNTERS: std::cell::RefCell<FastMap<std::path::PathBuf, usize>> =
        std::cell::RefCell::new(FastMap::default());
}

/// Bound shared-cache growth: delete oldest entries
/// beyond the file/byte caps. Runs on first use of a dir
/// in this process and then every 1024 writes, so a long
/// resident session cannot grow the shared cache past the
/// caps between process starts. Entries are pure cache;
/// deletion is always safe.
fn prune_text_cache(dir: &Path) {
    const MAX_FILES: usize = 8192;
    const MAX_BYTES: u64 = 512 << 20;
    let due = PRUNE_COUNTERS.with(|s| {
        let mut map = s.borrow_mut();
        let n = map.entry(dir.to_path_buf()).or_insert(0);
        *n += 1;
        if *n == 1 || *n >= 1024 {
            *n = 1;
            true
        } else {
            false
        }
    });
    if !due {
        return;
    }
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<(std::time::SystemTime, u64, std::path::PathBuf)> = Vec::new();
    let mut total: u64 = 0;
    for e in rd.flatten() {
        if let Ok(md) = e.metadata() {
            if md.is_file() {
                total += md.len();
                entries.push((
                    md.modified().unwrap_or(std::time::SystemTime::UNIX_EPOCH),
                    md.len(),
                    e.path(),
                ));
            }
        }
    }
    if entries.len() <= MAX_FILES && total <= MAX_BYTES {
        return;
    }
    entries.sort_by_key(|(t, _, _)| *t);
    let mut count = entries.len();
    for (_, len, path) in entries {
        if count <= MAX_FILES && total <= MAX_BYTES {
            break;
        }
        if std::fs::remove_file(&path).is_ok() {
            count -= 1;
            total = total.saturating_sub(len);
        }
    }
}

/// Atomic per-key cache write (temp + rename); existing
/// entry for the key is left alone.
fn write_keyed_text(path: &Path, content: &str) {
    if path.exists() {
        return;
    }
    let Some(parent) = path.parent() else { return };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    static TMP_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let tmp = parent.join(format!(
        ".tmp{}-{}",
        crate::hash::process_id(),
        TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    if std::fs::write(&tmp, content).is_ok() {
        if std::fs::rename(&tmp, path).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
    }
}

fn module_cache_name(path: &[String]) -> String {
    if path.is_empty() {
        "root".to_string()
    } else {
        path.join("__")
    }
}

thread_local! {
    /// Resident module-text memo, keyed by (module name +
    /// kind suffix, key) — the same identity as the disk
    /// module cache.
    static MODULE_MEMO: std::cell::RefCell<
        crate::resident::BoundedMemo<(String, u64), std::rc::Rc<str>>,
    > = std::cell::RefCell::new(crate::resident::BoundedMemo::new(2048, 64 << 20));
}

/// `suffix`: "" own text, ".pure" pure outer, ".pure.inner"
/// pure inner. Legacy single-slot name had no suffix
/// (".inner" for inner).
fn read_module_cache(
    cache_dir: &Path,
    path: &[String],
    suffix: &str,
    key: u64,
) -> Option<String> {
    let name = module_cache_name(path);
    let memo_key = (format!("{name}{suffix}"), key);
    if crate::resident::enabled() {
        let hit = MODULE_MEMO.with(|m| m.borrow_mut().get(&memo_key).map(|t| t.to_string()));
        if hit.is_some() {
            return hit;
        }
    }
    let dir = shared_text_cache_dir(cache_dir, "stub_modules");
    let shared = dir.join(format!(
        "v{STUB_MODULE_CACHE_VERSION}_{name}{suffix}_{key:016x}.txt"
    ));
    let legacy_suffix = if suffix == ".pure.inner" { ".inner" } else { "" };
    let legacy = cache_dir
        .join("stub_modules")
        .join(format!("v{STUB_MODULE_CACHE_VERSION}_{name}{legacy_suffix}.txt"));
    for (candidate, is_legacy) in [(&shared, false), (&legacy, true)] {
        let Ok(text) = std::fs::read_to_string(candidate) else {
            continue;
        };
        let Some((first, rest)) = text.split_once('\n') else {
            continue;
        };
        if first != format!("// key {key:016x}") {
            continue;
        }
        if is_legacy && shared != legacy {
            // Migrate into the shared per-key cache.
            prune_text_cache(&dir);
            write_keyed_text(&shared, &text);
        }
        if crate::resident::enabled() {
            MODULE_MEMO.with(|m| {
                let bytes = memo_key.0.len() + rest.len() + 64;
                m.borrow_mut().insert(memo_key, std::rc::Rc::from(rest), bytes);
            });
        }
        return Some(rest.to_string());
    }
    None
}

fn write_module_cache(
    cache_dir: &Path,
    path: &[String],
    suffix: &str,
    key: u64,
    text: &str,
) -> Result<(), String> {
    let name = module_cache_name(path);
    let dir = shared_text_cache_dir(cache_dir, "stub_modules");
    prune_text_cache(&dir);
    let shared = dir.join(format!(
        "v{STUB_MODULE_CACHE_VERSION}_{name}{suffix}_{key:016x}.txt"
    ));
    write_keyed_text(&shared, &format!("// key {key:016x}\n{text}"));
    if crate::resident::enabled() {
        MODULE_MEMO.with(|m| {
            m.borrow_mut().insert(
                (format!("{name}{suffix}"), key),
                std::rc::Rc::from(text),
                name.len() + suffix.len() + text.len() + 64,
            );
        });
    }
    Ok(())
}

/// Derive-expansion cache: ratchet-derive expanders are pure
/// functions of (kind, attr tokens, item tokens), but the
/// per-module stub cache key includes the global model shape
/// hash, so any shape change re-expands every item (Nova
/// LSQv2: ~25s of clean/signature-miss render). This cache
/// is keyed per item, so unchanged items hit across shape
/// changes and across output directories.
///
/// Key: hash(kind, attr token text, item token text,
/// expander source hash from build.rs, cache version). The
/// item token text includes attrs/cfg/visibility, so context
/// affecting expansion is in the key; patching after
/// expansion (model-dependent) still runs every render and
/// is not cached. Errors are not cached (recomputed so the
/// diagnostic is exact).
///
/// Storage: one aggregate binary file (magic, version,
/// expander hash, entries, whole-file checksum); corrupt or
/// stale = empty. Default dir is shared across outputs
/// ($XDG_CACHE_HOME or ~/.cache, ratchet-frontend/expand),
/// override RATCHET_FRONTEND_EXPAND_CACHE_DIR, disable
/// RATCHET_FRONTEND_NO_EXPAND_CACHE=1 (same pattern as
/// NO_PARSE_CACHE). Concurrent writers merge on save
/// (temp + rename, last wins; lost entries are just misses).
const EXPAND_CACHE_VERSION: u32 = 6;
const EXPAND_CACHE_MAX_BYTES: usize = 256 << 20;

struct ExpandCache {
    dir: Option<std::path::PathBuf>,
    map: FastMap<u64, String>,
    dirty: bool,
    hits: usize,
    misses: usize,
}

fn expand_cache_dir(cache_dir: &Path) -> Option<std::path::PathBuf> {
    if std::env::var_os("RATCHET_FRONTEND_NO_EXPAND_CACHE").is_some() {
        return None;
    }
    if let Some(d) = std::env::var_os("RATCHET_FRONTEND_EXPAND_CACHE_DIR") {
        return Some(std::path::PathBuf::from(d));
    }
    if let Some(x) = std::env::var_os("XDG_CACHE_HOME") {
        if !x.is_empty() {
            return Some(std::path::PathBuf::from(x).join("ratchet-frontend/expand"));
        }
    }
    if let Some(h) = std::env::var_os("HOME") {
        if !h.is_empty() {
            return Some(std::path::PathBuf::from(h).join(".cache/ratchet-frontend/expand"));
        }
    }
    Some(cache_dir.join("expand"))
}

thread_local! {
    /// Resident expand-cache map, keyed by cache dir.
    /// Ownership moves out on load, back on save.
    static RESIDENT_EXPAND: std::cell::RefCell<Option<(Option<std::path::PathBuf>, FastMap<u64, String>)>> =
        const { std::cell::RefCell::new(None) };
}

/// Bound the resident expand map (entries + approx
/// bytes). Eviction is deterministic by key order and
/// only costs a re-expansion on next use; output is
/// byte-identical. Applied on load, on insert past the
/// cap, and after the merge-on-save.
fn bound_expand_map(map: &mut FastMap<u64, String>) {
    const MAX_ENTRIES: usize = 32768;
    const MAX_BYTES: usize = 192 << 20;
    let mut bytes: usize = map.values().map(|v| v.len() + 32).sum();
    if map.len() <= MAX_ENTRIES && bytes <= MAX_BYTES {
        return;
    }
    let mut keys: Vec<u64> = map.keys().cloned().collect();
    keys.sort_unstable();
    // Evict largest keys first (deterministic; the map is
    // a pure cache).
    for k in keys.into_iter().rev() {
        if map.len() <= MAX_ENTRIES && bytes <= MAX_BYTES {
            break;
        }
        if let Some(v) = map.remove(&k) {
            bytes = bytes.saturating_sub(v.len() + 32);
        }
    }
}

impl ExpandCache {
    fn load(cache_dir: &Path) -> Self {
        let dir = expand_cache_dir(cache_dir);
        if crate::resident::enabled() {
            let hit = RESIDENT_EXPAND.with(|m| {
                let mut slot = m.borrow_mut();
                if slot.as_ref().map(|(d, _)| d) == Some(&dir) {
                    slot.take().map(|(_, map)| map)
                } else {
                    None
                }
            });
            if let Some(map) = hit {
                return ExpandCache { dir, map, dirty: false, hits: 0, misses: 0 };
            }
        }
        let mut map = dir
            .as_ref()
            .and_then(|d| Self::read_file(&d.join("expand_cache.bin")))
            .unwrap_or_default();
        bound_expand_map(&mut map);
        ExpandCache { dir, map, dirty: false, hits: 0, misses: 0 }
    }

    fn resident_stash(&mut self) {
        if crate::resident::enabled() {
            let map = std::mem::take(&mut self.map);
            let dir = self.dir.clone();
            RESIDENT_EXPAND.with(|m| *m.borrow_mut() = Some((dir, map)));
        }
    }

    fn read_file(path: &Path) -> Option<FastMap<u64, String>> {
        let bytes = std::fs::read(path).ok()?;
        if bytes.len() > EXPAND_CACHE_MAX_BYTES || bytes.len() < 32 {
            return None;
        }
        let (body, tail) = bytes.split_at(bytes.len() - 8);
        if crate::hash::fast_hash(body) != u64::from_le_bytes(tail.try_into().ok()?) {
            return None;
        }
        let mut pos = 0usize;
        let mut take = |n: usize| -> Option<&[u8]> {
            let s = body.get(pos..pos + n)?;
            pos += n;
            Some(s)
        };
        if take(8)? != b"RTEXPND1" {
            return None;
        }
        let version = u32::from_le_bytes(take(4)?.try_into().ok()?);
        if version != EXPAND_CACHE_VERSION {
            return None;
        }
        if take(16)? != env!("RATCHET_EXPANDER_HASH").as_bytes() {
            return None;
        }
        let count = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
        let mut map = FastMap::default();
        map.reserve(count);
        for _ in 0..count {
            let key = u64::from_le_bytes(take(8)?.try_into().ok()?);
            let len = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
            let text = std::str::from_utf8(take(len)?).ok()?.to_string();
            map.insert(key, text);
        }
        if pos != body.len() {
            return None;
        }
        Some(map)
    }

    fn save(&mut self) {
        if !self.dirty {
            return;
        }
        let Some(dir) = &self.dir else { return };
        // Merge entries written by a concurrent emit.
        if let Some(other) = Self::read_file(&dir.join("expand_cache.bin")) {
            for (k, v) in other {
                self.map.entry(k).or_insert(v);
            }
        }
        bound_expand_map(&mut self.map);
        let mut entries: Vec<(&u64, &String)> = self.map.iter().collect();
        entries.sort_by_key(|(k, _)| **k);
        let mut buf = Vec::with_capacity(1 << 20);
        buf.extend_from_slice(b"RTEXPND1");
        buf.extend_from_slice(&EXPAND_CACHE_VERSION.to_le_bytes());
        buf.extend_from_slice(env!("RATCHET_EXPANDER_HASH").as_bytes());
        buf.extend_from_slice(&(entries.len() as u32).to_le_bytes());
        for (k, v) in entries {
            buf.extend_from_slice(&k.to_le_bytes());
            buf.extend_from_slice(&(v.len() as u32).to_le_bytes());
            buf.extend_from_slice(v.as_bytes());
            if buf.len() > EXPAND_CACHE_MAX_BYTES {
                return;
            }
        }
        let sum = crate::hash::fast_hash(&buf);
        buf.extend_from_slice(&sum.to_le_bytes());
        if std::fs::create_dir_all(dir).is_err() {
            return;
        }
        let tmp = dir.join(format!("expand_cache.bin.tmp{}", crate::hash::process_id()));
        if std::fs::write(&tmp, &buf).is_ok() {
            let _ = std::fs::rename(&tmp, dir.join("expand_cache.bin"));
        }
        self.dirty = false;
    }

    /// Cached expansion text for one item. `item`/`attr` are
    /// the exact expander inputs; `f` runs on miss only.
    fn expand(
        &mut self,
        kind: &str,
        attr: &TokenStream,
        item: &TokenStream,
        f: impl FnOnce() -> Result<TokenStream, String>,
    ) -> Result<String, String> {
        if self.dir.is_none() {
            return Ok(f()?.to_string());
        }
        let mut h = crate::hash::FastHasher::new();
        h.write_str(kind);
        h.write_str(env!("RATCHET_EXPANDER_HASH"));
        h.write_u64(EXPAND_CACHE_VERSION as u64);
        h.write_str(&attr.to_string());
        h.write_str(&item.to_string());
        // Expansions embed definition-site line literals
        // (KDB locations); identical tokens at shifted
        // lines are a different expansion.
        fn hash_span_lines(h: &mut crate::hash::FastHasher, ts: &TokenStream) {
            for tt in ts.clone() {
                h.write_u64(tt.span().start().line as u64);
                if let proc_macro2::TokenTree::Group(g) = tt {
                    hash_span_lines(h, &g.stream());
                }
            }
        }
        hash_span_lines(&mut h, attr);
        hash_span_lines(&mut h, item);
        let key = h.finish();
        if let Some(text) = self.map.get(&key) {
            self.hits += 1;
            return Ok(text.clone());
        }
        self.misses += 1;
        let text = f()?.to_string();
        self.map.insert(key, text.clone());
        if self.map.len() > 32768 + 1024 {
            bound_expand_map(&mut self.map);
        }
        self.dirty = true;
        Ok(text)
    }
}

#[derive(Serialize, Deserialize)]
struct SourceManifest {
    version: u32,
    tree: bool,
    tb: bool,
    paths: Vec<String>,
    files: Vec<(String, u64)>,
    generated: Vec<(String, u64)>,
    objects: Vec<(String, u64)>,
    /// Frontend codegen/stub version the output was produced
    /// with; a frontend upgrade must not take the fast path
    /// and silently keep stale objects/stub.
    #[serde(default)]
    frontend_version: String,
}

fn frontend_version() -> String {
    format!(
        "{}:{}:{}:{}:{}:{:016x}:{}:{}:{}:{}:{}",
        // Binary version stamp (release version + git
        // hash): a frontend upgrade must not take the
        // manifest fast path and keep stale output.
        crate::VERSION,
        crate::codegen::CACHE_VERSION,
        STUB_SIGNATURE_VERSION,
        SPLIT_RENDER_CACHE_VERSION,
        STUB_MODULE_CACHE_VERSION,
        // Header text (extern decls etc.) is in every
        // generated crate; a header change must invalidate
        // the manifest fast path.
        crate::hash::fast_hash(stub_header(true).as_bytes())
            ^ crate::hash::fast_hash(stub_header(false).as_bytes()),
        std::env::var("RATCHET_FRONTEND_FORCE_FALLBACK").unwrap_or_default(),
        std::env::var_os("RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS").is_some(),
        std::env::var_os("RATCHET_FRONTEND_SKIP_HELPERS").is_some(),
        std::env::var_os("RATCHET_FRONTEND_NO_DECL_CHUNK").is_some(),
        crate::codegen::fault_collision_test(),
    ) + &format!(
        ":{}:{}",
        std::env::var_os("RATCHET_FRONTEND_C_HOST").is_some(),
        std::env::var_os("RATCHET_FRONTEND_NO_STUB").is_some(),
    )
}


fn file_hash(path: &Path) -> Option<u64> {
    crate::resident::file_hash(path)
}

fn canonical_string(path: &Path) -> String {
    path.canonicalize()
        .unwrap_or_else(|_| path.to_path_buf())
        .to_string_lossy()
        .to_string()
}

fn manifest_fast_path(out_dir: &Path, tree: bool, tb: bool, paths: &[String]) -> bool {
    let manifest_path = out_dir.join(".ratchet-cache/source_manifest.json");
    let Ok(text) = std::fs::read_to_string(&manifest_path) else {
        return false;
    };
    let Ok(m) = serde_json::from_str::<SourceManifest>(&text) else {
        return false;
    };
    if m.version != MANIFEST_VERSION
        || m.tree != tree
        || m.tb != tb
        || m.paths != paths
        || m.frontend_version != frontend_version()
    {
        return false;
    }
    for (p, h) in &m.files {
        if file_hash(Path::new(p)) != Some(*h) {
            return false;
        }
    }
    for (rel, h) in &m.generated {
        if file_hash(&out_dir.join(rel)) != Some(*h) {
            return false;
        }
    }
    for (name, size) in &m.objects {
        match std::fs::metadata(out_dir.join(name)) {
            Ok(md) if md.len() == *size => {}
            _ => return false,
        }
    }
    true
}

fn strip_derive(attrs: &mut Vec<syn::Attribute>, name: &str) -> bool {
    let mut found = false;
    attrs.retain_mut(|attr| {
        if !attr.path().is_ident("derive") {
            return true;
        }
        let syn::Meta::List(list) = &attr.meta else {
            return true;
        };
        let paths: syn::punctuated::Punctuated<syn::Path, syn::Token![,]> =
            match syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated
                .parse2(list.tokens.clone())
            {
                Ok(p) => p,
                Err(_) => return true,
            };
        let mut kept: Vec<syn::Path> = Vec::new();
        for p in paths {
            if p.segments.last().map(|s| s.ident == name).unwrap_or(false) {
                found = true;
            } else {
                kept.push(p);
            }
        }
        if kept.is_empty() {
            return false;
        }
        *attr = syn::parse_quote!(#[derive(#(#kept),*)]);
        true
    });
    found
}

fn parse_ty_str(s: &str) -> Result<syn::Type, String> {
    syn::parse_str::<syn::Type>(s).map_err(|e| format!("parse type `{s}`: {e}"))
}

fn action_wrapper_block(
    comp_name: &str,
    action: &ActionDef,
    structs: &BTreeMap<String, StructDef>,
) -> Result<syn::Block, String> {
    let fname = syn::Ident::new(
        &format!("__cl_{}_{}", comp_name, action.name),
        proc_macro2::Span::call_site(),
    );
    let self_expr: TokenStream = match action.self_kind {
        SelfKind::Ref => quote!(self as *const Self as *const u8 as *mut u8),
        SelfKind::MutRef => quote!(self as *mut Self as *mut u8),
        SelfKind::Value => quote!(&self as *const Self as *const u8 as *mut u8),
        SelfKind::None => quote!(std::ptr::null_mut()),
    };
    let mut arg_exprs: Vec<TokenStream> = Vec::new();
    for (aname, aty) in &action.args {
        let ident = syn::Ident::new(aname, proc_macro2::Span::call_site());
        let ty = parse_ty_str(&rust_type(aty, structs))?;
        arg_exprs.push(quote!(&#ident as *const #ty as *const u8));
    }
    if action.ret.is_unit() {
        let call = quote! {
            unsafe {
                crate::#fname(
                    #self_expr,
                    #(#arg_exprs,)*
                    std::ptr::null_mut(),
                    &crate::__CL_LAYOUTS as *const crate::Layouts,
                )
            }
        };
        Ok(syn::parse_quote!({
            let __cl_code = #call;
            if __cl_code != 0 {
                unsafe { crate::__cl_fault_panic(__cl_code) }
            }
        }))
    } else {
        let ret_ty = parse_ty_str(&rust_type(&action.ret, structs))?;
        let call = quote! {
            unsafe {
                crate::#fname(
                    #self_expr,
                    #(#arg_exprs,)*
                    std::ptr::addr_of_mut!(__cl_out) as *mut u8,
                    &crate::__CL_LAYOUTS as *const crate::Layouts,
                )
            }
        };
        Ok(syn::parse_quote!({
            let mut __cl_out = std::mem::MaybeUninit::<#ret_ty>::uninit();
            let __cl_code = #call;
            if __cl_code != 0 {
                unsafe { crate::__cl_fault_panic(__cl_code) }
            }
            unsafe { __cl_out.assume_init() }
        }))
    }
}

/// Whether any instantiation of this action fell back to
/// rustc (fallback set keys are mangled instantiation
/// names for generic components, the plain name otherwise).
fn action_has_fallback(
    model: &Model,
    cg: &codegen::CodegenOutput,
    comp: &crate::model::ComponentDef,
    action_name: &str,
) -> bool {
    if cg
        .fallback_actions
        .contains(&format!("{}::{}", comp.name, action_name))
    {
        return true;
    }
    model
        .instantiations
        .iter()
        .filter(|i| i.comp_name == comp.name)
        .any(|i| {
            cg.fallback_actions
                .contains(&format!("{}::{}", i.mangled, action_name))
        })
}

fn patch_cl_impl(
    tokens: TokenStream,
    model: &Model,
    cg: &codegen::CodegenOutput,
) -> Result<TokenStream, String> {
    let mut file: syn::File =
        syn::parse2(tokens).map_err(|e| format!("parse expanded cl_impl: {e}"))?;
    for item in &mut file.items {
        let syn::Item::Impl(imp) = item else {
            continue;
        };
        if imp.trait_.is_some() {
            // Interface trait impl: user callee bodies retained
            // with canonical sig; canonicalize constructors /
            // patterns (batch 4c). Derive-generated methods
            // keep std constructors.
            for ii in &mut imp.items {
                if let syn::ImplItem::Fn(f) = ii {
                    let name = f.sig.ident.to_string();
                    if !name.starts_with("__cl_") && !name.ends_with("_ref") {
                        rewrite_canon_body_sig(&mut f.block, Some(&f.sig.clone()), Some(model));
                    }
                }
            }
            continue;
        }
        let comp_name = match &*imp.self_ty {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => continue,
        };
        let Some(comp) = model.components.get(&comp_name) else {
            continue;
        };
        if std::env::var_os("RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS").is_some() {
            continue;
        }
        if comp.is_generic
            && !model
                .instantiations
                .iter()
                .any(|i| i.comp_name == comp.name)
        {
            continue;
        }
        let generic_args: Vec<syn::Ident> = imp
            .generics
            .params
            .iter()
            .filter_map(|p| match p {
                syn::GenericParam::Type(t) => Some(t.ident.clone()),
                syn::GenericParam::Const(c) => Some(c.ident.clone()),
                _ => None,
            })
            .collect();
        let mut rustc_copies: Vec<syn::ImplItem> = Vec::new();
        for ii in &mut imp.items {
            let syn::ImplItem::Fn(f) = ii else {
                continue;
            };
            let name = f.sig.ident.to_string();
            if let Some(rest) = name.strip_prefix("__cl_latency_") {
                if let Some(aname) = rest.strip_suffix("_compute") {
                    if let Some(action) = comp
                        .actions
                        .iter()
                        .find(|a| a.name == aname && a.kind == ActionKind::Latency)
                    {
                        f.block = action_wrapper_block(&comp_name, action, &model.structs)
                            .map_err(|e| format!("{}:{}: {}.{}: {e}", action.line, action.col, comp_name, action.name))?;
                        continue;
                    }
                }
            }
            let Some(action) = comp.actions.iter().find(|a| a.name == name) else {
                // Pure helper retained with canonical sig:
                // canonicalize constructors/patterns in the
                // body (batch 4c). Derive-generated methods
                // (__cl_*, *_ref) keep std constructors.
                if !name.starts_with("__cl_") && !name.ends_with("_ref") {
                    rewrite_canon_body_sig(&mut f.block, Some(&f.sig.clone()), Some(model));
                }
                continue;
            };
            if matches!(action.kind, ActionKind::Latency | ActionKind::Probe) {
                continue;
            }
            if !comp.is_generic {
                if action_has_fallback(model, cg, comp, &action.name) {
                    // Honest fallback: retain the rustc body
                    // under a hidden name with canonical sig
                    // and canonicalized constructors/patterns,
                    // matching canonical field layout (batch
                    // 4c); the method forwards directly.
                    let mut copy = f.clone();
                    copy.attrs.clear();
                    copy.vis = syn::Visibility::Public(syn::token::Pub::default());
                    copy.sig.ident = syn::Ident::new(
                        &format!("__cl_rustc_{}", action.name),
                        proc_macro2::Span::call_site(),
                    );
                    rewrite_canon_body_sig(&mut copy.block, Some(&copy.sig.clone()), Some(model));
                    rustc_copies.push(syn::ImplItem::Fn(copy));
                    let arg_names: Vec<&str> =
                        action.args.iter().map(|(n, _)| n.as_str()).collect();
                    let body_expr = match action.self_kind {
                        SelfKind::None => format!(
                            "Self::__cl_rustc_{}({})",
                            action.name,
                            arg_names.join(", ")
                        ),
                        _ => format!(
                            "self.__cl_rustc_{}({})",
                            action.name,
                            arg_names.join(", ")
                        ),
                    };
                    f.block = syn::parse_str(&format!("{{ {body_expr} }}"))
                        .unwrap_or_else(|_| syn::parse_quote!({}));
                    continue;
                }
            } else if action_has_fallback(model, cg, comp, &action.name) {
                // Some instantiation fell back: retain the
                // original body under a hidden name so the
                // dispatch blanket impl can run it when the
                // compiled-object lookup misses, instead of
                // panicking.
                let mut copy = f.clone();
                copy.attrs.clear();
                copy.vis = syn::Visibility::Public(syn::token::Pub::default());
                copy.sig.ident = syn::Ident::new(
                    &format!("__cl_rustc_{}", action.name),
                    proc_macro2::Span::call_site(),
                );
                rewrite_canon_body_sig(&mut copy.block, Some(&copy.sig.clone()), Some(model));
                rustc_copies.push(syn::ImplItem::Fn(copy));
            }
            if comp.is_generic {
                let trait_ident = syn::Ident::new(
                    &format!("__ClDispatch_{}", comp.name),
                    proc_macro2::Span::call_site(),
                );
                let dispatch_ident = syn::Ident::new(
                    &format!("__cl_dispatch_{}", action.name),
                    proc_macro2::Span::call_site(),
                );
                let arg_names: Vec<syn::Ident> = action
                    .args
                    .iter()
                    .map(|(n, _)| syn::Ident::new(n, proc_macro2::Span::call_site()))
                    .collect();
                let self_arg: TokenStream = match action.self_kind {
                    SelfKind::Ref | SelfKind::MutRef | SelfKind::Value => quote!(self),
                    SelfKind::None => quote!(),
                };
                let trait_path = if generic_args.is_empty() {
                    quote!(#trait_ident)
                } else {
                    quote!(#trait_ident<#(#generic_args),*>)
                };
                let call = quote! {
                    <Self as #trait_path>::#dispatch_ident(#self_arg #(, #arg_names)*)
                };
                f.block = syn::parse_quote!({ #call });
            } else {
                f.block = action_wrapper_block(&comp_name, action, &model.structs)
                    .map_err(|e| format!("{}:{}: {}.{}: {e}", action.line, action.col, comp_name, action.name))?;
            }
        }
        imp.items.extend(rustc_copies);
    }
    Ok(quote!(#file))
}

fn patch_component_expansion(
    tokens: TokenStream,
    model: &Model,
) -> Result<TokenStream, String> {
    let mut file: syn::File =
        syn::parse2(tokens).map_err(|e| format!("parse expanded component: {e}"))?;
    for item in &mut file.items {
        let syn::Item::Impl(imp) = item else {
            continue;
        };
        if imp.trait_.is_some() {
            continue;
        }
        let comp_name = match &*imp.self_ty {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => continue,
        };
        let Some(comp) = model.components.get(&comp_name) else {
            continue;
        };
        for ii in &mut imp.items {
            let syn::ImplItem::Fn(f) = ii else {
                continue;
            };
            let name = f.sig.ident.to_string();
            if let Some(action) = comp
                .actions
                .iter()
                .find(|a| a.kind == ActionKind::Probe && a.name == name)
            {
                f.block = action_wrapper_block(&comp_name, action, &model.structs)
                    .map_err(|e| format!("{}:{}: {}.{}: {e}", action.line, action.col, comp_name, action.name))?;
            }
        }
    }
    Ok(quote!(#file))
}

/// Opaque layout table: compiled objects read fields by
/// offset, Rust code only passes the pointer. A named-field
/// struct with tens of thousands of fields (Nova: 39,631)
/// costs seconds of typeck/metadata in every stub crate;
/// the array form is layout-identical (repr(C), same field
/// order). The descriptor word is u64 on every target
/// (docs/FRONTEND_RUNTIME_EMIT.md): codegen loads i64 at
/// index*8, so a wasm32 host/stub must not store usize
/// (4 bytes) here. Native 64-bit layout is unchanged.
fn layout_struct_source(layouts: &LayoutPlan) -> String {
    format!(
        "#[repr(C)]\npub struct Layouts(pub [u64; {}]);\n\n",
        layouts.fields.len()
    )
}

fn layout_static_source(layouts: &LayoutPlan) -> String {
    let mut s = String::new();
    s.push_str("#[no_mangle]\npub static __CL_LAYOUTS: Layouts = Layouts([\n");
    for f in &layouts.fields {
        s.push_str(&format!("    ({}) as u64,\n", f.expr));
    }
    s.push_str("]);\n\n");
    s
}

fn layout_source(layouts: &LayoutPlan) -> String {
    let mut s = layout_struct_source(layouts);
    s.push_str(&layout_static_source(layouts));
    s
}

fn trait_sig(sig: &syn::Signature) -> syn::Signature {
    let mut sig = sig.clone();
    for input in &mut sig.inputs {
        if let syn::FnArg::Typed(pt) = input {
            let name = match &*pt.pat {
                syn::Pat::Ident(pi) => pi.ident.clone(),
                _ => syn::Ident::new("_arg", proc_macro2::Span::call_site()),
            };
            pt.pat = Box::new(syn::Pat::Ident(syn::PatIdent {
                attrs: Vec::new(),
                by_ref: None,
                mutability: None,
                ident: name,
                subpat: None,
            }));
        }
    }
    sig
}

fn expr_type_path(cty: &str) -> String {
    if let Some(pos) = cty.find('<') {
        format!("{}::{}", &cty[..pos], &cty[pos..])
    } else {
        cty.to_string()
    }
}

fn generics_no_defaults(g: &syn::Generics) -> syn::Generics {
    let mut g = g.clone();
    for p in &mut g.params {
        match p {
            syn::GenericParam::Type(t) => t.default = None,
            syn::GenericParam::Const(c) => c.default = None,
            _ => {}
        }
    }
    g
}

fn dispatch_traits_source(model: &Model, comps: &[String]) -> Result<String, String> {
    let mut out = String::new();
    for comp in comps.iter().filter_map(|n| model.components.get(n)) {
        if !comp.is_generic
            || !model
                .instantiations
                .iter()
                .any(|i| i.comp_name == comp.name)
        {
            continue;
        }
        let trait_ident = syn::Ident::new(
            &format!("__ClDispatch_{}", comp.name),
            proc_macro2::Span::call_site(),
        );
        let generics = generics_no_defaults(&comp.generics);
        let where_clause = &generics.where_clause;
        let mut methods: Vec<TokenStream> = Vec::new();
        for action in &comp.actions {
            let mut sig = trait_sig(&action.sig);
            rewrite_canon_sig(&mut sig);
            sig.ident = syn::Ident::new(
                &format!("__cl_dispatch_{}", action.name),
                proc_macro2::Span::call_site(),
            );
            methods.push(quote!(#sig;));
        }
        let tokens = quote! {
            #[doc(hidden)]
            #[allow(non_camel_case_types)]
            trait #trait_ident #generics #where_clause {
                #(#methods)*
            }
        };
        push_tokens(&mut out, &tokens);
        out.push_str("\n\n");
    }
    Ok(out)
}

fn dispatch_lookup_source(
    model: &Model,
    cg: &codegen::CodegenOutput,
    only: Option<&[String]>,
) -> Result<String, String> {
    let mut out = String::new();
    for comp in model.components.values() {
        if let Some(only) = only {
            if !only.contains(&comp.name) {
                continue;
            }
        }
        if !comp.is_generic {
            continue;
        }
        let insts: Vec<&crate::model::Instantiation> = model
            .instantiations
            .iter()
            .filter(|i| i.comp_name == comp.name)
            .collect();
        if insts.is_empty() {
            continue;
        }
        let generics = generics_no_defaults(&comp.generics);
        let where_clause = &generics.where_clause;
        for action in &comp.actions {
            let lookup_ident = syn::Ident::new(
                &format!("__cl_lookup_{}_{}", comp.name, action.name),
                proc_macro2::Span::call_site(),
            );
            let mut fn_params: Vec<TokenStream> = vec![quote!(*mut u8)];
            for _ in &action.args {
                fn_params.push(quote!(*const u8));
            }
            fn_params.push(quote!(*mut u8));
            fn_params.push(quote!(*const Layouts));
            let fn_ty = quote!(unsafe extern "C" fn(#(#fn_params),*) -> i32);
            let mut branches: Vec<TokenStream> = Vec::new();
            for inst in &insts {
                let mut conds: Vec<TokenStream> = Vec::new();
                for (i, tp) in comp.type_params.iter().enumerate() {
                    let param_ident = syn::Ident::new(tp, proc_macro2::Span::call_site());
                    let concrete = parse_ty_str(&rust_type(&inst.type_args[i], &model.structs))?;
                    conds.push(quote!(
                        std::any::TypeId::of::<#param_ident>() == std::any::TypeId::of::<#concrete>()
                    ));
                }
                for (i, cp) in comp.const_params.iter().enumerate() {
                    let param_ident = syn::Ident::new(cp, proc_macro2::Span::call_site());
                    let v = inst.const_args[i].2;
                    let is_bool = comp
                        .const_param_types
                        .iter()
                        .find(|(n, _)| n == cp)
                        .map(|(_, t)| matches!(t, Ty::Bool))
                        .unwrap_or(false);
                    if is_bool {
                        let lit = if v != 0 { quote!(true) } else { quote!(false) };
                        conds.push(quote!(#param_ident == #lit));
                    } else {
                        let lit = syn::LitInt::new(&v.to_string(), proc_macro2::Span::call_site());
                        conds.push(quote!(#param_ident == #lit));
                    }
                }
                let cond = if conds.is_empty() {
                    quote!(true)
                } else {
                    quote!(#(#conds)&&*)
                };
                if cg
                    .fallback_actions
                    .contains(&format!("{}::{}", inst.mangled, action.name))
                {
                    continue;
                }
                let fname = syn::Ident::new(
                    &format!("__cl_{}_{}", inst.mangled, action.name),
                    proc_macro2::Span::call_site(),
                );
                branches.push(quote! {
                    if #cond {
                        Some(#fname as #fn_ty)
                    }
                });
            }
            let body = if branches.is_empty() {
                quote!(None)
            } else {
                quote!(#(#branches)else* else { None })
            };
            let tokens = quote! {
                #[doc(hidden)]
                #[allow(non_camel_case_types)]
                fn #lookup_ident #generics () -> Option<#fn_ty> #where_clause {
                    #body
                }
            };
            push_tokens(&mut out, &tokens);
            out.push_str("\n\n");
        }
    }
    Ok(out)
}

fn dispatch_blanket_impls_source(
    model: &Model,
    comps: &[String],
    cg: &codegen::CodegenOutput,
) -> Result<String, String> {
    let mut out = String::new();
    for comp in comps.iter().filter_map(|n| model.components.get(n)) {
        if !comp.is_generic {
            continue;
        }
        if !model
            .instantiations
            .iter()
            .any(|i| i.comp_name == comp.name)
        {
            continue;
        }
        let trait_ident = syn::Ident::new(
            &format!("__ClDispatch_{}", comp.name),
            proc_macro2::Span::call_site(),
        );
        let comp_ident = syn::Ident::new(&comp.name, proc_macro2::Span::call_site());
        let generics = generics_no_defaults(&comp.generics);
        let where_clause = &generics.where_clause;
        let mut generic_args: Vec<syn::Ident> = Vec::new();
        for p in &generics.params {
            match p {
                syn::GenericParam::Type(t) => generic_args.push(t.ident.clone()),
                syn::GenericParam::Const(c) => generic_args.push(c.ident.clone()),
                _ => {}
            }
        }
        let mut methods: Vec<TokenStream> = Vec::new();
        for action in &comp.actions {
            let dispatch_ident = syn::Ident::new(
                &format!("__cl_dispatch_{}", action.name),
                proc_macro2::Span::call_site(),
            );
            let lookup_ident = syn::Ident::new(
                &format!("__cl_lookup_{}_{}", comp.name, action.name),
                proc_macro2::Span::call_site(),
            );
            let mut sig = action.sig.clone();
            rewrite_canon_sig(&mut sig);
            sig.ident = dispatch_ident.clone();
            let self_expr: TokenStream = match action.self_kind {
                SelfKind::Ref => quote!(self as *const Self as *const u8 as *mut u8),
                SelfKind::MutRef => quote!(self as *mut Self as *mut u8),
                SelfKind::Value => quote!(&self as *const Self as *const u8 as *mut u8),
                SelfKind::None => quote!(std::ptr::null_mut()),
            };
            let mut arg_exprs: Vec<TokenStream> = Vec::new();
            for (aname, aty) in &action.args {
                let ident = syn::Ident::new(aname, proc_macro2::Span::call_site());
                let ty = parse_ty_str(&rust_type(aty, &model.structs))?;
                arg_exprs.push(quote!(&#ident as *const #ty as *const u8));
            }
            // When some instantiation fell back, patch_cl_impl
            // retained the rustc body as __cl_rustc_<action>;
            // run it on lookup miss instead of panicking.
            let lookup_bind: TokenStream =
                if action_has_fallback(model, cg, comp, &action.name) {
                    let rustc_ident = syn::Ident::new(
                        &format!("__cl_rustc_{}", action.name),
                        proc_macro2::Span::call_site(),
                    );
                    let arg_idents: Vec<syn::Ident> = action
                        .args
                        .iter()
                        .map(|(n, _)| {
                            syn::Ident::new(n, proc_macro2::Span::call_site())
                        })
                        .collect();
                    let fallback_call: TokenStream = match action.self_kind {
                        SelfKind::None => {
                            quote!(Self::#rustc_ident(#(#arg_idents),*))
                        }
                        _ => quote!(self.#rustc_ident(#(#arg_idents),*)),
                    };
                    quote! {
                        let Some(__cl_f) =
                            crate::#lookup_ident::<#(#generic_args),*>()
                        else {
                            return #fallback_call;
                        };
                    }
                } else {
                    quote! {
                        let __cl_f = crate::#lookup_ident::<#(#generic_args),*>()
                            .expect("no compiled instantiation for this generic component");
                    }
                };
            let call = if action.ret.is_unit() {
                quote! {
                    #lookup_bind
                    let __cl_code = unsafe {
                        __cl_f(
                            #self_expr,
                            #(#arg_exprs,)*
                            std::ptr::null_mut(),
                            &crate::__CL_LAYOUTS as *const crate::Layouts,
                        )
                    };
                    if __cl_code != 0 {
                        unsafe { crate::__cl_fault_panic(__cl_code) }
                    }
                }
            } else {
                let ret_ty = parse_ty_str(&rust_type(&action.ret, &model.structs))?;
                quote! {
                    let mut __cl_out = std::mem::MaybeUninit::<#ret_ty>::uninit();
                    #lookup_bind
                    let __cl_code = unsafe {
                        __cl_f(
                            #self_expr,
                            #(#arg_exprs,)*
                            std::ptr::addr_of_mut!(__cl_out) as *mut u8,
                            &crate::__CL_LAYOUTS as *const crate::Layouts,
                        )
                    };
                    if __cl_code != 0 {
                        unsafe { crate::__cl_fault_panic(__cl_code) }
                    }
                    unsafe { __cl_out.assume_init() }
                }
            };
            let body: syn::Block = syn::parse2(quote!({ #call }))
                .map_err(|e| format!("parse dispatch body {}: {e}", action.name))?;
            methods.push(quote!(#sig #body));
        }
        let tokens = quote! {
            impl #generics #trait_ident<#(#generic_args),*> for #comp_ident<#(#generic_args),*> #where_clause {
                #(#methods)*
            }
        };
        push_tokens(&mut out, &tokens);
        out.push_str("\n\n");
    }
    Ok(out)
}

/// One extern decl line plus its owning module key, used
/// to chunk the decl crate(s) by owner in the split stub.
pub struct DeclItem {
    pub name: String,
    pub owner: String,
    pub line: String,
}

fn decl_owner_module(model: &Model, type_name: &str) -> String {
    if let Some(comp) = model.components.get(type_name) {
        if !comp.module_path.is_empty() {
            return comp.module_path.join("_");
        }
    }
    if let Some(st) = model.structs.get(type_name) {
        // rust_path is crate::<module>::<Type> (or bare).
        let segs: Vec<&str> = st
            .rust_path
            .trim_start_matches("crate::")
            .split("::")
            .collect();
        if segs.len() > 1 {
            return segs[..segs.len() - 1].join("_");
        }
    }
    // Specialized names carry __<args> suffixes; the base
    // type name is the stable owner.
    type_name.split("__").next().unwrap_or(type_name).to_string()
}

fn action_decl_items(model: &Model) -> Vec<DeclItem> {
    let mut items = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        let owner = if comp.module_path.is_empty() {
            comp.name.clone()
        } else {
            comp.module_path.join("_")
        };
        for action in &comp.actions {
            let mut params = vec!["self_ptr: *mut u8".to_string()];
            for (i, _) in action.args.iter().enumerate() {
                params.push(format!("arg{i}: *const u8"));
            }
            params.push("out_ptr: *mut u8".to_string());
            params.push("desc: *const Layouts".to_string());
            let name = format!("__cl_{}_{}", comp.name, action.name);
            items.push(DeclItem {
                line: format!("    pub fn {name}({}) -> i32;\n", params.join(", ")),
                name,
                owner: owner.clone(),
            });
        }
    }
    items
}

/// Unspecialized generic-enum plain method with collected
/// instantiations: only the per-instantiation copies are
/// compiled (codegen sweep skip), so no base symbol exists.
fn is_unspecialized_generic_enum_pm(
    model: &Model,
    cname: &str,
    pm: &crate::model::PlainMethodDef,
) -> bool {
    pm.base_comp == cname
        && model
            .enums
            .get(cname)
            .map(|e| e.is_generic)
            .unwrap_or(false)
        && model
            .enum_instantiations
            .iter()
            .any(|i| i.base == cname)
}

fn method_decl_items(model: &Model, cg: &codegen::CodegenOutput) -> Vec<DeclItem> {
    let mut items = Vec::new();
    for ((cname, mname), pm) in &model.plain_methods {
        if let Some(comp) = model.components.get(cname) {
            if comp.is_generic {
                continue;
            }
        }
        if codegen::pm_is_generic(pm) {
            // Monomorphized per call site as a plaincall
            // instance; no __cl_method_ symbol exists.
            continue;
        }
        if is_unspecialized_generic_enum_pm(model, cname, pm) {
            continue;
        }
        if cg
            .fallback_plain_methods
            .contains(&format!("{cname}::{mname}"))
        {
            continue;
        }
        let mut params = vec!["self_ptr: *mut u8".to_string()];
        for i in 0..pm.args.len() {
            params.push(format!("arg{i}: *mut u8"));
        }
        if !pm.ret.is_unit() {
            params.push("out: *mut u8".to_string());
        }
        params.push("desc: *const Layouts".to_string());
        let name = format!("__cl_method_{cname}_{mname}");
        items.push(DeclItem {
            line: format!("    pub fn {name}({}) -> i32;\n", params.join(", ")),
            name,
            owner: decl_owner_module(model, cname),
        });
    }
    items
}

fn helper_decl_items(
    model: Option<&Model>,
    cg: &codegen::CodegenOutput,
    module_paths: &[Vec<String>],
) -> Vec<DeclItem> {
    let mut items = Vec::new();
    // Helper decl names embed the defining module path
    // (underscored) as a prefix; recover the owner by
    // longest module-path prefix match.
    let mut prefixes: Vec<String> = module_paths
        .iter()
        .filter(|p| !p.is_empty())
        .map(|p| p.join("_"))
        .collect();
    prefixes.sort_by_key(|p| std::cmp::Reverse(p.len()));
    prefixes.dedup();
    for (wrapper, argc) in &cg.compiled_helpers {
        let pure = codegen::pure_fn_name(wrapper);
        let mut params = Vec::new();
        for i in 0..*argc {
            params.push(format!("arg{i}: *const u8"));
        }
        params.push("out_ptr: *mut u8".to_string());
        params.push("desc: *const Layouts".to_string());
        let rest = pure.strip_prefix("__cl_pure_").unwrap_or(&pure);
        let owner = if let Some(impl_ty) = rest.strip_prefix("impl_") {
            let ty = impl_ty.split('_').next().unwrap_or(impl_ty);
            match model {
                Some(m) => decl_owner_module(m, ty),
                None => ty.to_string(),
            }
        } else {
            prefixes
                .iter()
                .find(|pre| {
                    rest.len() > pre.len()
                        && rest.starts_with(pre.as_str())
                        && rest.as_bytes()[pre.len()] == b'_'
                })
                .cloned()
                .unwrap_or_else(|| {
                    rest.split('_').next().unwrap_or(rest).to_string()
                })
        };
        items.push(DeclItem {
            line: format!("    pub fn {pure}({}) -> i32;\n", params.join(", ")),
            name: pure,
            owner,
        });
    }
    items
}

pub fn decl_items(
    model: &Model,
    cg: &codegen::CodegenOutput,
    module_paths: &[Vec<String>],
) -> Vec<DeclItem> {
    let mut items = action_decl_items(model);
    items.extend(method_decl_items(model, cg));
    items.extend(helper_decl_items(Some(model), cg, module_paths));
    items
}

fn extern_block(items: &[DeclItem]) -> String {
    if items.is_empty() {
        return String::new();
    }
    let mut s = String::from("extern \"C\" {\n");
    for it in items {
        s.push_str(&it.line);
    }
    s.push_str("}\n\n");
    s
}

fn extern_decls_source(model: &Model) -> String {
    // Monolithic stub: one extern block per kind, as before.
    let actions = action_decl_items(model);
    if actions.is_empty() {
        // Preserve the historical empty block.
        return "extern \"C\" {\n}\n\n".to_string();
    }
    extern_block(&actions)
}

fn plain_method_extern_decls_source(model: &Model, cg: &codegen::CodegenOutput) -> String {
    let items = method_decl_items(model, cg);
    extern_block(&items)
}

fn helper_extern_decls_source(cg: &codegen::CodegenOutput) -> String {
    // Owner is unused in the monolithic stub.
    let items = helper_decl_items(None, cg, &[]);
    extern_block(&items)
}

/// Fallback helper definitions only (batch 2): compiled
/// helpers are called directly as `__cl_pure_*` with desc,
/// so no forwarder is emitted for them. A helper the
/// frontend did not compile is defined here under that
/// same pure name/signature (rustc body, desc ignored),
/// keeping the call site uniform.
/// Call arg for a std-sig shim: canonical->std conversion,
/// with owned-Vec backing for slices of canonical
/// tuples/containers.
fn shim_call_arg(
    i: usize,
    ty: &Ty,
    model: &Model,
    lets: &mut Vec<String>,
) -> String {
    if let Ty::Ref(inner) = ty {
        if let Ty::Slice(elem) = inner.as_ref() {
            if ty_needs_conv(elem) {
                let conv = conv_expr("(*__cl_e)", elem, false, model);
                lets.push(format!(
                    "let a{i}_owned: Vec<_> = a{i}.iter().map(|__cl_e| {conv}).collect();"
                ));
                return format!("&a{i}_owned[..]");
            }
        }
    }
    conv_expr(&format!("a{i}"), ty, false, model)
}

fn helper_wrappers_source(model: &Model, cg: &codegen::CodegenOutput) -> String {
    let mut s = String::new();
    let mut all_helpers: Vec<&HelperDef> = Vec::new();
    for v in model.helper_overloads.values() {
        for h in v {
            all_helpers.push(h);
        }
    }
    if all_helpers.is_empty() {
        for h in model.helper_fns.values() {
            all_helpers.push(h);
        }
    }
    for h in all_helpers {
        if h.is_generic {
            continue;
        }
        if h.args.iter().any(|(_, t)| matches!(t, Ty::Unknown))
            || matches!(h.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown)
        {
            continue;
        }
        let mut params = Vec::new();
        let mut lets = Vec::new();
        let mut call_args = Vec::new();
        for (i, (_, ty)) in h.args.iter().enumerate() {
            match ty {
                Ty::RefMut(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *mut u8"));
                    if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                        lets.push(format!("let a{i} = unsafe {{ &mut *(arg{i} as *mut &mut {rt}) }};"));
                    } else {
                        lets.push(format!("let a{i} = unsafe {{ &mut *(arg{i} as *mut {rt}) }};"));
                    }
                }
                Ty::Ref(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                        lets.push(format!("let a{i} = unsafe {{ &*(arg{i} as *const &{rt}) }};"));
                    } else {
                        lets.push(format!("let a{i} = unsafe {{ &*(arg{i} as *const {rt}) }};"));
                    }
                }
                _ => {
                    let rt = rust_type(ty, &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    lets.push(format!("let a{i} = unsafe {{ std::ptr::read(arg{i} as *const {rt}) }};"));
                }
            }
            call_args.push(shim_call_arg(i, ty, model, &mut lets));
        }
        params.push("out: *mut u8".to_string());
        let module_prefix = match &h.module {
            Some(m) => format!("{}_", m.trim_start_matches("crate::").replace("::", "_")),
            None => String::new(),
        };
        let wname = format!("__cl_helper_{module_prefix}{}_{}", h.name, h.args.len());
        if cg.compiled_helpers.contains_key(&wname) {
            continue;
        }
        let pure = codegen::pure_fn_name(&wname);
        params.push("_desc: *const Layouts".to_string());
        let path = match &h.module {
            Some(m) if m.starts_with("impl::") => format!("{}::{}", &m[6..], h.name),
            Some(m) => format!("{m}::{}", h.name),
            None => h.name.clone(),
        };
        let call = format!("{path}({})", call_args.join(", "));
        let body = if h.ret.is_unit() {
            format!("{call};")
        } else {
            let rt = rust_type(&h.ret, &model.structs);
            let conv = conv_expr("r", &h.ret, true, model);
            format!("let r = {call}; let r = {conv}; unsafe {{ std::ptr::write(out as *mut {rt}, r); }}")
        };
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn {pure}({params}) -> i32 {{\n    {lets}\n    {body}\n    0\n}}\n\n",
            params = params.join(", "),
            lets = lets.join("\n    "),
            body = body,
        ));
    }
    for inst in &cg.helper_instances {
        let mut params = Vec::new();
        let mut lets = Vec::new();
        let mut call_args = Vec::new();
        for (i, (_, ty)) in inst.args.iter().enumerate() {
            match ty {
                Ty::RefMut(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *mut u8"));
                    if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                        lets.push(format!("let a{i} = unsafe {{ &mut *(arg{i} as *mut &mut {rt}) }};"));
                    } else {
                        lets.push(format!("let a{i} = unsafe {{ &mut *(arg{i} as *mut {rt}) }};"));
                    }
                }
                Ty::Ref(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                        lets.push(format!("let a{i} = unsafe {{ &*(arg{i} as *const &{rt}) }};"));
                    } else {
                        lets.push(format!("let a{i} = unsafe {{ &*(arg{i} as *const {rt}) }};"));
                    }
                }
                _ => {
                    let rt = rust_type(ty, &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    lets.push(format!("let a{i} = unsafe {{ std::ptr::read(arg{i} as *const {rt}) }};"));
                }
            }
            call_args.push(shim_call_arg(i, ty, model, &mut lets));
        }
        params.push("out: *mut u8".to_string());
        if cg.compiled_helpers.contains_key(&inst.wrapper_name) {
            continue;
        }
        let pure = codegen::pure_fn_name(&inst.wrapper_name);
        params.push("_desc: *const Layouts".to_string());
        let path = match &inst.module {
            Some(m) if m.starts_with("impl::") => format!("{}::{}", &m[6..], inst.name),
            Some(m) => format!("{m}::{}", inst.name),
            None => inst.name.clone(),
        };
        let turbofish = if inst.turbofish.is_empty() {
            String::new()
        } else {
            format!("::<{}>", inst.turbofish.join(", "))
        };
        let call = format!("{path}{turbofish}({})", call_args.join(", "));
        let body = if inst.ret.is_unit() {
            format!("{call};")
        } else {
            let rt = rust_type(&inst.ret, &model.structs);
            let conv = conv_expr("r", &inst.ret, true, model);
            format!("let r = {call}; let r = {conv}; unsafe {{ std::ptr::write(out as *mut {rt}, r); }}")
        };
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn {name}({params}) -> i32 {{\n    {lets}\n    {body}\n    0\n}}\n\n",
            name = pure,
            params = params.join(", "),
            lets = lets.join("\n    "),
            body = body,
        ));
    }
    s
}

fn len_has_param(l: &crate::types::ArrayLen) -> bool {
    matches!(l, crate::types::ArrayLen::Param(_))
}

fn ty_has_param(ty: &Ty) -> bool {
    match ty {
        Ty::Param(_) => true,
        Ty::Array(e, l) | Ty::PendingBatch(e, l) => ty_has_param(e) || len_has_param(l),
        Ty::Bits(l) => len_has_param(l),
        Ty::Slice(e) | Ty::Vec(e) | Ty::VecDeque(e) | Ty::Box(e)
        | Ty::Option(e) | Ty::Pending(e) | Ty::Next(e)
        | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) | Ty::Ref(e) | Ty::RefMut(e) => ty_has_param(e),
        Ty::Tuple(es) => es.iter().any(ty_has_param),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) | Ty::HashMap(a, r) | Ty::Result(a, r) => {
            ty_has_param(a) || ty_has_param(r)
        }
        Ty::StructInst(_, ts, cs) => ts.iter().any(ty_has_param) || cs.iter().any(len_has_param),
        Ty::EnumInst(_, ts, cs) => ts.iter().any(ty_has_param) || cs.iter().any(len_has_param),
        _ => false,
    }
}

fn wrappers_source(layouts: &LayoutPlan, model: &Model, cg: &codegen::CodegenOutput) -> String {
    let mut s = String::new();
    let mut emitted_consts: FastSet<String> = FastSet::default();
    for (name, _c) in &model.const_items {
        let name = name.clone();
        if !emitted_consts.insert(name.clone()) {
            continue;
        }
        let Some(cd) = model.consts.get(&name) else { continue; };
        if cd.ty.is_scalar() && cd.value_known {
            continue;
        }
        // Batch 6: a const whose initializer the frontend
        // compiled needs no shim; only honest fallbacks
        // keep the stub definition (same name, plain-call
        // ABI `(0, out, desc) -> i32`).
        if cg.const_compiled.contains(&name) {
            continue;
        }
        let rt = rust_type(&cd.ty, &model.structs);
        let path = model.const_paths.get(&name).cloned().unwrap_or_else(|| name.clone());
        let sym = crate::layouts::sanitize(&name);
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn __cl_const_{sym}(_self: *mut u8, out: *mut u8, _desc: *const u8) -> i32 {{\n    unsafe {{ std::ptr::write(out as *mut {rt}, {path}); }}\n    0\n}}\n\n"
        ));
    }
    // Bits ops and i128/u128 div/rem are frontend-emitted
    // synthetic definitions (batch 2), not stub shims.
    // Pending/Next/Poison/PendingBatch ops are inline
    // against canonical slot/batch layout (batch 5a).
    for ty in layouts.types.values() {
        match ty {
            Ty::LatencyCaller(arg, ret) => {
                let key = ty.key();
                let at = rust_type(arg, &model.structs);
                let rt = rust_type(ret, &model.structs);
                s.push_str(&format!(
                    r#"#[no_mangle]
pub extern "C" fn __cl_latcaller_{key}_rdy(ptr: *const u8) -> i32 {{
    let v = unsafe {{ &*(ptr as *const LatencyCaller<{at}, {rt}>) }};
    if v.rdy() {{ 1 }} else {{ 0 }}
}}

#[no_mangle]
pub extern "C" fn __cl_latcaller_{key}_call(ptr: *const u8, arg: *const u8) {{
    let v = unsafe {{ &*(ptr as *const LatencyCaller<{at}, {rt}>) }};
    let a = unsafe {{ std::ptr::read(arg as *const {at}) }};
    v.call(a);
}}

#[no_mangle]
pub extern "C" fn __cl_latcaller_{key}_resp_valid(ptr: *const u8) -> i32 {{
    let v = unsafe {{ &*(ptr as *const LatencyCaller<{at}, {rt}>) }};
    if v.resp_valid() {{ 1 }} else {{ 0 }}
}}

#[no_mangle]
pub extern "C" fn __cl_latcaller_{key}_resp(ptr: *const u8, out: *mut u8) {{
    let v = unsafe {{ &*(ptr as *const LatencyCaller<{at}, {rt}>) }};
    let r = v.resp();
    unsafe {{ std::ptr::write(out as *mut {rt}, r); }}
}}

"#
                ));
            }
            Ty::Caller(_, _) => {
                // No dispatch shims (batch 9e): compiled
                // call/rdy/try_call dispatch inline
                // through the binding entry trampolines.
            }
            Ty::Vec(elem) => {
                // Vec len/data are inline against the std
                // header (batch 8a); only the non-plain-data
                // clear fallback (element drop glue) keeps a
                // shim definition.
                let key = ty.key();
                let et = rust_type(elem, &model.structs);
                s.push_str(&format!(
                    r#"#[no_mangle]
pub extern "C" fn __cl_vec_{key}_clear(ptr: *mut u8) {{
    let v = unsafe {{ &mut *(ptr as *mut Vec<{et}>) }};
    v.clear();
}}

"#
                ));
            }
            _ => {}
        }
    }
    s
}

fn fault_message_source(dynamic: &[(i32, String)]) -> String {
    let mut arms = String::new();
    let standard: &[(i32, &str)] = &[
        (1, "CL hard error: set() on a valid unconsumed Pending slot (request would be silently overwritten)"),
        (2, "CL hard error: consume() on an invalid Pending slot"),
        (3, "CL hard error: second consume() of the same Pending lifecycle (exactly one consume per set)"),
        (6, "CL hard error: read of uninit state before any write (poison)"),
        (7, "CL hard error: peek() on an invalid Pending slot"),
        (8, "CL hard error: peek() on an invalid Next field"),
        (9, "CL hard error: take() on an invalid Next field"),
        (10, "CL hard error: rdy() on an unbound Caller interface"),
        (11, "CL hard error: call() to a caller with rdy() == false (guard violation; use try_call or establish readiness)"),
        (12, "CL hard error: try_consume() on an already-consumed Pending slot (second consume of one lifecycle)"),
        (13, "CL hard error: peek_mut() on an invalid Pending slot"),
        (14, "CL hard error: peek_mut() on a consumed Pending slot"),
        (99, "CL hard error: non-exhaustive match reached"),
        (3001, "attempt to add with overflow"),
        (3002, "attempt to subtract with overflow"),
        (3003, "attempt to multiply with overflow"),
        (3004, "attempt to divide by zero"),
        (3005, "attempt to divide with overflow"),
        (3006, "attempt to calculate the remainder with a divisor of zero"),
        (3007, "attempt to calculate the remainder with overflow"),
        (3008, "attempt to negate with overflow"),
        (3009, "attempt to compute with overflow in an integer method"),
        (5001, "called `Option::unwrap()` on a `None` value"),
        (6001, "CL hard error: push() on a full PendingBatch (len == capacity; entry would be lost)"),
        (7001, "Bits::get: index out of range"),
        (7002, "Bits::slice: lo out of range"),
    ];
    for (code, msg) in standard {
        arms.push_str(&format!("        {code} => {msg:?},\n"));
    }
    // Dynamic arms sorted by code and deduped: the table
    // text depends only on the fault set, not on entry
    // compile/merge order. (Same code with a different
    // message is rejected in codegen::emit_object.)
    let mut dynamic: Vec<&(i32, String)> = dynamic.iter().collect();
    dynamic.sort();
    dynamic.dedup();
    for (code, msg) in dynamic {
        arms.push_str(&format!("        {code} => {msg:?},\n"));
    }
    format!(
        r#"pub fn __cl_fault_message(code: i32) -> &'static str {{
    match code {{
{arms}        _ => "CL hard error: unknown fault",
    }}
}}

/// Panic with the fault message for `code`. Exported as
/// the plain symbol `__cl_fault_panic` so generated
/// wrappers in other crates can declare it `extern "C-unwind"`
/// (unwinding, so the panic propagates like a Rust panic)
/// instead of depending on the fault crate: a fault-table
/// change then recompiles only this crate and the main
/// crate, not every module crate with a wrapper. The
/// Rust name differs so the extern declaration in the
/// shared stub header does not clash with the definition
/// in the fault crate itself.
#[export_name = "__cl_fault_panic"]
pub extern "C-unwind" fn __cl_fault_panic_impl(code: i32) -> ! {{
    panic!("{{}}", __cl_fault_message(code))
}}

/// Host allocator for the frontend alloc family (batch
/// 8a): the fixed `__cl_alloc`/`__cl_realloc`/`__cl_free`
/// import set compiled code grows Vec/String/Box buffers
/// through. Native stub defines them over the std
/// allocator (so buffers interop with typed Vec/String
/// values); wasm hosts provide the same symbols over
/// linear memory. `old_size == 0` realloc is a fresh
/// allocation (the dangling empty-Vec pointer is never
/// passed to the allocator).
#[no_mangle]
pub extern "C" fn __cl_alloc(size: usize, align: usize) -> *mut u8 {{
    let size = size.max(1);
    let layout = std::alloc::Layout::from_size_align(size, align.max(1))
        .expect("__cl_alloc layout");
    let ptr = unsafe {{ std::alloc::alloc(layout) }};
    if ptr.is_null() {{
        std::alloc::handle_alloc_error(layout);
    }}
    ptr
}}

#[no_mangle]
pub extern "C" fn __cl_realloc(ptr: *mut u8, old_size: usize, new_size: usize, align: usize) -> *mut u8 {{
    if old_size == 0 {{
        return __cl_alloc(new_size, align);
    }}
    let layout = std::alloc::Layout::from_size_align(old_size, align.max(1))
        .expect("__cl_realloc layout");
    let new_ptr = unsafe {{ std::alloc::realloc(ptr, layout, new_size.max(1)) }};
    if new_ptr.is_null() {{
        std::alloc::handle_alloc_error(layout);
    }}
    new_ptr
}}

#[no_mangle]
pub extern "C" fn __cl_free(ptr: *mut u8, size: usize, align: usize) {{
    if size == 0 || ptr.is_null() {{
        return;
    }}
    let layout = std::alloc::Layout::from_size_align(size, align.max(1))
        .expect("__cl_free layout");
    unsafe {{ std::alloc::dealloc(ptr, layout) }};
}}

"#
    )
}

fn formal_prop_kind(attr: &syn::Attribute) -> Option<&'static str> {
    let name = attr.path().segments.last()?.ident.to_string();
    match name.as_str() {
        "invariant" => Some("invariant"),
        "assert_prop" => Some("assert_prop"),
        "assume_prop" => Some("assume_prop"),
        "cover_prop" => Some("cover_prop"),
        _ => None,
    }
}

fn item_has_attr(item: &syn::Item, name: &str) -> bool {
    let attrs: &[syn::Attribute] = match item {
        syn::Item::Struct(x) => &x.attrs,
        syn::Item::Enum(x) => &x.attrs,
        syn::Item::Impl(x) => &x.attrs,
        syn::Item::Fn(x) => &x.attrs,
        syn::Item::Trait(x) => &x.attrs,
        syn::Item::Mod(x) => &x.attrs,
        _ => &[],
    };
    attrs
        .iter()
        .any(|a| a.path().segments.last().map(|s| s.ident == name).unwrap_or(false))
}

fn use_tree_leaves(tree: &syn::UseTree, out: &mut Vec<String>) {
    match tree {
        syn::UseTree::Path(p) => use_tree_leaves(&p.tree, out),
        syn::UseTree::Name(n) => out.push(n.ident.to_string()),
        syn::UseTree::Rename(r) => out.push(r.ident.to_string()),
        syn::UseTree::Glob(_) => out.push("*".to_string()),
        syn::UseTree::Group(g) => {
            for t in &g.items {
                use_tree_leaves(t, out);
            }
        }
    }
}

fn model_has_name(model: &Model, name: &str) -> bool {
    model.structs.contains_key(name)
        || model.enums.contains_key(name)
        || model.components.contains_key(name)
        || model.consts.contains_key(name)
        || model.helper_fns.contains_key(name)
        || model.plain_fns.iter().any(|f| f == name)
}

fn ty_has_missing(model: &Model, ty: &Ty) -> bool {
    match ty {
        Ty::Struct(n) => !model.structs.contains_key(n),
        Ty::Enum(n) => !model.enums.contains_key(n),
        // Foreign component handle (single-file emit): the
        // stub imports it from ratchet_stdlib; not missing.
        Ty::CompHandle(_) => false,
        Ty::StructInst(n, ts, _) => {
            !model.structs.contains_key(n) || ts.iter().any(|t| ty_has_missing(model, t))
        }
        Ty::EnumInst(n, ts, _) => {
            !model.enums.contains_key(n) || ts.iter().any(|t| ty_has_missing(model, t))
        }
        Ty::Array(e, _) | Ty::Vec(e) | Ty::PendingBatch(e, _) | Ty::Option(e)
        | Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) | Ty::Ref(e)
        | Ty::RefMut(e) => ty_has_missing(model, e),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => {
            ty_has_missing(model, a) || ty_has_missing(model, r)
        }
        Ty::Tuple(es) => es.iter().any(|e| ty_has_missing(model, e)),
        _ => false,
    }
}

fn component_has_missing(model: &Model, name: &str) -> bool {
    model
        .components
        .get(name)
        .map(|c| c.fields.iter().any(|f| ty_has_missing(model, &f.ty)))
        .unwrap_or(true)
}

fn tokens_of(text: &str) -> Result<TokenStream, String> {
    text.parse::<TokenStream>()
        .map_err(|e| format!("parse cached expansion: {e}"))
}

/// Canonical layout (batch 4b): model structs/enums are
/// repr(C) in the emitted stub, so typed layout is
/// declaration-order / tagged-union canonical layout. Any
/// model repr (e.g. repr(u8) on a fieldless enum) is
/// replaced; the canonical tag is the discriminant.
fn set_repr_c(attrs: &mut Vec<syn::Attribute>) {
    attrs.retain(|a| !a.path().is_ident("repr"));
    attrs.push(syn::parse_quote!(#[repr(C)]));
}


/// Canonical container rewriting (batch 4c): `Option<T>` /
/// `Result<T, E>` / `(A, B)` type occurrences in stub
/// signatures and fields become `::ratchet::ClOpt` /
/// `ClRes` / `ClTupleN`, whose repr(C) layout is canonical.
/// Retained rustc bodies keep std types; conversion happens
/// at the shim/wrapper boundaries (`conv_expr`).
struct CanonTypeRewrite;

impl syn::visit_mut::VisitMut for CanonTypeRewrite {
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        match ty {
            syn::Type::Tuple(t) if !t.elems.is_empty() && t.elems.len() <= 8 => {
                let mut elems: Vec<syn::Type> = t.elems.iter().cloned().collect();
                for e in &mut elems {
                    self.visit_type_mut(e);
                }
                let name = syn::Ident::new(
                    &format!("ClTuple{}", elems.len()),
                    proc_macro2::Span::call_site(),
                );
                *ty = syn::parse_quote!(::ratchet::#name<#(#elems),*>);
            }
            syn::Type::Path(tp) if tp.qself.is_none() => {
                let seg = tp.path.segments.last().cloned();
                let canon = seg.as_ref().and_then(|seg| {
                    let (name, arity) = match seg.ident.to_string().as_str() {
                        "Option" => ("ClOpt", 1),
                        "Result" => ("ClRes", 2),
                        "VecDeque" => ("ClVecDeque", 1),
                        "HashMap" => ("ClHashMap", 2),
                        _ => return None,
                    };
                    let syn::PathArguments::AngleBracketed(ab) = &seg.arguments else {
                        return None;
                    };
                    let args: Vec<syn::Type> = ab
                        .args
                        .iter()
                        .filter_map(|a| match a {
                            syn::GenericArgument::Type(t) => Some(t.clone()),
                            _ => None,
                        })
                        .collect();
                    if args.len() == arity && ab.args.len() == arity {
                        Some((name, args))
                    } else {
                        None
                    }
                });
                match canon {
                    Some((name, mut args)) => {
                        for a in &mut args {
                            self.visit_type_mut(a);
                        }
                        let ident =
                            syn::Ident::new(name, proc_macro2::Span::call_site());
                        *ty = syn::parse_quote!(::ratchet::#ident<#(#args),*>);
                    }
                    None => syn::visit_mut::visit_type_mut(self, ty),
                }
            }
            _ => syn::visit_mut::visit_type_mut(self, ty),
        }
    }
}

fn rewrite_canon_type(ty: &mut syn::Type) {
    syn::visit_mut::VisitMut::visit_type_mut(&mut CanonTypeRewrite, ty);
}

fn rewrite_canon_generics(g: &mut syn::Generics) {
    syn::visit_mut::VisitMut::visit_generics_mut(&mut CanonTypeRewrite, g);
}

fn rewrite_canon_sig(sig: &mut syn::Signature) {
    for input in &mut sig.inputs {
        if let syn::FnArg::Typed(pt) = input {
            rewrite_canon_type(&mut pt.ty);
        }
    }
    if let syn::ReturnType::Type(_, ty) = &mut sig.output {
        rewrite_canon_type(ty);
    }
    rewrite_canon_generics(&mut sig.generics);
}


struct CanonExprRewrite;

impl syn::visit_mut::VisitMut for CanonExprRewrite {
    fn visit_expr_mut(&mut self, expr: &mut syn::Expr) {
        match expr {
            syn::Expr::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let replacement = match p.path.segments[0].ident.to_string().as_str() {
                    "None" => Some(quote!(::ratchet::ClOpt::None)),
                    "Some" => Some(quote!(::ratchet::ClOpt::Some)),
                    "Ok" => Some(quote!(::ratchet::ClRes::Ok)),
                    "Err" => Some(quote!(::ratchet::ClRes::Err)),
                    _ => None,
                };
                if let Some(ts) = replacement {
                    *expr = syn::parse_quote!(#ts);
                    return;
                }
                syn::visit_mut::visit_expr_mut(self, expr);
            }
            syn::Expr::Tuple(t) if !t.elems.is_empty() && t.elems.len() <= 8 => {
                let mut elems: Vec<syn::Expr> = t.elems.iter().cloned().collect();
                for e in &mut elems {
                    self.visit_expr_mut(e);
                }
                let name = syn::Ident::new(
                    &format!("ClTuple{}", elems.len()),
                    proc_macro2::Span::call_site(),
                );
                *expr = syn::parse_quote!(::ratchet::#name(#(#elems),*));
            }
            // `VecDeque::new()` / `HashMap::default()` (any
            // prefix path) -> canonical container (batch 8b).
            syn::Expr::Path(p) if p.qself.is_none() && p.path.segments.len() >= 2 => {
                let n = p.path.segments.len();
                let canon = match p.path.segments[n - 2].ident.to_string().as_str() {
                    "VecDeque" => Some("ClVecDeque"),
                    "HashMap" => Some("ClHashMap"),
                    _ => None,
                };
                match canon {
                    Some(name) => {
                        let mut args = p.path.segments[n - 2].arguments.clone();
                        if let syn::PathArguments::AngleBracketed(ab) = &mut args {
                            for a in &mut ab.args {
                                if let syn::GenericArgument::Type(t) = a {
                                    rewrite_canon_type(t);
                                }
                            }
                        }
                        let last = p.path.segments[n - 1].clone();
                        let ident =
                            syn::Ident::new(name, proc_macro2::Span::call_site());
                        *expr = syn::parse_quote!(::ratchet::#ident #args :: #last);
                    }
                    None => syn::visit_mut::visit_expr_mut(self, expr),
                }
            }
            _ => syn::visit_mut::visit_expr_mut(self, expr),
        }
    }
}


/// Retained-body rewriting for trait/plain impls whose
/// signatures/fields are canonical: constructors and
/// patterns for Option/Result/tuple become canonical.
/// Local std-typed annotations are not rewritten, so a body
/// that mixes std locals with canonical fields can still
/// fail to compile — honest stub error, never silent
/// layout mismatch.
#[derive(Clone, Copy, PartialEq)]
enum TryResidual {
    Opt,
    Res,
    Unknown,
}

struct CanonBodyRewrite<'m> {
    residual: TryResidual,
    pat_nested: bool,
    suppress_pure_ret: bool,
    tuple_literals: bool,
    model: Option<&'m Model>,
    /// Argument names whose canonical sig type is ClTupleN:
    /// `let (a, b) = key;` destructures a canonical tuple,
    /// so the pattern must be ClTupleN, not a std tuple.
    canon_tuple_args: FastSet<String>,
}

impl CanonBodyRewrite<'_> {
    fn visit_suppressed_tuple(&mut self, expr: &mut syn::Expr) {
        match expr {
            syn::Expr::Tuple(t) => {
                for e in &mut t.elems {
                    syn::visit_mut::VisitMut::visit_expr_mut(self, e);
                }
            }
            syn::Expr::Block(b) => {
                let n = b.block.stmts.len();
                for i in 0..n {
                    if i + 1 == n {
                        if let syn::Stmt::Expr(e, None) = &mut b.block.stmts[i] {
                            self.visit_suppressed_tuple(e);
                            continue;
                        }
                    }
                    syn::visit_mut::VisitMut::visit_stmt_mut(
                        self,
                        &mut b.block.stmts[i],
                    );
                }
            }
            syn::Expr::Match(m) => {
                syn::visit_mut::VisitMut::visit_expr_mut(self, &mut m.expr);
                for arm in &mut m.arms {
                    syn::visit_mut::VisitMut::visit_pat_mut(self, &mut arm.pat);
                    if let Some((_, guard)) = &mut arm.guard {
                        syn::visit_mut::VisitMut::visit_expr_mut(self, guard);
                    }
                    self.visit_suppressed_tuple(&mut arm.body);
                }
            }
            syn::Expr::If(i) => {
                syn::visit_mut::VisitMut::visit_expr_mut(self, &mut i.cond);
                let mut then_expr = syn::Expr::Block(syn::ExprBlock {
                    attrs: Vec::new(),
                    label: None,
                    block: i.then_branch.clone(),
                });
                self.visit_suppressed_tuple(&mut then_expr);
                if let syn::Expr::Block(b) = then_expr {
                    i.then_branch = b.block;
                }
                if let Some((_, else_expr)) = &mut i.else_branch {
                    self.visit_suppressed_tuple(else_expr);
                }
            }
            syn::Expr::Paren(p) => self.visit_suppressed_tuple(&mut p.expr),
            syn::Expr::Group(g) => self.visit_suppressed_tuple(&mut g.expr),
            syn::Expr::Call(_) => {
                let prev = self.suppress_pure_ret;
                self.suppress_pure_ret = true;
                syn::visit_mut::VisitMut::visit_expr_mut(self, expr);
                self.suppress_pure_ret = prev;
            }
            _ => syn::visit_mut::VisitMut::visit_expr_mut(self, expr),
        }
    }
}

impl syn::visit_mut::VisitMut for CanonBodyRewrite<'_> {
    fn visit_expr_mut(&mut self, expr: &mut syn::Expr) {
        let mut inner = CanonExprRewrite;
        // Reuse constructor rewriting for this node, then
        // recurse for patterns in nested bodies.
        match expr {
            syn::Expr::Tuple(t) if !self.tuple_literals => {
                for e in &mut t.elems {
                    syn::visit_mut::VisitMut::visit_expr_mut(self, e);
                }
            }
            syn::Expr::Path(_) | syn::Expr::Tuple(_) => {
                syn::visit_mut::VisitMut::visit_expr_mut(&mut inner, expr);
            }
            syn::Expr::Macro(m) => rewrite_canon_macro(&mut m.mac),
            syn::Expr::ForLoop(fl)
                if matches!(&*fl.pat, syn::Pat::Tuple(_))
                    && matches!(
                        &*fl.expr,
                        syn::Expr::MethodCall(mc)
                            if matches!(
                                mc.method.to_string().as_str(),
                                "drain" | "iter" | "iter_mut" | "into_iter"
                            )
                    ) =>
            {
                // Canonical container of tuples iterated
                // directly (PendingBatch<(usize, R)>.drain()):
                // items are ClTupleN. Chained adapters
                // (enumerate etc.) yield std tuples and are
                // not matched here.
                if let syn::Pat::Tuple(t) = &*fl.pat {
                    if !t.elems.is_empty() && t.elems.len() <= 8 {
                        let name = syn::Ident::new(
                            &format!("ClTuple{}", t.elems.len()),
                            proc_macro2::Span::call_site(),
                        );
                        let elems: Vec<syn::Pat> =
                            t.elems.iter().cloned().collect();
                        fl.pat =
                            Box::new(syn::parse_quote!(::ratchet::#name(#(#elems),*)));
                    }
                }
                syn::visit_mut::visit_expr_mut(self, expr);
            }
            syn::Expr::Let(l) if matches!(&*l.pat, syn::Pat::Tuple(_)) => {
                self.visit_pat_mut(&mut l.pat);
                self.visit_suppressed_tuple(&mut l.expr);
            }
            syn::Expr::Call(c) if self.model.is_some() => {
                // Direct pure-helper call from a retained
                // canonical body: helper sig is std, so
                // convert container args/ret at the boundary.
                let converted = (|| -> Option<syn::Expr> {
                    let syn::Expr::Path(p) = &*c.func else {
                        return None;
                    };
                    let segs: Vec<String> = p
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect();
                    if segs.len() < 2
                        || !segs[..segs.len() - 1].iter().any(|x| x == "pure")
                    {
                        return None;
                    }
                    let model = self.model?;
                    let (arg_tys, ret_ty) =
                        find_pure_call_sig(model, p, c.args.len())?;
                    if !arg_tys.iter().any(ty_needs_conv)
                        && !ty_needs_conv(&ret_ty)
                    {
                        return None;
                    }
                    let mut call = c.clone();
                    for (arg, ty) in call.args.iter_mut().zip(&arg_tys) {
                        syn::visit_mut::VisitMut::visit_expr_mut(self, arg);
                        if ty_needs_conv(ty) {
                            let src = arg.to_token_stream().to_string();
                            *arg = syn::parse_str(&conv_expr(
                                &format!("({src})"),
                                ty,
                                false,
                                model,
                            ))
                            .ok()?;
                        }
                    }
                    let call_ts = syn::Expr::Call(call).to_token_stream().to_string();
                    if ty_needs_conv(&ret_ty)
                        && !(self.suppress_pure_ret
                            && matches!(ret_ty, Ty::Tuple(_)))
                    {
                        syn::parse_str(&conv_expr(
                            &format!("({call_ts})"),
                            &ret_ty,
                            true,
                            model,
                        ))
                        .ok()
                    } else {
                        syn::parse_str(&call_ts).ok()
                    }
                })();
                match converted {
                    Some(e) => *expr = e,
                    None => syn::visit_mut::visit_expr_mut(self, expr),
                }
            }
            syn::Expr::MethodCall(mc)
                if matches!(
                    mc.method.to_string().as_str(),
                    "try_consume" | "try_call" | "try_resp"
                ) =>
            {
                // Runtime slot/caller APIs return std Option;
                // canonical stub bodies use the ClOpt variant.
                mc.method = syn::Ident::new(
                    &format!("{}_canon", mc.method),
                    proc_macro2::Span::call_site(),
                );
                syn::visit_mut::visit_expr_mut(self, expr);
            }
            syn::Expr::Try(t) if self.residual != TryResidual::Unknown => {
                let mut inner = (*t.expr).clone();
                self.visit_expr_mut(&mut inner);
                *expr = match self.residual {
                    TryResidual::Opt => syn::parse_quote!(
                        match #inner {
                            ::ratchet::ClOpt::Some(__cl_v) => __cl_v,
                            ::ratchet::ClOpt::None => {
                                return ::ratchet::ClOpt::None
                            }
                        }
                    ),
                    _ => syn::parse_quote!(
                        match #inner {
                            ::ratchet::ClRes::Ok(__cl_v) => __cl_v,
                            ::ratchet::ClRes::Err(__cl_e) => {
                                return ::ratchet::ClRes::Err(__cl_e)
                            }
                        }
                    ),
                };
            }
            _ => syn::visit_mut::visit_expr_mut(self, expr),
        }
    }
    fn visit_stmt_mut(&mut self, stmt: &mut syn::Stmt) {
        if let syn::Stmt::Macro(m) = stmt {
            rewrite_canon_macro(&mut m.mac);
        }
        // `let (a, b) = (x, y);` local destructuring: tuple
        // patterns stay std (enumerate etc.), so the tuple
        // literal feeding one stays std too.
        if let syn::Stmt::Local(local) = stmt {
            // `let (a, b): (T, U) = ...` annotation is
            // canonicalized to ClTupleN; pattern follows.
            if let syn::Pat::Type(pt) = &mut local.pat {
                if let syn::Pat::Tuple(t) = &*pt.pat {
                    if !t.elems.is_empty() && t.elems.len() <= 8 {
                        let name = syn::Ident::new(
                            &format!("ClTuple{}", t.elems.len()),
                            proc_macro2::Span::call_site(),
                        );
                        let elems: Vec<syn::Pat> =
                            t.elems.iter().cloned().collect();
                        pt.pat = Box::new(syn::parse_quote!(
                            ::ratchet::#name(#(#elems),*)
                        ));
                    }
                }
                syn::visit_mut::visit_stmt_mut(self, stmt);
                return;
            }
            // Canonical tuple destructured directly: method
            // return, canonical tuple argument, or a pure
            // helper whose tuple return needs conversion
            // (nested Option/Result elements must convert
            // too, so suppression would leave std elements
            // under canonical patterns).
            let canon_tuple_init = match local.init.as_ref().map(|i| &*i.expr) {
                Some(syn::Expr::MethodCall(_)) => true,
                Some(syn::Expr::Path(p))
                    if p.qself.is_none() && p.path.segments.len() == 1 =>
                {
                    self.canon_tuple_args
                        .contains(&p.path.segments[0].ident.to_string())
                }
                Some(syn::Expr::Call(c)) => {
                    let pure_ret_needs_conv = (|| -> Option<bool> {
                        let syn::Expr::Path(p) = &*c.func else {
                            return None;
                        };
                        let segs: Vec<String> = p
                            .path
                            .segments
                            .iter()
                            .map(|s| s.ident.to_string())
                            .collect();
                        if segs.len() < 2
                            || !segs[..segs.len() - 1].iter().any(|x| x == "pure")
                        {
                            return None;
                        }
                        let (_, ret_ty) =
                            find_pure_call_sig(self.model?, p, c.args.len())?;
                        Some(
                            matches!(ret_ty, Ty::Tuple(_)) && ty_needs_conv(&ret_ty),
                        )
                    })();
                    pure_ret_needs_conv.unwrap_or(false)
                }
                _ => false,
            };
            if matches!(local.pat, syn::Pat::Tuple(_)) && canon_tuple_init {
                if let syn::Pat::Tuple(t) = &local.pat {
                    if !t.elems.is_empty() && t.elems.len() <= 8 {
                        let name = syn::Ident::new(
                            &format!("ClTuple{}", t.elems.len()),
                            proc_macro2::Span::call_site(),
                        );
                        let elems: Vec<syn::Pat> =
                            t.elems.iter().cloned().collect();
                        local.pat =
                            syn::parse_quote!(::ratchet::#name(#(#elems),*));
                    }
                }
                syn::visit_mut::visit_stmt_mut(self, stmt);
                return;
            }
            if matches!(local.pat, syn::Pat::Tuple(_)) {
                if let Some(init) = &mut local.init {
                    self.visit_suppressed_tuple(&mut init.expr);
                    if let Some((_, diverge)) = &mut init.diverge {
                        self.visit_expr_mut(diverge);
                    }
                    self.visit_pat_mut(&mut local.pat);
                    return;
                }
            }
        }
        syn::visit_mut::visit_stmt_mut(self, stmt);
    }
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        rewrite_canon_type(ty);
    }
    fn visit_pat_mut(&mut self, pat: &mut syn::Pat) {
        match pat {
            syn::Pat::TupleStruct(ts)
                if ts.qself.is_none() && ts.path.segments.len() == 1 =>
            {
                let replacement = match ts.path.segments[0].ident.to_string().as_str() {
                    "Some" => Some(quote!(::ratchet::ClOpt::Some)),
                    "Ok" => Some(quote!(::ratchet::ClRes::Ok)),
                    "Err" => Some(quote!(::ratchet::ClRes::Err)),
                    _ => None,
                };
                if let Some(path_ts) = replacement {
                    ts.path = syn::parse_quote!(#path_ts);
                }
                let prev = self.pat_nested;
                self.pat_nested = true;
                for e in &mut ts.elems {
                    self.visit_pat_mut(e);
                }
                self.pat_nested = prev;
            }
            syn::Pat::Tuple(t)
                if self.pat_nested && !t.elems.is_empty() && t.elems.len() <= 8 =>
            {
                // Tuple nested in a constructor pattern is a
                // canonical tuple field; top-level tuple
                // patterns (enumerate, local destructuring)
                // stay std.
                let name = syn::Ident::new(
                    &format!("ClTuple{}", t.elems.len()),
                    proc_macro2::Span::call_site(),
                );
                let elems: Vec<syn::Pat> = t.elems.iter().cloned().collect();
                *pat = syn::parse_quote!(::ratchet::#name(#(#elems),*));
                if let syn::Pat::TupleStruct(ts) = pat {
                    for e in &mut ts.elems {
                        self.visit_pat_mut(e);
                    }
                }
            }
            syn::Pat::Struct(st) => {
                let prev = self.pat_nested;
                self.pat_nested = true;
                for f in &mut st.fields {
                    self.visit_pat_mut(&mut f.pat);
                }
                self.pat_nested = prev;
            }
            syn::Pat::Ident(id) if id.ident == "None" && id.subpat.is_none() => {
                *pat = syn::parse_quote!(::ratchet::ClOpt::None);
            }
            syn::Pat::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                if p.path.segments[0].ident == "None" {
                    p.path = syn::parse_quote!(::ratchet::ClOpt::None);
                }
            }
            _ => syn::visit_mut::visit_pat_mut(self, pat),
        }
    }
}


/// Assert-family macro bodies are token streams the expr
/// visitor cannot see; rewrite bare constructors at token
/// level inside them.
fn rewrite_canon_macro(mac: &mut syn::Macro) {
    let name = mac
        .path
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default();
    if !matches!(
        name.as_str(),
        "assert"
            | "debug_assert"
            | "assert_eq"
            | "assert_ne"
            | "debug_assert_eq"
            | "debug_assert_ne"
    ) {
        return;
    }
    fn rw(ts: TokenStream) -> TokenStream {
        let mut out = TokenStream::new();
        for tt in ts {
            match tt {
                proc_macro2::TokenTree::Ident(id) => {
                    let rep = match id.to_string().as_str() {
                        "Some" => Some(quote!(::ratchet::ClOpt::Some)),
                        "None" => Some(quote!(::ratchet::ClOpt::None)),
                        "Ok" => Some(quote!(::ratchet::ClRes::Ok)),
                        "Err" => Some(quote!(::ratchet::ClRes::Err)),
                        _ => None,
                    };
                    match rep {
                        Some(ts) => out.extend(ts),
                        None => out.extend([proc_macro2::TokenTree::Ident(id)]),
                    }
                }
                proc_macro2::TokenTree::Group(g) => {
                    out.extend([proc_macro2::TokenTree::Group(
                        proc_macro2::Group::new(g.delimiter(), rw(g.stream())),
                    )]);
                }
                other => out.extend([other]),
            }
        }
        out
    }
    mac.tokens = rw(mac.tokens.clone());
}

fn sig_mentions_model(sig: &syn::Signature, model: &Model) -> bool {
    let sig_ts = sig.to_token_stream().to_string();
    model
        .structs
        .keys()
        .chain(model.components.keys())
        .any(|n| {
            sig_ts
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|tok| tok == n)
        })
}

fn rewrite_canon_body_sig(
    block: &mut syn::Block,
    sig: Option<&syn::Signature>,
    model: Option<&Model>,
) {
    let residual = match sig.map(|s| &s.output) {
        Some(syn::ReturnType::Type(_, ty)) => match &**ty {
            syn::Type::Path(p) => match p
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .as_deref()
            {
                Some("ClOpt") => TryResidual::Opt,
                Some("ClRes") => TryResidual::Res,
                _ => TryResidual::Unknown,
            },
            _ => TryResidual::Unknown,
        },
        _ => TryResidual::Unknown,
    };
    // Std-sig retained body returning tuples: tuple
    // literals are std tuples, not canonical fields.
    fn ty_has_tuple(ty: &syn::Type) -> bool {
        match ty {
            syn::Type::Tuple(t) => !t.elems.is_empty(),
            syn::Type::Path(p) => p.path.segments.iter().any(|seg| {
                matches!(&seg.arguments, syn::PathArguments::AngleBracketed(ab)
                    if ab.args.iter().any(|a| matches!(a, syn::GenericArgument::Type(t) if ty_has_tuple(t))))
            }),
            syn::Type::Reference(r) => ty_has_tuple(&r.elem),
            syn::Type::Slice(sl) => ty_has_tuple(&sl.elem),
            syn::Type::Array(a) => ty_has_tuple(&a.elem),
            _ => false,
        }
    }
    let tuple_literals = match sig.map(|s| &s.output) {
        Some(syn::ReturnType::Type(_, ty)) => !ty_has_tuple(ty),
        _ => true,
    };
    let canon_tuple_args: FastSet<String> = sig
        .map(|s| {
            s.inputs
                .iter()
                .filter_map(|input| {
                    let syn::FnArg::Typed(pt) = input else {
                        return None;
                    };
                    let is_tuple = match &*pt.ty {
                        syn::Type::Tuple(t) => !t.elems.is_empty() && t.elems.len() <= 8,
                        syn::Type::Path(p) => p
                            .path
                            .segments
                            .last()
                            .map(|seg| seg.ident.to_string().starts_with("ClTuple"))
                            .unwrap_or(false),
                        _ => false,
                    };
                    if !is_tuple {
                        return None;
                    }
                    match &*pt.pat {
                        syn::Pat::Ident(id) => Some(id.ident.to_string()),
                        _ => None,
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    syn::visit_mut::VisitMut::visit_block_mut(
        &mut CanonBodyRewrite {
            residual,
            pat_nested: false,
            suppress_pure_ret: false,
            tuple_literals,
            model,
            canon_tuple_args,
        },
        block,
    );
}

fn rewrite_canon_expr(expr: &mut syn::Expr) {
    syn::visit_mut::VisitMut::visit_expr_mut(&mut CanonExprRewrite, expr);
}

/// Field types + `default = ...` attribute expressions.
fn rewrite_canon_fields(fields: &mut syn::Fields) {
    let iter: Vec<&mut syn::Field> = match fields {
        syn::Fields::Named(fs) => fs.named.iter_mut().collect(),
        syn::Fields::Unnamed(fs) => fs.unnamed.iter_mut().collect(),
        syn::Fields::Unit => Vec::new(),
    };
    for f in iter {
        rewrite_canon_type(&mut f.ty);
        for attr in &mut f.attrs {
            rewrite_canon_attr_default(attr);
        }
    }
}

fn rewrite_canon_attr_default(attr: &mut syn::Attribute) {
    let syn::Meta::List(list) = &attr.meta else {
        return;
    };
    let Ok(metas) = list.parse_args_with(
        syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
    ) else {
        return;
    };
    let mut changed = false;
    let mut out: Vec<TokenStream> = Vec::new();
    for meta in metas {
        match meta {
            syn::Meta::NameValue(mut nv) if nv.path.is_ident("default") => {
                rewrite_canon_expr(&mut nv.value);
                changed = true;
                out.push(nv.to_token_stream());
            }
            other => out.push(other.to_token_stream()),
        }
    }
    if changed {
        let path = attr.path().clone();
        *attr = syn::parse_quote!(#[#path(#(#out),*)]);
    }
}

/// Does this model type contain an Option/Result/tuple that
/// needs std<->canonical conversion at a retained-body
/// boundary? Struct/enum/slot payloads are already canonical
/// inside the stub type, so they do not recurse.
fn ty_needs_conv(ty: &Ty) -> bool {
    match ty {
        Ty::Option(_) | Ty::Result(_, _) | Ty::Tuple(_) => true,
        // Canonical containers (batch 8b) always convert at
        // a std boundary, even with plain elements.
        Ty::VecDeque(_) | Ty::HashMap(_, _) => true,
        Ty::Array(e, _)
        | Ty::Vec(e)
        | Ty::Box(e)
        | Ty::Slice(e) => ty_needs_conv(e),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => {
            ty_needs_conv(a) || ty_needs_conv(r)
        }
        Ty::Ref(e) | Ty::RefMut(e) => ty_needs_conv(e),
        _ => false,
    }
}

/// Conversion expression between the std form of `ty` and
/// its canonical form. `to_canon` converts std -> canonical.
/// Types whose conversion is not expressible by value
/// (references to containers, slots of containers) pass
/// through unchanged and surface as a stub type error —
/// honest failure, never silent layout mismatch.
fn conv_expr(expr: &str, ty: &Ty, to_canon: bool, model: &Model) -> String {
    if !ty_needs_conv(ty) {
        return expr.to_string();
    }
    match ty {
        Ty::Option(e) => {
            let inner = conv_expr("v", e, to_canon, model);
            if to_canon {
                format!("match {expr} {{ Some(v) => ::ratchet::ClOpt::Some({inner}), None => ::ratchet::ClOpt::None }}")
            } else {
                format!("match {expr} {{ ::ratchet::ClOpt::Some(v) => Some({inner}), ::ratchet::ClOpt::None => None }}")
            }
        }
        Ty::Result(o, e) => {
            let ok = conv_expr("v", o, to_canon, model);
            let err = conv_expr("v", e, to_canon, model);
            if to_canon {
                format!("match {expr} {{ Ok(v) => ::ratchet::ClRes::Ok({ok}), Err(v) => ::ratchet::ClRes::Err({err}) }}")
            } else {
                format!("match {expr} {{ ::ratchet::ClRes::Ok(v) => Ok({ok}), ::ratchet::ClRes::Err(v) => Err({err}) }}")
            }
        }
        Ty::Tuple(es) if !es.is_empty() && es.len() <= 8 => {
            let parts: Vec<String> = es
                .iter()
                .enumerate()
                .map(|(i, e)| conv_expr(&format!("__cl_v.{i}"), e, to_canon, model))
                .collect();
            if to_canon {
                format!("{{ let __cl_v = {expr}; ::ratchet::ClTuple{}({}) }}", es.len(), parts.join(", "))
            } else {
                format!("{{ let __cl_v = {expr}; ({},) }}", parts.join(", "))
            }
        }
        Ty::Vec(e) | Ty::VecDeque(e) => {
            let inner = conv_expr("v", e, to_canon, model);
            format!("{expr}.into_iter().map(|v| {inner}).collect()")
        }
        Ty::Box(e) => {
            let inner = conv_expr("*__cl_v", e, to_canon, model);
            format!("{{ let __cl_v = {expr}; ::std::boxed::Box::new({inner}) }}")
        }
        Ty::Array(e, _) => {
            let inner = conv_expr("v", e, to_canon, model);
            format!("{expr}.map(|v| {inner})")
        }
        Ty::HashMap(k, v) => {
            let kk = conv_expr("k", k, to_canon, model);
            let vv = conv_expr("v", v, to_canon, model);
            format!("{expr}.into_iter().map(|(k, v)| ({kk}, {vv})).collect()")
        }
        Ty::Ref(e) | Ty::RefMut(e)
            if matches!(&**e, Ty::Slice(_) | Ty::Array(_, _)) =>
        {
            // Slice/array of canonical tuples viewed as the
            // std form (or reverse): ClTupleN is repr(C)
            // declaration order, and the element types here
            // are plain structs/scalars whose std tuple
            // layout matches in practice; there is no
            // by-value conversion for a borrowed slice
            // without allocating (and leaking) per call.
            // Same layout-equivalence assumption as the
            // Caller pointer-read conversion below.
            let target = if to_canon {
                rust_type(ty, &model.structs)
            } else {
                crate::layouts::rust_type_std(ty, &model.structs)
            };
            if matches!(ty, Ty::RefMut(_)) {
                format!(
                    "unsafe {{ &mut *({expr} as *mut _ as *mut {target}) }}"
                )
            } else {
                format!("unsafe {{ &*({expr} as *const _ as *const {target}) }}")
            }
        }
        Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => {
            // Phantom arg/ret types only; layout identical.
            let target = if to_canon {
                rust_type(ty, &model.structs)
            } else {
                crate::layouts::rust_type_std(ty, &model.structs)
            };
            format!("unsafe {{ std::ptr::read(&({expr}) as *const _ as *const {target}) }}")
        }
        _ => expr.to_string(),
    }
}


/// Retained inherent method on a component / enum /
/// generic struct whose std signature mentions
/// Option/Result/tuple/container types: the body is
/// canonicalized (fields are canonical), so run it in a
/// closure returning the canonical type and convert
/// args/return at the boundary, keeping the public std
/// signature (Nova PL2CacheCL::peek_fresh returning
/// Option<(..)>; canonicalizing the sig itself breaks
/// stub callers/tests expecting std tuples).
fn canon_boundary_eligible(
    f: &syn::ImplItemFn,
    owner: &str,
    model: &Model,
) -> bool {
    let mname = f.sig.ident.to_string();
    let pm = model
        .plain_methods
        .get(&(owner.to_string(), mname.clone()))
        .or_else(|| {
            model
                .generic_plain_methods
                .get(&(owner.to_string(), mname.clone()))
        });
    let Some(pm) = pm else { return false };
    if f.sig.constness.is_some()
        || f.sig.asyncness.is_some()
        || f.sig.unsafety.is_some()
        || !f.sig.generics.params.is_empty()
        || (!ty_needs_conv(&pm.ret)
            && !pm.args.iter().any(|(_, t)| ty_needs_conv(t)))
    {
        return false;
    }
    let mut arg_idx = 0usize;
    for input in &f.sig.inputs {
        let syn::FnArg::Typed(pt) = input else { continue };
        let aty = pm.args.get(arg_idx).map(|(_, t)| t.clone());
        arg_idx += 1;
        let Some(aty) = aty else { continue };
        if !ty_needs_conv(&aty) {
            continue;
        }
        if !matches!(&*pt.pat, syn::Pat::Ident(_))
            || matches!(&*pt.ty, syn::Type::Reference(_))
        {
            return false;
        }
    }
    true
}

fn wrap_canon_boundary(
    f: &mut syn::ImplItemFn,
    std_sig: syn::Signature,
    owner: &str,
    model: &Model,
) {
    let mname = f.sig.ident.to_string();
    let pm = model
        .plain_methods
        .get(&(owner.to_string(), mname.clone()))
        .or_else(|| {
            model
                .generic_plain_methods
                .get(&(owner.to_string(), mname.clone()))
        });
    let Some(pm) = pm else {
        f.sig = std_sig;
        return;
    };
    if f.sig.constness.is_some()
        || f.sig.asyncness.is_some()
        || f.sig.unsafety.is_some()
        || !f.sig.generics.params.is_empty()
        || (!ty_needs_conv(&pm.ret)
            && !pm.args.iter().any(|(_, t)| ty_needs_conv(t)))
    {
        f.sig = std_sig;
        return;
    }
    // Arg shadows: std -> canonical for simple ident args.
    let mut prelude = String::new();
    let mut arg_idx = 0usize;
    for input in &std_sig.inputs {
        let syn::FnArg::Typed(pt) = input else { continue };
        let aty = pm.args.get(arg_idx).map(|(_, t)| t.clone());
        arg_idx += 1;
        let Some(aty) = aty else { continue };
        if !ty_needs_conv(&aty) {
            continue;
        }
        let syn::Pat::Ident(pi) = &*pt.pat else {
            f.sig = std_sig;
            return;
        };
        if matches!(&*pt.ty, syn::Type::Reference(_)) {
            f.sig = std_sig;
            return;
        }
        let name = pi.ident.to_string();
        let conv = conv_expr(&name, &aty, true, model);
        prelude.push_str(&format!("let {name} = {conv};\n"));
    }
    let canon_ret = match &f.sig.output {
        syn::ReturnType::Type(_, ty) => ty.to_token_stream().to_string(),
        syn::ReturnType::Default => "()".to_string(),
    };
    let body = f.block.to_token_stream().to_string();
    let ret_conv = if pm.ret.is_unit() {
        "__cl_ret".to_string()
    } else {
        conv_expr("__cl_ret", &pm.ret, false, model)
    };
    let wrapped = format!(
        "{{ {prelude} let __cl_ret: {canon_ret} = (|| -> {canon_ret} {body})(); {ret_conv} }}"
    );
    match syn::parse_str::<syn::Block>(&wrapped) {
        Ok(block) => {
            f.block = block;
            f.sig = std_sig;
        }
        Err(_) => {
            f.sig = std_sig;
        }
    }
}

fn emit_source_item(
    item: &syn::Item,
    model: &Model,
    out: &mut String,
    cg: &codegen::CodegenOutput,
    index: &ModuleIndex,
    ec: &mut ExpandCache,
    item_file: &str,
) -> Result<(), String> {
    let start = out.len();
    emit_source_item_inner(item, model, out, cg, index, ec)?;
    // Derive expansions carry `::std::file!()` for KDB
    // source locations; in the stub crate that would
    // name the stub file. Rewrite to the model source
    // file this item was parsed from (line literals in
    // the expansion are already the definition lines).
    if !item_file.is_empty() {
        let display = display_source_path(model, item_file);
        let tail = out[start..].replace(
            ":: std :: file ! ()",
            &format!("{display:?}"),
        );
        out.truncate(start);
        out.push_str(&tail);
    }
    Ok(())
}

fn emit_source_item_inner(
    item: &syn::Item,
    model: &Model,
    out: &mut String,
    cg: &codegen::CodegenOutput,
    index: &ModuleIndex,
    ec: &mut ExpandCache,
) -> Result<(), String> {
    match item {
        syn::Item::Struct(s) if item_has_attr(item, "cl_component") => {
            if component_has_missing(model, &s.ident.to_string()) {
                return Ok(());
            }
            let attr = s
                .attrs
                .iter()
                .find(|a| a.path().segments.last().map(|s| s.ident == "cl_component").unwrap_or(false))
                .map(attr_tokens)
                .unwrap_or_default();
            let cl_pos = s
                .attrs
                .iter()
                .position(|a| a.path().segments.last().map(|s| s.ident == "cl_component").unwrap_or(false))
                .unwrap_or(0);
            let mut formal_to_strip = Vec::new();
            for (i, a) in s.attrs.iter().enumerate() {
                if i < cl_pos {
                    if let Some(kind) = formal_prop_kind(a) {
                        // Validation only; result discarded.
                        // Cached success = empty text.
                        let a_attr = attr_tokens(a);
                        let a_item = s.to_token_stream();
                        ec.expand(
                            &format!("formal:{kind}"),
                            &a_attr,
                            &a_item,
                            || {
                                ratchet_derive::expand_formal_attr_item(
                                    kind,
                                    a_attr.clone(),
                                    a_item.clone(),
                                )
                                .map(|_| TokenStream::new())
                                .map_err(|e| format!("expand_{kind} {}: {e}", s.ident))
                            },
                        )?;
                        formal_to_strip.push(i);
                    }
                }
            }
            let mut s2 = s.clone();
            s2.attrs = s
                .attrs
                .iter()
                .enumerate()
                .filter(|(i, a)| {
                    !(a.path().segments.last().map(|s| s.ident == "cl_component").unwrap_or(false)
                        || formal_to_strip.contains(i))
                })
                .map(|(_, a)| a.clone())
                .collect();
            set_repr_c(&mut s2.attrs);
            rewrite_canon_fields(&mut s2.fields);
            rewrite_canon_generics(&mut s2.generics);
            let item_ts = s2.to_token_stream();
            let expanded = ec.expand("component", &attr, &item_ts, || {
                ratchet_derive::expand_component_item(attr.clone(), item_ts.clone())
                    .map_err(|e| format!("expand_component_item {}: {e}", s.ident))
            })?;
            let has_probe = model
                .components
                .get(&s.ident.to_string())
                .map(|c| c.actions.iter().any(|a| a.kind == ActionKind::Probe))
                .unwrap_or(false);
            if has_probe {
                let patched =
                    patch_component_expansion(tokens_of(&expanded)?, model)?;
                push_tokens(out, &patched);
            } else {
                out.push_str(&expanded);
            }
            out.push_str("\n\n");
        }
        syn::Item::Struct(s) => {
            let mut s2 = s.clone();
            let has_trace = strip_derive(&mut s2.attrs, "ClTrace");
            set_repr_c(&mut s2.attrs);
            rewrite_canon_fields(&mut s2.fields);
            rewrite_canon_generics(&mut s2.generics);
            push_tokens(out, &s2.to_token_stream());
            out.push_str("\n\n");
            if has_trace {
                let mut di: syn::DeriveInput = syn::parse_quote!(#s);
                di.attrs.clear();
                let di_ts = di.to_token_stream();
                let trace = ec.expand("trace", &TokenStream::new(), &di_ts, || {
                    ratchet_derive::expand_trace_derive(&di)
                        .map_err(|e| format!("expand_trace_derive {}: {e}", s.ident))
                })?;
                out.push_str(&trace);
                out.push_str("\n\n");
            }
        }
        syn::Item::Enum(e) => {
            let mut e2 = e.clone();
            let has_trace = strip_derive(&mut e2.attrs, "ClTrace");
            set_repr_c(&mut e2.attrs);
            for v in &mut e2.variants {
                rewrite_canon_fields(&mut v.fields);
            }
            rewrite_canon_generics(&mut e2.generics);
            push_tokens(out, &e2.to_token_stream());
            out.push_str("\n\n");
            if has_trace {
                let mut di: syn::DeriveInput = syn::parse_quote!(#e);
                di.attrs.clear();
                let di_ts = di.to_token_stream();
                let trace = ec.expand("trace", &TokenStream::new(), &di_ts, || {
                    ratchet_derive::expand_trace_derive(&di)
                        .map_err(|err| format!("expand_trace_derive {}: {err}", e.ident))
                })?;
                out.push_str(&trace);
                out.push_str("\n\n");
            }
        }
        syn::Item::Impl(imp) if item_has_attr(item, "cl_impl") => {
            if let syn::Type::Path(tp) = &*imp.self_ty {
                if let Some(seg) = tp.path.segments.last() {
                    if component_has_missing(model, &seg.ident.to_string()) {
                        return Ok(());
                    }
                }
            }
            let attr = imp
                .attrs
                .iter()
                .find(|a| a.path().segments.last().map(|s| s.ident == "cl_impl").unwrap_or(false))
                .map(attr_tokens)
                .unwrap_or_default();
            let mut imp2 = imp.clone();
            imp2.attrs.retain(|a| !a.path().segments.last().map(|s| s.ident == "cl_impl").unwrap_or(false));
            // Canonical sig types; bodies untouched (compiled
            // bodies are replaced, fallback bodies get a
            // conversion wrapper in patch_cl_impl).
            rewrite_canon_type(&mut imp2.self_ty);
            rewrite_canon_generics(&mut imp2.generics);
            for ii in &mut imp2.items {
                match ii {
                    syn::ImplItem::Fn(f) => rewrite_canon_sig(&mut f.sig),
                    syn::ImplItem::Const(c) => {
                        rewrite_canon_type(&mut c.ty);
                        rewrite_canon_expr(&mut c.expr);
                    }
                    syn::ImplItem::Type(t) => rewrite_canon_type(&mut t.ty),
                    _ => {}
                }
            }
            let item_ts = imp2.to_token_stream();
            let expanded = ec.expand("impl", &attr, &item_ts, || {
                ratchet_derive::expand_impl_item(attr.clone(), item_ts.clone())
                    .map_err(|e| format!("expand_impl_item: {e}"))
            })?;
            let needs_patch = match &*imp.self_ty {
                syn::Type::Path(tp) => tp
                    .path
                    .segments
                    .last()
                    .and_then(|seg| model.components.get(&seg.ident.to_string()))
                    .map(|c| {
                        !c.is_generic
                            || model
                                .instantiations
                                .iter()
                                .any(|i| i.comp_name == c.name)
                    })
                    .unwrap_or(false),
                _ => false,
            };
            if needs_patch {
                let patched = patch_cl_impl(tokens_of(&expanded)?, model, cg)?;
                push_tokens(out, &patched);
            } else {
                // Generic component with no instantiation in
                // this render: bodies retained with canonical
                // sig; canonicalize constructors/patterns.
                let mut file: syn::File = syn::parse2(tokens_of(&expanded)?)
                    .map_err(|e| format!("parse expanded cl_impl: {e}"))?;
                for item in &mut file.items {
                    if let syn::Item::Impl(imp) = item {
                        for ii in &mut imp.items {
                            if let syn::ImplItem::Fn(f) = ii {
                                let name = f.sig.ident.to_string();
                                if !name.starts_with("__cl_")
                                    && !name.ends_with("_ref")
                                {
                                    rewrite_canon_body_sig(&mut f.block, Some(&f.sig.clone()), Some(model));
                                }
                            }
                        }
                    }
                }
                push_tokens(out, &file.to_token_stream());
            }
            out.push_str("\n\n");
        }
        syn::Item::Impl(imp) if item_has_attr(item, "cl_pure") => {
            let mut imp2 = imp.clone();
            imp2.attrs.retain(|a| !a.path().segments.last().map(|s| s.ident == "cl_pure").unwrap_or(false));
            let item_ts = imp2.to_token_stream();
            let expanded = ec.expand("pure_impl", &TokenStream::new(), &item_ts, || {
                ratchet_derive::expand_pure_impl(&imp2, &ratchet_derive::PureCtx::default())
                    .map_err(|e| format!("expand_pure_impl: {e}"))
            })?;
            let mut em: syn::ItemImpl = syn::parse2(tokens_of(&expanded)?)
                .map_err(|e| format!("parse expanded pure impl: {e}"))?;
            let tname = if let syn::Type::Path(tp) = &*em.self_ty {
                tp.path.segments.last().map(|s| s.ident.to_string())
            } else {
                None
            };
            if let Some(tname) = tname {
                patch_pure_impl(&mut em, &tname, model, cg);
            }
            push_tokens(out, &em.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Impl(imp) => {
            let mut patched = imp.clone();
            // Inherent impl on a component / enum / generic
            // struct: the retained generic body is
            // canonicalized (constructors/patterns become
            // ClOpt/ClRes/ClTuple); wrap_canon_boundary
            // converts at the std signature boundary — a
            // std `Option<..>` return against a
            // `ClOpt::Some(..)` body is E0308 (Nova
            // PL2CacheCL::peek_fresh). Plain
            // non-generic structs keep std sigs:
            // patch_plain_impl shims compiled bodies and
            // converts at the boundary.
            let canon_sig = imp.trait_.is_none()
                && match &*imp.self_ty {
                    syn::Type::Path(tp) => tp
                        .path
                        .segments
                        .last()
                        .map(|seg| {
                            let n = seg.ident.to_string();
                            model.components.contains_key(&n)
                                || model.enums.contains_key(&n)
                                || model
                                    .structs
                                    .get(&n)
                                    .map(|s| s.is_generic)
                                    .unwrap_or(false)
                        })
                        .unwrap_or(false),
                    _ => false,
                };
            let owner_name = match &*imp.self_ty {
                syn::Type::Path(tp) => tp
                    .path
                    .segments
                    .last()
                    .map(|seg| seg.ident.to_string())
                    .unwrap_or_default(),
                _ => String::new(),
            };
            if canon_sig {
                rewrite_canon_type(&mut patched.self_ty);
                rewrite_canon_generics(&mut patched.generics);
                for ii in &mut patched.items {
                    match ii {
                        syn::ImplItem::Const(c) => {
                            rewrite_canon_type(&mut c.ty);
                            rewrite_canon_expr(&mut c.expr);
                        }
                        syn::ImplItem::Type(t) => rewrite_canon_type(&mut t.ty),
                        _ => {}
                    }
                }
            }
            for ii in &mut patched.items {
                if let syn::ImplItem::Fn(f) = ii {
                    if canon_sig
                        && canon_boundary_eligible(f, &owner_name, model)
                    {
                        let std_sig = f.sig.clone();
                        rewrite_canon_sig(&mut f.sig);
                        rewrite_canon_body_sig(
                            &mut f.block,
                            Some(&f.sig.clone()),
                            Some(model),
                        );
                        wrap_canon_boundary(f, std_sig, &owner_name, model);
                    } else {
                        rewrite_canon_body_sig(
                            &mut f.block,
                            Some(&f.sig.clone()),
                            Some(model),
                        );
                    }
                }
            }
            if patched.trait_.is_some() {
                // Trait sigs are canonical (below); impl sigs
                // must match. Bodies untouched.
                rewrite_canon_type(&mut patched.self_ty);
                rewrite_canon_generics(&mut patched.generics);
                if let Some((_, path, _)) = &mut patched.trait_ {
                    let mut ty = syn::Type::Path(syn::TypePath {
                        qself: None,
                        path: path.clone(),
                    });
                    rewrite_canon_type(&mut ty);
                    if let syn::Type::Path(tp) = ty {
                        *path = tp.path;
                    }
                }
                for ii in &mut patched.items {
                    match ii {
                        syn::ImplItem::Fn(f) => rewrite_canon_sig(&mut f.sig),
                        syn::ImplItem::Const(c) => {
                            rewrite_canon_type(&mut c.ty);
                            rewrite_canon_expr(&mut c.expr);
                        }
                        syn::ImplItem::Type(t) => rewrite_canon_type(&mut t.ty),
                        _ => {}
                    }
                }
            }
            if imp.trait_.is_none() {
                if let syn::Type::Path(tp) = &*imp.self_ty {
                    if let Some(seg) = tp.path.segments.last() {
                        let n = seg.ident.to_string();
                        let has_struct_item = index.struct_item_names.contains(&n);
                        let is_enum = model.enums.contains_key(&n);
                        if !model.structs.contains_key(&n) && !has_struct_item && !is_enum {
                            return Ok(());
                        }
                        if model.components.contains_key(&n) && component_has_missing(model, &n) {
                            return Ok(());
                        }
                        // Enum inherent impls (Nova
                        // CPredEngine::from_u8) are retained
                        // as-is; patch_plain_impl shims only
                        // plain structs.
                        if !model.components.contains_key(&n) && !is_enum {
                            patch_plain_impl(&mut patched, &n, model, cg);
                        }
                    }
                }
            }
            push_tokens(out, &patched.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Fn(f) if item_has_attr(item, "spec") => {
            let item_ts = f.to_token_stream();
            let expanded = ec.expand("spec", &TokenStream::new(), &item_ts, || {
                ratchet_derive::expand_spec_item(item_ts.clone())
                    .map_err(|e| format!("expand_spec_item {}: {e}", f.sig.ident))
            })?;
            out.push_str(&expanded);
            out.push_str("\n\n");
        }
        syn::Item::Fn(f) => {
            let mut f2 = f.clone();
            let is_helper = model.helper_fns.values().any(|h| h.is_pure && h.name == f.sig.ident.to_string())
                || model
                    .helper_overloads
                    .values()
                    .any(|v| v.iter().any(|h| h.is_pure && h.name == f.sig.ident.to_string()));
            let sig_mentions_model = sig_mentions_model(&f.sig, model);
            if !is_helper && sig_mentions_model {
                // Driver/plain fn: sig stays std, body may
                // touch canonical fields.
                rewrite_canon_body_sig(
                    &mut f2.block,
                    Some(&f2.sig.clone()),
                    Some(model),
                );
            }
            push_tokens(out, &f2.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Trait(t) if item_has_attr(item, "cl_interface") => {
            let mut t2 = t.clone();
            t2.attrs.retain(|a| !a.path().segments.last().map(|s| s.ident == "cl_interface").unwrap_or(false));
            rewrite_canon_generics(&mut t2.generics);
            for ii in &mut t2.items {
                match ii {
                    syn::TraitItem::Fn(f) => rewrite_canon_sig(&mut f.sig),
                    syn::TraitItem::Const(c) => rewrite_canon_type(&mut c.ty),
                    syn::TraitItem::Type(t) => {
                        rewrite_canon_generics(&mut t.generics);
                        if let Some((_, ty)) = &mut t.default {
                            rewrite_canon_type(ty);
                        }
                    }
                    _ => {}
                }
            }
            let item_ts = t2.to_token_stream();
            let expanded = ec.expand("interface", &TokenStream::new(), &item_ts, || {
                ratchet_derive::expand_interface_item(item_ts.clone())
                    .map_err(|e| format!("expand_interface_item {}: {e}", t.ident))
            })?;
            out.push_str(&expanded);
            out.push_str("\n\n");
        }
        syn::Item::Trait(t) => {
            let mut t2 = t.clone();
            rewrite_canon_generics(&mut t2.generics);
            for ii in &mut t2.items {
                match ii {
                    syn::TraitItem::Fn(f) => {
                        rewrite_canon_sig(&mut f.sig);
                        if let Some(block) = &mut f.default {
                            rewrite_canon_body_sig(block, Some(&f.sig.clone()), Some(model));
                        }
                    }
                    syn::TraitItem::Const(c) => rewrite_canon_type(&mut c.ty),
                    syn::TraitItem::Type(t) => {
                        rewrite_canon_generics(&mut t.generics);
                        if let Some((_, ty)) = &mut t.default {
                            rewrite_canon_type(ty);
                        }
                    }
                    _ => {}
                }
            }
            push_tokens(out, &t2.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Const(c) => {
            let mut c2 = c.clone();
            rewrite_canon_type(&mut c2.ty);
            rewrite_canon_expr(&mut c2.expr);
            push_tokens(out, &c2.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Type(t) => {
            let mut t2 = t.clone();
            rewrite_canon_type(&mut t2.ty);
            rewrite_canon_generics(&mut t2.generics);
            push_tokens(out, &t2.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Use(u) => {
            push_tokens(out, &u.to_token_stream());
            out.push_str("\n\n");
        }
        syn::Item::Mod(m) => {
            if m.content.is_some() {
                push_tokens(out, &m.to_token_stream());
                out.push_str("\n\n");
            }
        }
        _ => {}
    }
    Ok(())
}

fn is_slice_ref_ty(ty: &syn::Type) -> bool {
    let syn::Type::Reference(r) = ty else {
        return false;
    };
    let mut inner = &*r.elem;
    loop {
        match inner {
            syn::Type::Group(g) => inner = &g.elem,
            syn::Type::Paren(p) => inner = &p.elem,
            syn::Type::Slice(_) => return true,
            _ => return false,
        }
    }
}

// The slot holding the (fat) reference must be materialized
// via MaybeUninit + ptr::write: both `&__cl_ref as *const _`
// and `let mut __cl_ref = name; addr_of_mut!(__cl_ref)` let
// rustc -O elide the stores into the slot entirely (the copy
// local is otherwise dead; only its address escapes as a raw
// pointer), so the frontend reads uninitialized stack as the
// slice ptr/len — release-only "invalid ELF magic" / segfault
// on load_elf_bytes. Verified by disassembly + minimal repro:
// addr_of_mut! copy and plain ptr::write inside the argument
// block both elide (the slot temporary's storage is dead
// before the call in MIR); write_volatile forces the stores,
// as does hoisting the slot binding out of the argument.
fn ref_arg_expr(name: &str, _mutable: bool) -> String {
    format!(
        "({{ let mut __cl_slot = std::mem::MaybeUninit::uninit();          std::ptr::write_volatile(__cl_slot.as_mut_ptr(), {name});          __cl_slot.as_mut_ptr() as *mut u8 }})"
    )
}

fn slice_ref_arg_expr(name: &str, _mutable: bool) -> String {
    format!(
        "({{ let mut __cl_slot = std::mem::MaybeUninit::uninit();          std::ptr::write_volatile(__cl_slot.as_mut_ptr(), {name});          __cl_slot.as_mut_ptr() as *mut u8 }})"
    )
}

fn patch_plain_impl(
    imp: &mut syn::ItemImpl,
    tname: &str,
    model: &Model,
    cg: &codegen::CodegenOutput,
) {
    if model
        .components
        .get(tname)
        .map(|c| c.is_generic)
        .unwrap_or(false)
    {
        return;
    }
    for item in imp.items.iter_mut() {
        let syn::ImplItem::Fn(f) = item else {
            continue;
        };
        if f.sig.constness.is_some()
            || f.sig.asyncness.is_some()
            || f.sig.unsafety.is_some()
            || !f.sig.generics.params.is_empty()
        {
            continue;
        }
        let mname = f.sig.ident.to_string();
        if !model.plain_methods.contains_key(&(tname.to_string(), mname.clone())) {
            continue;
        }
        if cg
            .fallback_plain_methods
            .contains(&format!("{tname}::{mname}"))
        {
            continue;
        }
        let Some(pm) = model.plain_methods.get(&(tname.to_string(), mname.clone())) else {
            continue;
        };
        let mut arg_exprs: Vec<String> = Vec::new();
        let mut prelude: Vec<String> = Vec::new();
        let mut arg_idx = 0usize;
        let mut ok = true;
        for input in &f.sig.inputs {
            match input {
                syn::FnArg::Receiver(r) => {
                    if r.reference.is_some() {
                        if r.mutability.is_some() {
                            arg_exprs.push("(self as *mut _) as *mut u8".to_string());
                        } else {
                            arg_exprs.push("(self as *const _) as *mut u8".to_string());
                        }
                    } else {
                        arg_exprs.push("std::ptr::addr_of!(self) as *mut u8".to_string());
                    }
                }
                syn::FnArg::Typed(pt) => {
                    let syn::Pat::Ident(pi) = &*pt.pat else {
                        ok = false;
                        break;
                    };
                    let name = pi.ident.to_string();
                    let aty = pm.args.get(arg_idx).map(|(_, t)| t.clone());
                    arg_idx += 1;
                    match &*pt.ty {
                        syn::Type::Reference(r) if r.mutability.is_some() => {
                            if aty.as_ref().map(ty_needs_conv).unwrap_or(false) {
                                // &Option<T> etc: canonical bytes
                                // cannot be produced through the
                                // reference; keep the rustc body.
                                ok = false;
                                break;
                            }
                            arg_exprs.push(ref_arg_expr(&name, true));
                        }
                        syn::Type::Reference(_) => {
                            if aty.as_ref().map(ty_needs_conv).unwrap_or(false) {
                                ok = false;
                                break;
                            }
                            arg_exprs.push(ref_arg_expr(&name, false));
                        }
                        _ => {
                            if let Some(aty) = &aty {
                                if ty_needs_conv(aty) {
                                    // Std sig, canonical compiled
                                    // bytes: convert into a local.
                                    let conv = conv_expr(&name, aty, true, model);
                                    prelude.push(format!(
                                        "let __cl_conv_{name} = {conv};"
                                    ));
                                    arg_exprs.push(format!(
                                        "std::ptr::addr_of!(__cl_conv_{name}) as *mut u8"
                                    ));
                                    continue;
                                }
                            }
                            arg_exprs.push(format!("std::ptr::addr_of!({name}) as *mut u8"));
                        }
                    }
                }
            }
        }
        if !ok {
            continue;
        }
        if !f
            .sig
            .inputs
            .iter()
            .any(|i| matches!(i, syn::FnArg::Receiver(_)))
        {
            arg_exprs.insert(0, "std::ptr::null_mut()".to_string());
        }
        let sym = syn::Ident::new(
            &format!("__cl_method_{tname}_{mname}"),
            proc_macro2::Span::call_site(),
        );
        let desc = "&crate::__CL_LAYOUTS as *const crate::Layouts";
        let prelude_ts: proc_macro2::TokenStream =
            prelude.join("\n").parse().unwrap_or_default();
        let body: syn::Block = if pm.ret.is_unit() {
            arg_exprs.push(desc.to_string());
            let args_ts: proc_macro2::TokenStream = arg_exprs.join(", ").parse().unwrap();
            syn::parse_quote!({
                #prelude_ts
                unsafe {
                    crate::#sym(#args_ts);
                }
            })
        } else {
            let rty = parse_ty_str(&rust_type(&pm.ret, &model.structs))
                .unwrap_or_else(|_| syn::parse_quote!(()));
            arg_exprs.push("out.as_mut_ptr() as *mut u8".to_string());
            arg_exprs.push(desc.to_string());
            let args_ts: proc_macro2::TokenStream = arg_exprs.join(", ").parse().unwrap();
            let conv_ret: proc_macro2::TokenStream =
                conv_expr("__cl_ret", &pm.ret, false, model)
                    .parse()
                    .unwrap_or_else(|_| quote!(__cl_ret));
            syn::parse_quote!({
                #prelude_ts
                let mut out = std::mem::MaybeUninit::<#rty>::uninit();
                unsafe {
                    crate::#sym(#args_ts);
                }
                let __cl_ret = unsafe { out.assume_init() };
                #conv_ret
            })
        };
        f.block = body;
    }
}


fn find_helper_any(
    model: &Model,
    name: &str,
    arity: usize,
) -> Option<(Vec<Ty>, Ty)> {
    let mut found: Vec<(Vec<Ty>, Ty)> = Vec::new();
    for v in model.helper_overloads.values() {
        for h in v {
            if h.name == name && h.args.len() == arity {
                found.push((
                    h.args.iter().map(|(_, t)| t.clone()).collect(),
                    h.ret.clone(),
                ));
            }
        }
    }
    if found.is_empty() {
        for h in model.helper_fns.values() {
            if h.name == name && h.args.len() == arity {
                found.push((
                    h.args.iter().map(|(_, t)| t.clone()).collect(),
                    h.ret.clone(),
                ));
            }
        }
    }
    // Duplicate helper names in different modules (Nova
    // int_iq/mem_iq both define pure::entry_is_wrong_path)
    // are unambiguous for conversion when every candidate
    // has the identical signature.
    if !found.is_empty() && found.iter().all(|f| f == &found[0]) {
        found.into_iter().next()
    } else {
        None
    }
}

/// Signature of a `pure::...` call from a retained canonical
/// body, for std<->canonical conversion at the boundary:
/// a pure helper (`pure::fn(..)`), or a plain / generic
/// plain method through the re-export
/// (`pure::Flit::encode(flit)`,
/// `pure::Packer::<2>::put_step(p, ..)`), whose receiver is
/// the first explicit argument. The retained stub body of
/// such a method keeps its std signature, so its
/// Option/Result/tuple return needs the same conversion a
/// helper return does (match patterns in the canonical
/// body are ClOpt/ClRes).
fn find_pure_call_sig(
    model: &Model,
    p: &syn::ExprPath,
    arity: usize,
) -> Option<(Vec<Ty>, Ty)> {
    let segs: Vec<String> = p
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    if let Some(sig) = find_helper_any(model, segs.last()?, arity) {
        return Some(sig);
    }
    if segs.len() < 3 {
        return None;
    }
    let tname = &segs[segs.len() - 2];
    let mname = segs.last()?;
    let (pm, generic_owner) = match model
        .plain_methods
        .get(&(tname.clone(), mname.clone()))
    {
        Some(pm) => (pm, false),
        None => (
            model
                .generic_plain_methods
                .get(&(tname.clone(), mname.clone()))?,
            true,
        ),
    };
    let receiver = !matches!(pm.self_kind, SelfKind::None);
    if arity != pm.args.len() + usize::from(receiver) {
        return None;
    }
    // Exact instantiation name from literal turbofish
    // consts (`Packer::<2>` -> `Packer__2`); conversion
    // only needs the shape, so a parameter-dependent
    // turbofish keeps the base name.
    let mangled = if generic_owner {
        let seg = &p.path.segments[segs.len() - 2];
        let mut parts: Vec<String> = Vec::new();
        if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
            for a in &ab.args {
                match a {
                    syn::GenericArgument::Const(syn::Expr::Lit(l)) => {
                        if let syn::Lit::Int(i) = &l.lit {
                            parts.push(i.base10_digits().to_string());
                        }
                    }
                    syn::GenericArgument::Const(syn::Expr::Path(cp))
                        if cp.path.segments.len() == 1 =>
                    {
                        let n = cp.path.segments[0].ident.to_string();
                        if let Some(c) = model.consts.get(&n) {
                            if c.value_known {
                                parts.push(c.value.to_string());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if parts.is_empty() {
            tname.clone()
        } else {
            format!("{tname}__{}", parts.join("__"))
        }
    } else {
        tname.clone()
    };
    let owner_ty = if model.enums.contains_key(tname) {
        Ty::Enum(tname.clone())
    } else {
        Ty::Struct(mangled.clone())
    };
    let mut arg_tys: Vec<Ty> = Vec::new();
    if receiver {
        arg_tys.push(match pm.self_kind {
            SelfKind::Ref => Ty::Ref(Box::new(owner_ty)),
            SelfKind::MutRef => Ty::RefMut(Box::new(owner_ty)),
            _ => owner_ty,
        });
    }
    arg_tys.extend(
        pm.args
            .iter()
            .map(|(_, t)| codegen::subst_self_ty(t, tname, &mangled)),
    );
    let ret_ty = codegen::subst_self_ty(&pm.ret, tname, &mangled);
    Some((arg_tys, ret_ty))
}

fn find_helper(
    model: &Model,
    module: Option<&str>,
    name: &str,
    arity: usize,
) -> Option<(Vec<Ty>, Ty)> {
    let mut all: Vec<&HelperDef> = Vec::new();
    for v in model.helper_overloads.values() {
        all.extend(v.iter());
    }
    if all.is_empty() {
        all.extend(model.helper_fns.values());
    }
    all.into_iter()
        .find(|h| {
            h.name == name
                && h.args.len() == arity
                && h.module.as_deref() == module
        })
        .map(|h| {
            (
                h.args.iter().map(|(_, t)| t.clone()).collect(),
                h.ret.clone(),
            )
        })
}

/// Arg pointer exprs + conversion prelude for a compiled
/// helper call from a std-sig wrapper. `None` when a
/// reference arg needs conversion (keep the rustc body).
fn helper_arg_exprs(
    sig: &syn::Signature,
    arg_tys: &[Ty],
    model: &Model,
) -> Option<(Vec<String>, Vec<String>)> {
    let mut arg_exprs: Vec<String> = Vec::new();
    let mut prelude: Vec<String> = Vec::new();
    let mut idx = 0usize;
    for input in &sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return None;
        };
        let syn::Pat::Ident(pi) = &*pt.pat else {
            return None;
        };
        let name = pi.ident.to_string();
        let aty = arg_tys.get(idx);
        idx += 1;
        match &*pt.ty {
            syn::Type::Reference(r) if r.mutability.is_some() => {
                if aty.map(ty_needs_conv).unwrap_or(false) {
                    return None;
                }
                if is_slice_ref_ty(&pt.ty) {
                    arg_exprs.push(slice_ref_arg_expr(&name, true));
                } else {
                    arg_exprs.push(format!("({name} as *mut _) as *mut u8"));
                }
            }
            syn::Type::Reference(_) => {
                if aty.map(ty_needs_conv).unwrap_or(false) {
                    return None;
                }
                if is_slice_ref_ty(&pt.ty) {
                    arg_exprs.push(slice_ref_arg_expr(&name, false));
                } else {
                    arg_exprs.push(format!("({name} as *const _) as *const u8"));
                }
            }
            _ => {
                if let Some(aty) = aty {
                    if ty_needs_conv(aty) {
                        let conv = conv_expr(&name, aty, true, model);
                        prelude.push(format!("let __cl_conv_{name} = {conv};"));
                        arg_exprs.push(format!(
                            "std::ptr::addr_of!(__cl_conv_{name}) as *const u8"
                        ));
                        continue;
                    }
                }
                arg_exprs.push(format!("std::ptr::addr_of!({name}) as *const u8"));
            }
        }
    }
    Some((arg_exprs, prelude))
}

fn patch_pure_impl(
    imp: &mut syn::ItemImpl,
    tname: &str,
    model: &Model,
    cg: &codegen::CodegenOutput,
) {
    if std::env::var_os("RATCHET_FRONTEND_SKIP_HELPERS").is_some() {
        return;
    }
    let module_prefix = format!("impl_{tname}_");
    for item in imp.items.iter_mut() {
        let syn::ImplItem::Fn(f) = item else {
            continue;
        };
        if sig_mentions_model(&f.sig, model) {
            // Retained fallback body constructs canonical
            // struct fields; compiled wrapper replaces it.
            rewrite_canon_body_sig(&mut f.block, Some(&f.sig.clone()), Some(model));
        }
        if f.sig.constness.is_some() {
            continue;
        }
        if !f.sig.generics.params.is_empty() {
            continue;
        }
        if f.sig.inputs.iter().any(|i| matches!(i, syn::FnArg::Receiver(_))) {
            continue;
        }
        let arity = f.sig.inputs.len();
        let wname = format!("__cl_helper_{module_prefix}{}_{}", f.sig.ident, arity);
        if !cg.compiled_helpers.contains_key(&wname) {
            continue;
        }
        let pure = syn::Ident::new(
            &codegen::pure_fn_name(&wname),
            proc_macro2::Span::call_site(),
        );
        let (arg_tys, ret_ty) = find_helper(
            model,
            Some(&format!("impl::{tname}")),
            &f.sig.ident.to_string(),
            arity,
        )
        .unwrap_or_else(|| (Vec::new(), Ty::Unit));
        let Some((arg_exprs, prelude)) = helper_arg_exprs(&f.sig, &arg_tys, model)
        else {
            continue;
        };
        let prelude_ts: proc_macro2::TokenStream =
            prelude.join("\n").parse().unwrap_or_default();
        let args_str = if arg_exprs.is_empty() {
            String::new()
        } else {
            format!("{}, ", arg_exprs.join(", "))
        };
        let args_ts: proc_macro2::TokenStream = args_str.parse().unwrap();
        let trace = if std::env::var_os("RATCHET_FRONTEND_TRACE_HELPERS").is_some() {
            let msg = format!("pure {wname}");
            quote!(eprintln!(#msg);)
        } else {
            quote!()
        };
        let body: syn::Block = match &f.sig.output {
            syn::ReturnType::Default => syn::parse_quote!({
                #trace
                #prelude_ts
                unsafe {
                    crate::#pure(#args_ts std::ptr::null_mut(), &crate::__CL_LAYOUTS as *const crate::Layouts);
                }
            }),
            syn::ReturnType::Type(_, ty) => {
                let canon_ty = parse_ty_str(&rust_type(&ret_ty, &model.structs))
                    .unwrap_or_else(|_| (**ty).clone());
                let conv_ret: proc_macro2::TokenStream =
                    conv_expr("__cl_ret", &ret_ty, false, model)
                        .parse()
                        .unwrap_or_else(|_| quote!(__cl_ret));
                syn::parse_quote!({
                    #trace
                    #prelude_ts
                    let mut out = std::mem::MaybeUninit::<#canon_ty>::uninit();
                    unsafe {
                        crate::#pure(#args_ts out.as_mut_ptr() as *mut u8, &crate::__CL_LAYOUTS as *const crate::Layouts);
                    }
                    let __cl_ret = unsafe { out.assume_init() };
                    #conv_ret
                })
            }
        };
        f.sig.constness = None;
        f.block = body;
    }
}

fn patch_generic_pure_fn(
    f: &mut syn::ItemFn,
    module_str: &str,
    model: &Model,
    cg: &codegen::CodegenOutput,
) {
    if f.sig.constness.is_some() {
        return;
    }
    let mut const_params: Vec<String> = Vec::new();
    for p in &f.sig.generics.params {
        match p {
            syn::GenericParam::Const(c) => const_params.push(c.ident.to_string()),
            _ => return,
        }
    }
    if const_params.is_empty() {
        return;
    }
    let name = f.sig.ident.to_string();
    let arity = f.sig.inputs.len();
    let orig = f.block.clone();
    let mut stmts: Vec<syn::Stmt> = Vec::new();
    for inst in cg.helper_instances.iter() {
        if inst.module.as_deref() != Some(module_str)
            || inst.name != name
            || inst.args.len() != arity
        {
            continue;
        }
        let mut conds: Vec<String> = Vec::new();
        let mut ok = true;
        for p in &const_params {
            let Some((_, ty, val)) = inst.const_args.iter().find(|(n, _, _)| n == p) else {
                ok = false;
                break;
            };
            let lit = if matches!(ty, Ty::Bool) {
                if *val != 0 { "true".to_string() } else { "false".to_string() }
            } else {
                val.to_string()
            };
            conds.push(format!("{p} == {lit}"));
        }
        if !ok {
            continue;
        }
        let arg_tys: Vec<Ty> = inst.args.iter().map(|(_, t)| t.clone()).collect();
        let Some((arg_exprs, prelude)) = helper_arg_exprs(&f.sig, &arg_tys, model)
        else {
            continue;
        };
        let prelude_ts: proc_macro2::TokenStream =
            prelude.join("\n").parse().unwrap_or_default();
        let args_str = if arg_exprs.is_empty() {
            String::new()
        } else {
            format!("{}, ", arg_exprs.join(", "))
        };
        let args_ts: proc_macro2::TokenStream = args_str.parse().unwrap();
        let cond_ts: proc_macro2::TokenStream = conds.join(" && ").parse().unwrap();
        let pure = syn::Ident::new(
            &codegen::pure_fn_name(&inst.wrapper_name),
            proc_macro2::Span::call_site(),
        );
        let stmt: syn::Stmt = match &f.sig.output {
            syn::ReturnType::Default => syn::parse_quote!(
                if #cond_ts {
                    #prelude_ts
                    unsafe {
                        crate::#pure(#args_ts std::ptr::null_mut(), &crate::__CL_LAYOUTS as *const crate::Layouts);
                    }
                    return;
                }
            ),
            syn::ReturnType::Type(_, ty) => {
                let canon_ty = parse_ty_str(&rust_type(&inst.ret, &model.structs))
                    .unwrap_or_else(|_| (**ty).clone());
                let conv_ret: proc_macro2::TokenStream =
                    conv_expr("__cl_ret", &inst.ret, false, model)
                        .parse()
                        .unwrap_or_else(|_| quote!(__cl_ret));
                syn::parse_quote!(
                    if #cond_ts {
                        #prelude_ts
                        let mut out = std::mem::MaybeUninit::<#canon_ty>::uninit();
                        unsafe {
                            crate::#pure(#args_ts out.as_mut_ptr() as *mut u8, &crate::__CL_LAYOUTS as *const crate::Layouts);
                        }
                        let __cl_ret = unsafe { out.assume_init() };
                        let __cl_conv = #conv_ret;
                        return unsafe {
                            std::mem::transmute_copy(
                                &std::mem::ManuallyDrop::new(__cl_conv),
                            )
                        };
                    }
                )
            }
        };
        stmts.push(stmt);
    }
    if stmts.is_empty() {
        return;
    }
    stmts.extend(orig.stmts.into_iter());
    f.sig.constness = None;
    f.block = syn::parse_quote!({ #(#stmts)* });
}

fn patch_pure_module(
    m: &mut syn::ItemMod,
    path: &[String],
    model: &Model,
    cg: &codegen::CodegenOutput,
) {
    let module_str = format!("crate::{}", path.join("::"));
    let module_prefix = format!(
        "{}_",
        module_str.trim_start_matches("crate::").replace("::", "_")
    );
    let Some((_, items)) = &mut m.content else {
        return;
    };
    for item in items.iter_mut() {
        let syn::Item::Fn(f) = item else {
            continue;
        };
        if f.sig.constness.is_some() {
            continue;
        }
        if !f.sig.generics.params.is_empty() {
            if sig_mentions_model(&f.sig, model) {
                rewrite_canon_body_sig(
                    &mut f.block,
                    Some(&f.sig.clone()),
                    Some(model),
                );
            }
            patch_generic_pure_fn(f, &module_str, model, cg);
            continue;
        }
        let arity = f.sig.inputs.len();
        let wname = format!("__cl_helper_{module_prefix}{}_{}", f.sig.ident, arity);
        if !cg.compiled_helpers.contains_key(&wname) {
            if sig_mentions_model(&f.sig, model) {
                rewrite_canon_body_sig(
                    &mut f.block,
                    Some(&f.sig.clone()),
                    Some(model),
                );
            }
            continue;
        }
        let pure = syn::Ident::new(&codegen::pure_fn_name(&wname), proc_macro2::Span::call_site());
        let (arg_tys, ret_ty) = find_helper(
            model,
            Some(&module_str),
            &f.sig.ident.to_string(),
            arity,
        )
        .unwrap_or_else(|| (Vec::new(), Ty::Unit));
        let Some((arg_exprs, prelude)) = helper_arg_exprs(&f.sig, &arg_tys, model)
        else {
            continue;
        };
        let prelude_ts: proc_macro2::TokenStream =
            prelude.join("\n").parse().unwrap_or_default();
        let args_str = if arg_exprs.is_empty() {
            String::new()
        } else {
            format!("{}, ", arg_exprs.join(", "))
        };
        let args_ts: proc_macro2::TokenStream = args_str.parse().unwrap();
        let trace = if std::env::var_os("RATCHET_FRONTEND_TRACE_HELPERS").is_some() {
            let msg = format!("pure {wname}");
            quote!(eprintln!(#msg);)
        } else {
            quote!()
        };
        let body: syn::Block = match &f.sig.output {
            syn::ReturnType::Default => syn::parse_quote!({
                #trace
                #prelude_ts
                unsafe {
                    crate::#pure(#args_ts std::ptr::null_mut(), &crate::__CL_LAYOUTS as *const crate::Layouts);
                }
            }),
            syn::ReturnType::Type(_, ty) => {
                let canon_ty = parse_ty_str(&rust_type(&ret_ty, &model.structs))
                    .unwrap_or_else(|_| (**ty).clone());
                let conv_ret: proc_macro2::TokenStream =
                    conv_expr("__cl_ret", &ret_ty, false, model)
                        .parse()
                        .unwrap_or_else(|_| quote!(__cl_ret));
                syn::parse_quote!({
                    #trace
                    #prelude_ts
                    let mut out = std::mem::MaybeUninit::<#canon_ty>::uninit();
                    unsafe {
                        crate::#pure(#args_ts out.as_mut_ptr() as *mut u8, &crate::__CL_LAYOUTS as *const crate::Layouts);
                    }
                    let __cl_ret = unsafe { out.assume_init() };
                    #conv_ret
                })
            }
        };
        f.sig.constness = None;
        *f.block = body;
    }
}

fn build_module_item(path: &[String], model: &Model, index: &ModuleIndex) -> Result<syn::ItemMod, String> {
    let name = syn::Ident::new(path.last().map(|s| s.as_str()).unwrap_or("root"), proc_macro2::Span::call_site());
    let mut items: Vec<syn::Item> = Vec::new();
    if let Some(idxs) = index.items.get(path) {
        for &i in idxs {
            let mut it = model.module_items[i].1.clone();
            if model.lazy_bodies {
                model.fill_item_bodies(&mut it)?;
            }
            items.push(it);
        }
    }
    for c in index.children_of(path) {
        let mut cp = path.to_vec();
        cp.push(c.clone());
        items.push(syn::Item::Mod(build_module_item(&cp, model, index)?));
    }
    Ok(syn::ItemMod {
        attrs: Vec::new(),
        mod_token: syn::token::Mod::default(),
        vis: syn::parse_quote!(pub),
        unsafety: None,
        ident: name,
        content: Some((syn::token::Brace::default(), items)),
        semi: None,
    })
}

/// Split-crate stub rendering re-exports and references
/// model items across crate boundaries, so every
/// non-public visibility (`pub(super)`, `pub(crate)`,
/// private) widens to `pub` in the emitted stub: a
/// `pub(super)` payload type (Nova `ClearBankCheck`)
/// otherwise fails E0603/E0616 in the importing and
/// layout crates. The stub is generated code; widening
/// changes no layout or semantics.
fn widen_fields_vis(fields: &mut syn::Fields) {
    match fields {
        syn::Fields::Named(named) => {
            for f in &mut named.named {
                if !matches!(f.vis, syn::Visibility::Public(_)) {
                    f.vis = syn::parse_quote!(pub);
                }
            }
        }
        syn::Fields::Unnamed(unnamed) => {
            for f in &mut unnamed.unnamed {
                if !matches!(f.vis, syn::Visibility::Public(_)) {
                    f.vis = syn::parse_quote!(pub);
                }
            }
        }
        syn::Fields::Unit => {}
    }
}

fn widen_item_vis(item: &mut syn::Item) {
    match item {
        syn::Item::Fn(f) => {
            if !matches!(f.vis, syn::Visibility::Public(_)) {
                f.vis = syn::parse_quote!(pub);
            }
        }
        syn::Item::Struct(s) => {
            if !matches!(s.vis, syn::Visibility::Public(_)) {
                s.vis = syn::parse_quote!(pub);
            }
            widen_fields_vis(&mut s.fields);
        }
        syn::Item::Enum(e) => {
            if !matches!(e.vis, syn::Visibility::Public(_)) {
                e.vis = syn::parse_quote!(pub);
            }
            // Variant fields inherit the enum's visibility;
            // a qualifier there is E0449.
        }
        syn::Item::Const(c) => {
            if !matches!(c.vis, syn::Visibility::Public(_)) {
                c.vis = syn::parse_quote!(pub);
            }
        }
        syn::Item::Type(t) => {
            if !matches!(t.vis, syn::Visibility::Public(_)) {
                t.vis = syn::parse_quote!(pub);
            }
        }
        syn::Item::Trait(t) => {
            if !matches!(t.vis, syn::Visibility::Public(_)) {
                t.vis = syn::parse_quote!(pub);
            }
        }
        syn::Item::Use(u) => {
            // Child modules may re-import through a parent's
            // private `use` (`use super::BANK_BYTE_EMPTY`);
            // after the split that crosses crates.
            if !matches!(u.vis, syn::Visibility::Public(_)) {
                u.vis = syn::parse_quote!(pub);
            }
        }
        syn::Item::Impl(imp) => {
            if imp.trait_.is_none() {
                for ii in &mut imp.items {
                    if let syn::ImplItem::Fn(f) = ii {
                        if !matches!(f.vis, syn::Visibility::Public(_)) {
                            f.vis = syn::parse_quote!(pub);
                        }
                    }
                }
            }
        }
        syn::Item::Mod(m) => widen_module_vis(m),
        _ => {}
    }
}

fn widen_module_vis(m: &mut syn::ItemMod) {
    if !matches!(m.vis, syn::Visibility::Public(_)) {
        m.vis = syn::parse_quote!(pub);
    }
    if let Some((_, items)) = &mut m.content {
        for it in items.iter_mut() {
            widen_item_vis(it);
        }
    }
}

/// A module's own stub text (items + dispatch traits/impls),
/// without child modules. Cached per module; shared by the
/// monolithic and split-crate stub layouts.
fn module_own_text(
    model: &Model,
    path: &[String],
    cg: &codegen::CodegenOutput,
    cache_dir: &Path,
    dep: &DepHashes,
    index: &ModuleIndex,
    ec: &mut ExpandCache,
) -> Result<String, String> {
    let key = module_cache_key(model, index, path, dep.module_dep_hash(model, index, path, false), false);
    if let Some(cached) = read_module_cache(cache_dir, path, "", key) {
        return Ok(cached);
    }
    let mut own = String::new();
    let own_idxs: &[usize] = index.items.get(path).map(|v| v.as_slice()).unwrap_or(&[]);
    for &idx in own_idxs {
        let item = &model.module_items[idx].1;
        if path.is_empty() {
            if let syn::Item::Use(u) = item {
                let first = match &u.tree {
                    syn::UseTree::Path(p) => p.ident.to_string(),
                    _ => String::new(),
                };
                if first == "ratchet" {
                    continue;
                }
                if first == "crate" {
                    let mut leaves = Vec::new();
                    use_tree_leaves(&u.tree, &mut leaves);
                    let foreign: Vec<&String> = leaves
                        .iter()
                        .filter(|n| *n != "*" && !model_has_name(model, n))
                        .collect();
                    if !foreign.is_empty() {
                        // Single-file emit of a stdlib
                        // module: crate-root names not in
                        // the model are foreign components
                        // (e.g. BypassQueueCL); import
                        // them from ratchet_stdlib.
                        let names: Vec<&str> =
                            foreign.iter().map(|n| n.as_str()).collect();
                        own.push_str(&format!(
                            "use ratchet_stdlib::{{{}}};\n\n",
                            names.join(", ")
                        ));
                        continue;
                    }
                }
            }
        }
        let mut it = item.clone();
        if model.lazy_bodies {
            model.fill_item_bodies(&mut it)?;
        }
        let item_file = model
            .item_files
            .get(idx)
            .and_then(|&fi| model.source_files.get(fi as usize))
            .map(|(p, _)| p.clone())
            .unwrap_or_default();
        if path.is_empty() {
            emit_source_item(&it, model, &mut own, cg, index, ec, &item_file)?;
        } else {
            widen_item_vis(&mut it);
            emit_source_item(&it, model, &mut own, cg, index, ec, &item_file)?;
        }
    }
    let comps: &[String] = index
        .comps_by_module
        .get(path)
        .map(|v| v.as_slice())
        .unwrap_or(&[]);
    own.push_str(&dispatch_traits_source(model, comps)?);
    own.push_str(&dispatch_blanket_impls_source(model, comps, cg)?);
    write_module_cache(cache_dir, path, "", key, &own)?;
    Ok(own)
}

/// Expanded pure module text. `inner` returns just the
/// module contents (split layout nests it itself);
/// otherwise the whole `pub mod pure { ... }` item.
fn pure_module_text(
    model: &Model,
    path: &[String],
    cg: &codegen::CodegenOutput,
    cache_dir: &Path,
    dep: &DepHashes,
    index: &ModuleIndex,
    inner: bool,
    ec: &mut ExpandCache,
) -> Result<String, String> {
    let c = path.last().cloned().unwrap_or_default();
    let key = module_cache_key(model, index, path, dep.module_dep_hash(model, index, path, true), true);
    let suffix = if inner { ".pure.inner" } else { ".pure" };
    if let Some(cached) = read_module_cache(cache_dir, path, suffix, key) {
        return Ok(cached);
    }
    let m = build_module_item(path, model, index)?;
    let item_ts = m.to_token_stream();
    let expanded = ec.expand("pure", &TokenStream::new(), &item_ts, || {
        ratchet_derive::expand_pure(&m).map_err(|e| format!("expand_pure {c}: {e}"))
    })?;
    let mut em: syn::ItemMod = syn::parse2(tokens_of(&expanded)?)
        .map_err(|e| format!("parse expanded pure module {c}: {e}"))?;
    patch_pure_module(&mut em, path, model, cg);
    // Type definitions in pure modules are the same types
    // component state holds: canonical layout applies
    // (repr(C), ClOpt/ClRes/ClTuple fields), else descriptor
    // canonical sizes disagree with typed shim bytes.
    if let Some((_, items)) = &mut em.content {
        for it in items.iter_mut() {
            match it {
                syn::Item::Struct(st) => {
                    set_repr_c(&mut st.attrs);
                    rewrite_canon_fields(&mut st.fields);
                    rewrite_canon_generics(&mut st.generics);
                }
                syn::Item::Enum(e) => {
                    set_repr_c(&mut e.attrs);
                    for v in &mut e.variants {
                        rewrite_canon_fields(&mut v.fields);
                    }
                    rewrite_canon_generics(&mut e.generics);
                }
                syn::Item::Const(c) => {
                    rewrite_canon_type(&mut c.ty);
                    rewrite_canon_expr(&mut c.expr);
                }
                syn::Item::Type(t) => {
                    rewrite_canon_type(&mut t.ty);
                    rewrite_canon_generics(&mut t.generics);
                }
                syn::Item::Impl(imp) if imp.trait_.is_some() => {
                    rewrite_canon_type(&mut imp.self_ty);
                    rewrite_canon_generics(&mut imp.generics);
                    for ii in &mut imp.items {
                        match ii {
                            syn::ImplItem::Fn(f) => {
                                rewrite_canon_sig(&mut f.sig);
                                rewrite_canon_body_sig(
                                    &mut f.block,
                                    Some(&f.sig.clone()),
                                    Some(model),
                                );
                            }
                            syn::ImplItem::Const(c) => {
                                rewrite_canon_type(&mut c.ty);
                                rewrite_canon_expr(&mut c.expr);
                            }
                            syn::ImplItem::Type(t) => {
                                rewrite_canon_type(&mut t.ty)
                            }
                            _ => {}
                        }
                    }
                }
                syn::Item::Impl(imp) => {
                    for ii in &mut imp.items {
                        if let syn::ImplItem::Fn(f) = ii {
                            if sig_mentions_model(&f.sig, model) {
                                rewrite_canon_body_sig(
                                    &mut f.block,
                                    Some(&f.sig.clone()),
                                    Some(model),
                                );
                            }
                        }
                    }
                }
                syn::Item::Mod(m) => {
                    // Nested inline module: canonicalize one
                    // level of type definitions.
                    if let Some((_, inner)) = &mut m.content {
                        for it in inner.iter_mut() {
                            match it {
                                syn::Item::Struct(st) => {
                                    set_repr_c(&mut st.attrs);
                                    rewrite_canon_fields(&mut st.fields);
                                    rewrite_canon_generics(&mut st.generics);
                                }
                                syn::Item::Enum(e) => {
                                    set_repr_c(&mut e.attrs);
                                    for v in &mut e.variants {
                                        rewrite_canon_fields(&mut v.fields);
                                    }
                                    rewrite_canon_generics(&mut e.generics);
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    widen_module_vis(&mut em);
    let mut text = if inner {
        let mut t = String::new();
        if let Some((_, items)) = &em.content {
            for it in items {
                push_tokens(&mut t, &it.to_token_stream());
                t.push_str("\n\n");
            }
        }
        t
    } else {
        let mut t = em.to_token_stream().to_string();
        t.push_str("\n\n");
        t
    };
    text.push('\n');
    write_module_cache(cache_dir, path, suffix, key, &text)?;
    Ok(text)
}

fn emit_module_tree(
    model: &Model,
    path: &[String],
    out: &mut String,
    cg: &codegen::CodegenOutput,
    cache_dir: &Path,
    dep: &DepHashes,
    index: &ModuleIndex,
    ec: &mut ExpandCache,
) -> Result<(), String> {
    let children: Vec<String> = index.children_of(path).to_vec();
    let own = module_own_text(model, path, cg, cache_dir, dep, index, ec)?;
    out.push_str(&own);
    for c in children {
        let mut cp = path.to_vec();
        cp.push(c.clone());
        if model.pure_paths.contains(&cp) {
            let text = pure_module_text(
                model, &cp, cg, cache_dir, dep, index, false, ec,
            )?;
            out.push_str(&text);
        } else {
            out.push_str(&format!("pub mod {c} {{\n"));
            emit_module_tree(model, &cp, out, cg, cache_dir, dep, index, ec)?;
            out.push_str("}\n\n");
        }
    }
    Ok(())
}

pub fn emit_stub(
    model: &Model,
    layouts: &LayoutPlan,
    cg: &codegen::CodegenOutput,
    cache_dir: &Path,
) -> Result<String, String> {
    // Canonical typed layout in the stub (batch 4c).
    ratchet_derive::set_canonical_layout(true);
    let mut out = String::with_capacity(
        (model.module_items.len() * 4096).clamp(1 << 16, 32 << 20),
    );
    out.push_str("#![allow(unexpected_cfgs, non_snake_case, non_camel_case_types, dead_code, unused_imports, unused_variables, unused_mut, unused_parens, unused_braces, unreachable_code, unreachable_patterns, redundant_semicolons, non_upper_case_globals, clippy::all)]\n\n");
    let has_plain_methods = model
        .plain_methods
        .keys()
        .any(|(c, _)| !model.components.contains_key(c));
    if has_plain_methods {
        out.push_str("extern crate ratchet_abi;\n\n");
    }
    out.push_str("use ratchet::{bind, bind_latency, Bits, Caller, CompHandle, Const, LatencyCaller, Next, Pending, PendingBatch, Poison, Probe, ProbeState, ProbeVal, Sim, TraceValue, const_lit, ghost, probe, specialize};\n\n");
    out.push_str("extern \"C-unwind\" { fn __cl_fault_panic(code: i32) -> !; }\n\n");
    out.push_str("const fn __cl_align_up(n: usize, a: usize) -> usize {\n    if a <= 1 { n } else { (n + a - 1) & !(a - 1) }\n}\n");
    out.push_str("const fn __cl_max(a: usize, b: usize) -> usize {\n    if a > b { a } else { b }\n}\n\n");
    out.push_str(&layout_source(layouts));

    let timing = std::env::var_os("RATCHET_FRONTEND_TIMING").is_some();
    let t = Instant::now();
    let index = ModuleIndex::build(model);
    let dep = DepHashes::build(model, cg, &index);
    let mut ec = ExpandCache::load(cache_dir);
    emit_module_tree(model, &[], &mut out, cg, cache_dir, &dep, &index, &mut ec)?;
    if timing {
        eprintln!("timing stub module_tree: {:.3}s", t.elapsed().as_secs_f64());
    }
    let t = Instant::now();
    out.push_str(&dispatch_lookup_source(model, cg, None)?);
    out.push_str(&extern_decls_source(model));
    out.push_str(&plain_method_extern_decls_source(model, cg));
    out.push_str(&helper_extern_decls_source(cg));
    out.push_str(&wrappers_source(layouts, model, cg));
    out.push_str(&helper_wrappers_source(model, cg));
    out.push_str(&plain_method_wrappers_source(model, cg));
    out.push_str(&cl_new_wrappers_source(model, cg));
    out.push_str(&sim_facade_source(layouts, model, cg));
    out.push_str(&plain_call_shims_source(model, cg));
    out.push_str(&std_shims_source(layouts, model, cg));
    out.push_str(&format_shims_source(cg, model));
    out.push_str(&struct_binop_wrappers_source(model, cg));
    out.push_str(&fault_message_source(&cg.faults));
    if timing {
        eprintln!("timing stub wrappers: {:.3}s", t.elapsed().as_secs_f64());
        eprintln!("timing expand cache: {} hits, {} misses", ec.hits, ec.misses);
    }
    ec.save();
    ec.resident_stash();
    Ok(out)
}

fn plain_method_wrappers_source(model: &Model, cg: &CodegenOutput) -> String {
    let mut s = String::new();
    for ((cname, mname), m) in &model.plain_methods {
        let is_fallback = cg.fallback_plain_methods.contains(&format!("{cname}::{mname}"));
        if !is_fallback {
            continue;
        }
        let cty = if let Some(comp) = model.components.get(cname) {
            if comp.is_generic {
                continue;
            }
            comp.rust_path.clone()
        } else if let Some(sd) = model.structs.get(cname) {
            if sd.is_generic {
                continue;
            }
            sd.rust_path.clone()
        } else {
            continue;
        };
        let mut params = vec!["self_ptr: *mut u8".to_string()];
        let mut lets = Vec::new();
        let mut call_args = Vec::new();
        match m.self_kind {
            crate::model::SelfKind::Ref => {
                lets.push(format!("let s = unsafe {{ &*(self_ptr as *const {cty}) }};"));
                call_args.push("s".to_string());
            }
            crate::model::SelfKind::MutRef => {
                lets.push(format!("let s = unsafe {{ &mut *(self_ptr as *mut {cty}) }};"));
                call_args.push("s".to_string());
            }
            crate::model::SelfKind::Value => {
                lets.push(format!("let s = unsafe {{ std::ptr::read(self_ptr as *const {cty}) }};"));
                call_args.push("s".to_string());
            }
            crate::model::SelfKind::None => {}
        }
        for (i, (_, ty)) in m.args.iter().enumerate() {
            match ty {
                // Frontend callers pass arg_ptr: a pointer to
                // the reference value itself (thin slot or
                // fat (ptr, len) slot), matching the
                // frontend-compiled callee ABI. Read the
                // reference; do not treat arg as the pointee.
                Ty::Ref(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    lets.push(format!("let a{i} = unsafe {{ *(arg{i} as *const &{rt}) }};"));
                }
                Ty::RefMut(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *mut u8"));
                    lets.push(format!("let a{i} = unsafe {{ *(arg{i} as *mut &mut {rt}) }};"));
                }
                _ => {
                    let rt = rust_type(ty, &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    lets.push(format!("let a{i} = unsafe {{ std::ptr::read(arg{i} as *const {rt}) }};"));
                }
            }
            // Canonical compiled bytes -> std typed sig.
            call_args.push(shim_call_arg(i, ty, model, &mut lets));
        }
        let is_unit = matches!(m.ret, Ty::Unit);
        if !is_unit {
            params.push("out: *mut u8".to_string());
        }
        params.push("_desc: *const u8".to_string());
        let call = format!("{}::{}({})", expr_type_path(&cty), mname, call_args.join(", "));
        let body = if is_unit {
            format!("    {call};")
        } else {
            let rt = rust_type(&m.ret, &model.structs);
            let conv = conv_expr("r", &m.ret, true, model);
            format!("    let r = {call};\n    let r = {conv};\n    unsafe {{ std::ptr::write(out as *mut {rt}, r); }}")
        };
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn __cl_method_{cname}_{mname}({}) {{\n{}\n{}\n}}\n\n",
            params.join(", "),
            lets.join("\n    "),
            body
        ));
    }
    s
}

fn cl_new_wrappers_source(model: &Model, cg: &codegen::CodegenOutput) -> String {
    // Shim for derive-generated `cl_new(plain fields...) -> Self`:
    // frontend-compiled construct bodies call this; the classified
    // field defaults stay in the derive expansion.
    let mut s = String::new();
    for cname in &cg.cl_new_comps {
        // Batch 6: frontend-compiled cl_new needs no shim;
        // only honest fallbacks keep the stub definition.
        if cg.cl_new_compiled.contains(cname) {
            continue;
        }
        let Some(comp) = model.components.get(cname) else { continue };
        if comp.is_generic {
            continue;
        }
        let cty = comp.rust_path.clone();
        let plain: Vec<_> = comp
            .fields
            .iter()
            .filter(|f| f.class == crate::model::FieldClass::Plain)
            .collect();
        let mut params = Vec::new();
        let mut lets = Vec::new();
        let mut call_args = Vec::new();
        for (i, fd) in plain.iter().enumerate() {
            let rt = rust_type(&fd.ty, &model.structs);
            params.push(format!("arg{i}: *const u8"));
            lets.push(format!(
                "let a{i} = unsafe {{ std::ptr::read(arg{i} as *const {rt}) }};"
            ));
            call_args.push(format!("a{i}"));
        }
        params.insert(0, "out: *mut u8".to_string());
        params.push("_desc: *const u8".to_string());
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn __cl_cl_new_{cname}({}) -> i32 {{\n    {}\n    let r = {}::cl_new({});\n    unsafe {{ std::ptr::write(out as *mut {cty}, r); }}\n    0\n}}\n\n",
            params.join(", "),
            lets.join("\n    "),
            expr_type_path(&cty),
            call_args.join(", ")
        ));
    }
    s
}


fn plain_call_shims_source(model: &Model, cg: &codegen::CodegenOutput) -> String {
    // Exact-instantiation associated-function shims, e.g.
    // O3Core::<1, 32, 16, 16>::build. Body stays in rustc;
    // generic arguments were validated at the call site.
    let mut s = String::new();
    for (fname, shim) in &cg.plain_call_shims {
        // Batch 6: frontend-compiled plaincall bodies need
        // no shim; only honest fallbacks keep it.
        if cg.plaincall_compiled.contains(fname) {
            continue;
        }
        let mut params = vec!["self_ptr: *mut u8".to_string()];
        // A generic plain method with a receiver is called
        // on the self value at self_ptr; an associated
        // function ignores it. A generic-struct plaincall
        // receiver method (`Packer::<2>::put_step(p, ..)`)
        // likewise binds self at self_ptr, at the exact
        // instantiation recorded in the shim.
        let generic_pm = if shim.generic_method {
            model
                .plain_methods
                .get(&(shim.base.clone(), shim.method.clone()))
        } else {
            model
                .generic_plain_methods
                .get(&(shim.base.clone(), shim.method.clone()))
        };
        let self_kind = generic_pm.map(|pm| pm.self_kind);
        let mut lets: Vec<String> = Vec::new();
        let mut write_back = String::new();
        match self_kind {
            Some(SelfKind::Ref) | Some(SelfKind::MutRef) | Some(SelfKind::Value) => {
                let cty = if shim.generic_method {
                    if let Some(comp) = model.components.get(&shim.base) {
                        comp.rust_path.clone()
                    } else if let Some(sd) = model.structs.get(&shim.base) {
                        sd.rust_path.clone()
                    } else {
                        shim.base.clone()
                    }
                } else if let Some(sd) = model.structs.get(&shim.base) {
                    // Exact generic-struct instantiation:
                    // shim type/const args are the owner's, in
                    // declaration order.
                    let mut generic_strs: Vec<String> = Vec::new();
                    let mut ti = 0;
                    let mut ci = 0;
                    for param in &sd.generics.params {
                        match param {
                            syn::GenericParam::Type(_) => {
                                if let Some(t) = shim.type_args.get(ti) {
                                    generic_strs.push(rust_type(t, &model.structs));
                                }
                                ti += 1;
                            }
                            syn::GenericParam::Const(cp) => {
                                if let Some(v) = shim.const_args.get(ci) {
                                    let is_bool = matches!(
                                        &cp.ty,
                                        syn::Type::Path(tp) if tp.path.is_ident("bool")
                                    );
                                    generic_strs.push(if is_bool {
                                        if *v != 0 {
                                            "true".to_string()
                                        } else {
                                            "false".to_string()
                                        }
                                    } else {
                                        v.to_string()
                                    });
                                }
                                ci += 1;
                            }
                            _ => {}
                        }
                    }
                    if generic_strs.is_empty() {
                        sd.rust_path.clone()
                    } else {
                        format!("{}<{}>", sd.rust_path, generic_strs.join(", "))
                    }
                } else {
                    shim.base.clone()
                };
                match self_kind {
                    Some(SelfKind::Ref) => lets.push(format!(
                        "let s = unsafe {{ &*(self_ptr as *const {cty}) }};"
                    )),
                    Some(SelfKind::MutRef) => lets.push(format!(
                        "let s = unsafe {{ &mut *(self_ptr as *mut {cty}) }};"
                    )),
                    _ => {
                        lets.push(format!(
                            "let mut s = unsafe {{ std::ptr::read(self_ptr as *const {cty}) }};"
                        ));
                        if shim.generic_method {
                            write_back = format!(
                                "    unsafe {{ std::ptr::write(self_ptr as *mut {cty}, s); }}\n"
                            );
                        }
                    }
                }
            }
            _ => lets.push("let _ = self_ptr;".to_string()),
        }
        let mut call_args = Vec::new();
        for (i, ty) in shim.args.iter().enumerate() {
            match ty {
                Ty::Ref(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                        lets.push(format!("let a{i} = unsafe {{ &*(arg{i} as *const &{rt}) }};"));
                    } else {
                        // Thin ref: arg_ptr convention (pointer
                        // to pointer), matching the compiled body.
                        lets.push(format!("let a{i} = unsafe {{ &**(arg{i} as *const *const {rt}) }};"));
                    }
                }
                Ty::RefMut(inner) => {
                    let rt = rust_type(inner.as_ref(), &model.structs);
                    params.push(format!("arg{i}: *mut u8"));
                    if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                        lets.push(format!("let a{i} = unsafe {{ &mut *(arg{i} as *mut &mut {rt}) }};"));
                    } else {
                        lets.push(format!("let a{i} = unsafe {{ &mut **(arg{i} as *mut *mut {rt}) }};"));
                    }
                }
                _ => {
                    let rt = rust_type(ty, &model.structs);
                    params.push(format!("arg{i}: *const u8"));
                    lets.push(format!(
                        "let a{i} = unsafe {{ std::ptr::read(arg{i} as *const {rt}) }};"
                    ));
                }
            }
            call_args.push(shim_call_arg(i, ty, model, &mut lets));
        }
        let is_unit = matches!(shim.ret, Ty::Unit);
        if !is_unit {
            params.push("out: *mut u8".to_string());
        }
        params.push("_desc: *const u8".to_string());
        let call = match self_kind {
            Some(SelfKind::Ref) | Some(SelfKind::MutRef) | Some(SelfKind::Value) => {
                // s.method::<exact generic args>(args); the
                // generic arguments were validated at the
                // call site and are recorded in the shim.
                let mut generic_strs: Vec<String> = Vec::new();
                if let Some(pm) = generic_pm.filter(|_| shim.generic_method) {
                    let mut ti = 0;
                    let mut ci = 0;
                    for param in &pm.sig.generics.params {
                        match param {
                            syn::GenericParam::Type(_) => {
                                if let Some(t) = shim.type_args.get(ti) {
                                    generic_strs.push(rust_type(t, &model.structs));
                                }
                                ti += 1;
                            }
                            syn::GenericParam::Const(cp) => {
                                if let Some(v) = shim.const_args.get(ci) {
                                    let is_bool = matches!(
                                        &cp.ty,
                                        syn::Type::Path(tp) if tp.path.is_ident("bool")
                                    );
                                    generic_strs.push(if is_bool {
                                        if *v != 0 {
                                            "true".to_string()
                                        } else {
                                            "false".to_string()
                                        }
                                    } else {
                                        v.to_string()
                                    });
                                }
                                ci += 1;
                            }
                            _ => {}
                        }
                    }
                }
                if generic_strs.is_empty() {
                    format!("s.{}({})", shim.method, call_args.join(", "))
                } else {
                    format!(
                        "s.{}::<{}>({})",
                        shim.method,
                        generic_strs.join(", "),
                        call_args.join(", ")
                    )
                }
            }
            _ => format!("{}({})", shim.call_expr, call_args.join(", ")),
        };
        let body = if is_unit {
            format!("    {call};\n{write_back}")
        } else {
            let rt = rust_type(&shim.ret, &model.structs);
            let conv = conv_expr("r", &shim.ret, true, model);
            format!("    let r = {call};\n{write_back}    let r = {conv};\n    unsafe {{ std::ptr::write(out as *mut {rt}, r); }}")
        };
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn {fname}({}) -> i32 {{\n{}\n{}\n    0\n}}\n\n",
            params.join(", "),
            lets.join("\n    "),
            body
        ));
    }
    s
}

/// Concrete (monomorphized-type) build/cl_new wrappers,
/// generated into the defining module's split crate.
///
/// A generic `build`/`construct`/`cl_new` at one exact
/// instantiation is otherwise monomorphized in whichever
/// downstream crate first calls it: Nova's whole
/// `O3Core::build` cascade (35 components' construct/cl_new
/// plus subsystem builds and binds) landed in the single
/// wrap crate holding the plaincall shim (~36 s unit, the
/// clean-build tail). A non-generic wrapper in the defining
/// module crate forces that instantiation to be codegened
/// there; downstream generic call sites then reuse the
/// upstream symbol instead of re-instantiating (verified
/// against rustc: downstream reference becomes undefined
/// import, not a local copy). With wrappers at every level
/// (plaincall, subsystem build, construct, cl_new) the
/// cascade distributes across module crates and compiles
/// in parallel. Semantics are unchanged: the wrapper body
/// is exactly the generic call at the same instantiation,
/// and call sites are not rewritten.
///
/// Fallback: any wrapper whose signature types are not
/// fully concrete/known is skipped, leaving the current
/// downstream instantiation. `covered` names the extern
/// plaincall/cl_new shims whose instantiation is pinned
/// upstream, so wrap packing need not isolate them.
fn concrete_ty_ok(model: &Model, ty: &Ty) -> bool {
    match ty {
        Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Float(_) | Ty::Str | Ty::String => true,
        Ty::Struct(n) => model
            .structs
            .get(n)
            .map(|sd| sd.rust_path.starts_with("crate::") || sd.rust_path.starts_with("::"))
            .unwrap_or(false),
        Ty::StructInst(n, ts, cs) => {
            model.structs.contains_key(n)
                && ts.iter().all(|t| concrete_ty_ok(model, t))
                && cs.iter().all(|c| matches!(c, crate::types::ArrayLen::Const(_)))
        }
        Ty::Enum(n) => model.enums.contains_key(n),
        Ty::EnumInst(n, ts, _) => {
            model.enums.contains_key(n) && ts.iter().all(|t| concrete_ty_ok(model, t))
        }
        Ty::CompHandle(n) => {
            model.structs.contains_key(n) || model.components.contains_key(n)
        }
        Ty::Opaque(n) => {
            // Only names the header imports from ratchet
            // (qualified in qualify_concrete_types) or
            // already-qualified paths are safe inside a
            // module node, whose own imports are unknown.
            matches!(
                n.trim(),
                "Sim" | "CompHandle" | "Caller" | "LatencyCaller" | "Pending"
                    | "PendingBatch" | "Bits" | "Next" | "Poison" | "Probe"
                    | "ProbeState" | "ProbeVal"
            ) || n.trim_start().starts_with("::")
        }
        Ty::Array(e, l) | Ty::PendingBatch(e, l) => {
            concrete_ty_ok(model, e) && matches!(l, crate::types::ArrayLen::Const(_))
        }
        Ty::Bits(l) => matches!(l, crate::types::ArrayLen::Const(_)),
        Ty::Slice(e)
        | Ty::Vec(e)
        | Ty::Option(e)
        | Ty::Pending(e)
        | Ty::Next(e)
        | Ty::Poison(e)
        | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
        | Ty::Box(e)
        | Ty::VecDeque(e)
        | Ty::Ref(e)
        | Ty::RefMut(e) => concrete_ty_ok(model, e),
        Ty::Tuple(es) => es.iter().all(|t| concrete_ty_ok(model, t)),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) | Ty::HashMap(a, r) | Ty::Result(a, r) => {
            concrete_ty_ok(model, a) && concrete_ty_ok(model, r)
        }
        Ty::Param(_) | Ty::Unknown => false,
    }
}

/// Qualify bare ratchet type names in a generated type
/// string: module nodes do not necessarily import them
/// (the header `use ratchet::{...}` is crate-root only).
fn qualify_concrete_types(s: &str) -> String {
    const NAMES: &[&str] = &[
        "Sim",
        "CompHandle",
        "PendingBatch",
        "Pending",
        "LatencyCaller",
        "Caller",
        "Bits",
        "Next",
        "Poison",
        "ProbeState",
        "ProbeVal",
        "Probe",
    ];
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        let mut matched = false;
        if b[i].is_ascii_alphabetic() || b[i] == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let word = &s[start..i];
            let prev_ok = start == 0
                || !(b[start - 1].is_ascii_alphanumeric()
                    || b[start - 1] == b'_'
                    || b[start - 1] == b':');
            if prev_ok && NAMES.contains(&word) {
                out.push_str("::ratchet::");
            }
            out.push_str(word);
            matched = true;
        }
        if !matched {
            // Push one full char (type strings are ASCII in
            // practice, but stay UTF-8 safe).
            let ch_len = s[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
            out.push_str(&s[i..i + ch_len]);
            i += ch_len;
        }
    }
    out
}

fn concrete_wrapper_fn(
    model: &Model,
    name: &str,
    args: &[Ty],
    ret: &Ty,
    call_expr: &str,
) -> Option<String> {
    if args.iter().any(|t| ty_has_param(t) || !concrete_ty_ok(model, t))
        || ty_has_param(ret)
        || !concrete_ty_ok(model, ret)
    {
        return None;
    }
    let params: Vec<String> = args
        .iter()
        .enumerate()
        .map(|(i, t)| {
            format!(
                "a{i}: {}",
                qualify_concrete_types(&rust_type(t, &model.structs))
            )
        })
        .collect();
    let arg_names: Vec<String> = (0..args.len()).map(|i| format!("a{i}")).collect();
    let call = format!("{call_expr}({})", arg_names.join(", "));
    if matches!(ret, Ty::Unit) {
        Some(format!(
            "#[doc(hidden)]\n#[inline(never)]\npub fn {name}({}) {{\n    {call};\n}}\n\n",
            params.join(", ")
        ))
    } else {
        Some(format!(
            "#[doc(hidden)]\n#[inline(never)]\npub fn {name}({}) -> {} {{\n    {call}\n}}\n\n",
            params.join(", "),
            qualify_concrete_types(&rust_type(ret, &model.structs))
        ))
    }
}

fn module_of_rust_path(rust_path: &str) -> Option<Vec<String>> {
    let rest = rust_path.strip_prefix("crate::")?;
    let rest = rest.split('<').next()?;
    let mut segs: Vec<String> = rest.split("::").map(|s| s.to_string()).collect();
    if segs.len() < 2 {
        return Some(Vec::new());
    }
    segs.pop();
    Some(segs)
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

/// Substitute type/const params in a plain-method
/// signature, including variants `model::subst_ty`
/// leaves untouched (CompHandle names, enum/box/map
/// payloads). Unsubstituted params remain and the
/// caller's concrete check rejects the wrapper.
fn subst_concrete_ty(
    ty: &Ty,
    type_map: &FastMap<String, Ty>,
    const_map: &FastMap<String, i128>,
) -> Ty {
    let base = crate::model::subst_ty(ty, type_map, const_map);
    match &base {
        Ty::EnumInst(n, ts, cs) => Ty::EnumInst(
            n.clone(),
            ts.iter()
                .map(|t| subst_concrete_ty(t, type_map, const_map))
                .collect(),
            cs.clone(),
        ),
        Ty::Box(e) => Ty::Box(Box::new(subst_concrete_ty(e, type_map, const_map))),
        Ty::VecDeque(e) => {
            Ty::VecDeque(Box::new(subst_concrete_ty(e, type_map, const_map)))
        }
        Ty::HashMap(k, v) => Ty::HashMap(
            Box::new(subst_concrete_ty(k, type_map, const_map)),
            Box::new(subst_concrete_ty(v, type_map, const_map)),
        ),
        Ty::Result(o, e) => Ty::Result(
            Box::new(subst_concrete_ty(o, type_map, const_map)),
            Box::new(subst_concrete_ty(e, type_map, const_map)),
        ),
        _ => base,
    }
}

fn concrete_wrappers(
    model: &Model,
    cg: &codegen::CodegenOutput,
) -> (FastMap<Vec<String>, String>, FastSet<String>) {
    let mut by_module: FastMap<Vec<String>, String> = FastMap::default();
    let mut covered: FastSet<String> = FastSet::default();
    if std::env::var_os("RATCHET_FRONTEND_NO_CONCRETE_WRAPPERS").is_some() {
        return (by_module, covered);
    }
    let mut seen: FastSet<String> = FastSet::default();
    let mut add = |by_module: &mut FastMap<Vec<String>, String>,
                   module: Vec<String>,
                   name: String,
                   text: String| {
        if seen.insert(name) {
            by_module.entry(module).or_default().push_str(&text);
        }
    };
    // cl_new at each collected component instantiation.
    for cname in &cg.cl_new_comps {
        let Some(comp) = model.components.get(cname) else { continue };
        if comp.is_generic {
            continue;
        }
        let args: Vec<Ty> = comp
            .fields
            .iter()
            .filter(|f| f.class == crate::model::FieldClass::Plain)
            .map(|f| f.ty.clone())
            .collect();
        // Ret type is the component itself; rust_type of
        // the mangled struct name may not resolve, so pass
        // the component rust_path through a Struct ty only
        // when it does, else build the fn text manually.
        let name = format!("__cl_concrete_{}_cl_new", sanitize_ident(cname));
        let call = format!("{}::cl_new", expr_type_path(&comp.rust_path));
        let text = if model.structs.contains_key(cname) {
            concrete_wrapper_fn(model, &name, &args, &Ty::Struct(cname.clone()), &call)
        } else if args
            .iter()
            .all(|t| !ty_has_param(t) && concrete_ty_ok(model, t))
        {
            let params: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    format!(
                        "a{i}: {}",
                        qualify_concrete_types(&rust_type(t, &model.structs))
                    )
                })
                .collect();
            let arg_names: Vec<String> =
                (0..args.len()).map(|i| format!("a{i}")).collect();
            Some(format!(
                "#[doc(hidden)]\n#[inline(never)]\npub fn {name}({}) -> {} {{\n    {call}({})\n}}\n\n",
                params.join(", "),
                qualify_concrete_types(&comp.rust_path),
                arg_names.join(", ")
            ))
        } else {
            None
        };
        if let Some(text) = text {
            covered.insert(format!("__cl_cl_new_{cname}"));
            add(&mut by_module, comp.module_path.clone(), name, text);
        }
    }
    // Plaincall shims (exact-instantiation associated fns
    // whose body stays in rustc, e.g. O3Core::build).
    // Generic-method instances are skipped: their call
    // expression carries the method turbofish (and possibly
    // a self receiver), which the concrete-wrapper form
    // does not express.
    for (fname, shim) in &cg.plain_call_shims {
        if shim.generic_method {
            continue;
        }
        // Seeded TB entry methods with a self receiver
        // (O3CoreBareMetalTb::commit_pc(&self), ...) have
        // no associated-fn call form; the concrete
        // wrapper would omit the receiver (E0061). Their
        // compiled plaincall objects serve NO_STUB/wasm;
        // the stub typed method serves rustc.
        let self_kind = model
            .generic_plain_methods
            .get(&(shim.base.clone(), shim.method.clone()))
            .or_else(|| {
                model
                    .plain_methods
                    .get(&(shim.base.clone(), shim.method.clone()))
            })
            .map(|pm| pm.self_kind);
        if matches!(
            self_kind,
            Some(SelfKind::Ref | SelfKind::MutRef | SelfKind::Value)
        ) {
            continue;
        }
        let Some(rest) = shim.call_expr.strip_prefix("crate::") else {
            continue;
        };
        // Module = path before the type segment: before
        // `::<args>::method`, or before `::Type::method`.
        let module = if let Some(pos) = rest.find("::<") {
            let mut segs: Vec<String> =
                rest[..pos].split("::").map(|s| s.to_string()).collect();
            segs.pop();
            segs
        } else {
            let mut segs: Vec<String> =
                rest.split("::").map(|s| s.to_string()).collect();
            if segs.len() < 2 {
                continue;
            }
            segs.pop();
            segs.pop();
            segs
        };
        let name = format!(
            "__cl_concrete_{}",
            sanitize_ident(fname.trim_start_matches("__cl_"))
        );
        if let Some(text) =
            concrete_wrapper_fn(model, &name, &shim.args, &shim.ret, &shim.call_expr)
        {
            covered.insert(fname.clone());
            add(&mut by_module, module, name, text);
        }
    }
    // build/construct/construct_default plain methods on
    // non-generic types and specialized components.
    const BUILD_METHODS: &[&str] = &["build", "construct", "construct_default"];
    for ((cname, mname), pm) in &model.plain_methods {
        if !BUILD_METHODS.contains(&mname.as_str())
            || !matches!(pm.self_kind, SelfKind::None)
            || !pm.sig.generics.params.is_empty()
            || pm.sig.asyncness.is_some()
            || pm.sig.unsafety.is_some()
        {
            continue;
        }
        let (module, rust_path) = if let Some(comp) = model.components.get(cname) {
            if comp.is_generic {
                continue;
            }
            (comp.module_path.clone(), comp.rust_path.clone())
        } else if let Some(sd) = model.structs.get(cname) {
            if sd.is_generic {
                continue;
            }
            let Some(module) = module_of_rust_path(&sd.rust_path) else {
                continue;
            };
            (module, sd.rust_path.clone())
        } else {
            continue;
        };
        let args: Vec<Ty> = pm.args.iter().map(|(_, t)| t.clone()).collect();
        let call = format!("{}::{mname}", expr_type_path(&rust_path));
        let name = format!(
            "__cl_concrete_{}_{mname}",
            sanitize_ident(cname)
        );
        if let Some(text) = concrete_wrapper_fn(model, &name, &args, &pm.ret, &call) {
            add(&mut by_module, module, name, text);
        }
    }
    // build/construct/construct_default on generic struct
    // instantiations (subsystem composites: FrontendV2,
    // O3Control, IEW, LsqV2Core, ...).
    for si in &model.struct_instantiations {
        let Some(sd) = model.structs.get(&si.base) else { continue };
        if !sd.is_generic {
            continue;
        }
        let Some(module) = module_of_rust_path(&sd.rust_path) else {
            continue;
        };
        // Generic argument strings in declaration order.
        let mut generic_strs: Vec<String> = Vec::new();
        let mut ti = 0usize;
        let mut ci = 0usize;
        let mut ok = true;
        for param in &sd.generics.params {
            match param {
                syn::GenericParam::Type(_) => {
                    let Some(t) = si.type_args.get(ti) else {
                        ok = false;
                        break;
                    };
                    if ty_has_param(t) || !concrete_ty_ok(model, t) {
                        ok = false;
                        break;
                    }
                    generic_strs.push(qualify_concrete_types(&rust_type(t, &model.structs)));
                    ti += 1;
                }
                syn::GenericParam::Const(cp) => {
                    let Some(v) = si.const_args.get(ci) else {
                        ok = false;
                        break;
                    };
                    let is_bool = matches!(&cp.ty, syn::Type::Path(tp) if tp.path.is_ident("bool"));
                    generic_strs.push(if is_bool {
                        if *v != 0 { "true".to_string() } else { "false".to_string() }
                    } else {
                        v.to_string()
                    });
                    ci += 1;
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok || ti != si.type_args.len() || ci != si.const_args.len() {
            continue;
        }
        let type_map: FastMap<String, Ty> = sd
            .type_params
            .iter()
            .cloned()
            .zip(si.type_args.iter().cloned())
            .collect();
        let const_map: FastMap<String, i128> = sd
            .const_params
            .iter()
            .cloned()
            .zip(si.const_args.iter().copied())
            .collect();
        for mname in BUILD_METHODS {
            let Some(pm) = model
                .generic_plain_methods
                .get(&(si.base.clone(), mname.to_string()))
            else {
                continue;
            };
            if !matches!(pm.self_kind, SelfKind::None)
                || !pm.sig.generics.params.is_empty()
                || pm.sig.asyncness.is_some()
                || pm.sig.unsafety.is_some()
            {
                continue;
            }
            let subst = |ty: &Ty| -> Ty {
                let t = subst_concrete_ty(ty, &type_map, &const_map);
                let t = match &t {
                    Ty::Struct(n) if n == &si.base || n == "Self" => {
                        Ty::Struct(si.mangled.clone())
                    }
                    other => other.clone(),
                };
                crate::model::rewrite_ty_struct_insts(&t, &model.structs)
            };
            let args: Vec<Ty> = pm.args.iter().map(|(_, t)| subst(t)).collect();
            let ret = subst(&pm.ret);
            let call = if generic_strs.is_empty() {
                format!("{}::{mname}", sd.rust_path)
            } else {
                format!("{}::<{}>::{mname}", sd.rust_path, generic_strs.join(", "))
            };
            let name = format!(
                "__cl_concrete_{}_{mname}",
                sanitize_ident(&si.mangled)
            );
            if let Some(text) = concrete_wrapper_fn(model, &name, &args, &ret, &call) {
                add(&mut by_module, module.clone(), name, text);
            }
        }
    }
    // Callee ref/bind and Sim::add_named instantiations:
    // the other half of a build body. `bind(...)` and
    // `Type::action_ref()` / `sim.add_named(...)` are
    // generic over the component/req/resp types, so a
    // subsystem build monomorphizes ~150 of them in its
    // own crate (Nova LSQ subsystem build: parent crate
    // 6 s -> 27 s once the build itself moved there).
    // Concrete wrappers in the component's module crate
    // pin each instantiation there; build bodies reuse
    // the upstream symbols. Same fallback discipline:
    // unknown/non-concrete req/resp types are skipped.
    fn ty_contains_ref(ty: &Ty) -> bool {
        match ty {
            Ty::Ref(_) | Ty::RefMut(_) | Ty::Slice(_) | Ty::Str => true,
            Ty::Array(e, _)
            | Ty::Vec(e)
            | Ty::Option(e)
            | Ty::Pending(e)
            | Ty::Next(e)
            | Ty::Poison(e)
            | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
            | Ty::Box(e)
            | Ty::VecDeque(e)
            | Ty::PendingBatch(e, _) => ty_contains_ref(e),
            Ty::Tuple(es) => es.iter().any(ty_contains_ref),
            Ty::Caller(a, r)
            | Ty::LatencyCaller(a, r)
            | Ty::HashMap(a, r)
            | Ty::Result(a, r) => ty_contains_ref(a) || ty_contains_ref(r),
            Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts, _) => {
                ts.iter().any(ty_contains_ref)
            }
            _ => false,
        }
    }
    // Family callee actions (`#[callee(family)]`, ref fn
    // takes an index) by (base component, action), from
    // the cl_impl items' attributes.
    let mut family_actions: FastSet<(String, String)> = FastSet::default();
    for imp in &model.cl_impls {
        let syn::Type::Path(tp) = &*imp.self_ty else { continue };
        let Some(seg) = tp.path.segments.last() else { continue };
        let base = seg.ident.to_string();
        for item in &imp.items {
            let syn::ImplItem::Fn(f) = item else { continue };
            let is_family = f.attrs.iter().any(|a| {
                a.path()
                    .segments
                    .last()
                    .map(|s| s.ident == "callee")
                    .unwrap_or(false)
                    && attr_tokens(a)
                        .to_string()
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .any(|tok| tok == "family")
            });
            if is_family {
                family_actions.insert((base.clone(), f.sig.ident.to_string()));
            }
        }
    }
    let base_of_mangled: FastMap<String, String> = model
        .instantiations
        .iter()
        .map(|i| (i.mangled.clone(), i.comp_name.clone()))
        .collect();
    for (cname, comp) in &model.components {
        if comp.is_generic || !comp.rust_path.starts_with("crate::") {
            continue;
        }
        let base = base_of_mangled
            .get(cname)
            .cloned()
            .unwrap_or_else(|| cname.clone());
        let comp_ty = qualify_concrete_types(&comp.rust_path);
        let comp_expr = expr_type_path(&comp.rust_path);
        // add_named::<Comp>
        {
            let name = format!("__cl_concrete_{}_add_named", sanitize_ident(cname));
            let text = format!(
                "#[doc(hidden)]\n#[inline(never)]\npub fn {name}(sim: &mut ::ratchet::Sim, name: &str, comp: {comp_ty}) -> ::ratchet::CompHandle<{comp_ty}> {{\n    sim.add_named(name, comp)\n}}\n\n"
            );
            add(&mut by_module, comp.module_path.clone(), name, text);
        }
        for action in &comp.actions {
            if !matches!(action.kind, ActionKind::Callee)
                || !action.sig.generics.params.is_empty()
            {
                continue;
            }
            let family = family_actions.contains(&(base.clone(), action.name.clone()));
            let call_args: &[(String, Ty)] = if family {
                if action.args.is_empty() {
                    continue;
                }
                &action.args[1..]
            } else {
                &action.args[..]
            };
            let req = match call_args.len() {
                0 => Ty::Unit,
                1 => call_args[0].1.clone(),
                _ => Ty::Tuple(call_args.iter().map(|(_, t)| t.clone()).collect()),
            };
            let ret = action.ret.clone();
            if ty_has_param(&req)
                || ty_has_param(&ret)
                || !concrete_ty_ok(model, &req)
                || !concrete_ty_ok(model, &ret)
                || ty_contains_ref(&req)
                || ty_contains_ref(&ret)
            {
                continue;
            }
            let req_s = qualify_concrete_types(&rust_type(&req, &model.structs));
            let ret_s = qualify_concrete_types(&rust_type(&ret, &model.structs));
            let ref_name = format!(
                "__cl_concrete_{}_{}_ref",
                sanitize_ident(cname),
                sanitize_ident(&action.name)
            );
            let (idx_param, idx_arg) = if family {
                ("idx: usize", "idx")
            } else {
                ("", "")
            };
            let text = format!(
                "#[doc(hidden)]\n#[inline(never)]\npub fn {ref_name}({idx_param}) -> ::ratchet::MethodRef<{comp_ty}, {req_s}, {ret_s}> {{\n    {comp_expr}::{}_ref({idx_arg})\n}}\n\n",
                action.name
            );
            add(&mut by_module, comp.module_path.clone(), ref_name, text);
            let bind_name = format!(
                "__cl_concrete_{}_{}_bind",
                sanitize_ident(cname),
                sanitize_ident(&action.name)
            );
            let text = format!(
                "#[doc(hidden)]\n#[inline(never)]\npub fn {bind_name}(caller: &mut ::ratchet::Caller<{req_s}, {ret_s}>, comp: &::ratchet::CompHandle<{comp_ty}>, m: ::ratchet::MethodRef<{comp_ty}, {req_s}, {ret_s}>) {{\n    ::ratchet::bind(caller, comp, m);\n}}\n\n"
            );
            add(&mut by_module, comp.module_path.clone(), bind_name, text);
        }
    }
    (by_module, covered)
}

/// Encoded summary refs for a registration descriptor
/// (batch 9c): `kind:field[@elem]` slot refs,
/// `kind:name` string refs, `helper_call:field[@elem]:path`,
/// `batch_check:field[@elem]:initial:segment_max`,
/// `call:field[@elem]:Form`. Ghost updates are omitted
/// (no typed-summary counterpart).
fn summary_refs_vec(sm: &ratchet_derive::DerivedSummary) -> Vec<String> {
    fn elem(e: &ratchet_derive::SummaryElem) -> String {
        match e {
            ratchet_derive::SummaryElem::Whole => String::new(),
            ratchet_derive::SummaryElem::Index(i) => format!("@{i}"),
            ratchet_derive::SummaryElem::Family => "@family".to_string(),
        }
    }
    let mut refs: Vec<String> = Vec::new();
    for (kind, v) in [
        ("valid_tests", &sm.valid_tests),
        ("peeks", &sm.peeks),
        ("consumed_tests", &sm.consumed_tests),
        ("control_tests", &sm.control_tests),
        ("batch_pushes", &sm.batch_pushes),
        ("set_writes", &sm.set_writes),
        ("consume_writes", &sm.consume_writes),
        ("payload_writes", &sm.payload_writes),
        ("takes", &sm.takes),
        ("gets", &sm.gets),
        ("consume_before_set", &sm.consume_before_set),
        ("helper_mut_fields", &sm.helper_mut_fields),
        ("helper_writes", &sm.helper_writes),
    ] {
        for r in v {
            refs.push(format!("{kind}:{}{}", r.field, elem(&r.elem)));
        }
    }
    for (kind, v) in [
        ("field_reads", &sm.field_reads),
        ("const_reads", &sm.const_reads),
        ("field_writes", &sm.field_writes),
        ("helper_mut", &sm.helper_mut),
        ("helper_ref", &sm.helper_ref),
    ] {
        for f in v {
            refs.push(format!("{kind}:{f}"));
        }
    }
    for h in &sm.helper_calls {
        refs.push(format!(
            "helper_call:{}{}:{}",
            h.field,
            elem(&h.elem),
            h.descriptor
        ));
    }
    for b in &sm.batch_checks {
        refs.push(format!(
            "batch_check:{}{}:{}:{}",
            b.field,
            elem(&b.elem),
            b.initial,
            b.segment_max
        ));
    }
    for c in &sm.calls {
        refs.push(format!("call:{}{}:{}", c.caller_field, elem(&c.elem), c.form));
    }
    refs
}

fn summary_refs_source(sm: &ratchet_derive::DerivedSummary) -> String {
    let items: Vec<String> =
        summary_refs_vec(sm).iter().map(|r| format!("{r:?}")).collect();
    format!("&[{}]", items.join(", "))
}

/// Display form of a model source path for KDB/sidecar
/// locations: relative to the crate root (nearest
/// ancestor of the root source file holding Cargo.toml),
/// matching rustc `file!()` form (`src/cl/fetch.rs`).
/// Falls back to the path as parsed.
pub fn display_source_path(model: &Model, path: &str) -> String {
    thread_local! {
        static PREFIX: std::cell::RefCell<Option<(String, String)>> =
            const { std::cell::RefCell::new(None) };
    }
    let root = model
        .source_files
        .first()
        .map(|(p, _)| p.clone())
        .unwrap_or_default();
    let prefix = PREFIX.with(|cell| {
        let mut cell = cell.borrow_mut();
        if let Some((r, p)) = &*cell {
            if *r == root {
                return p.clone();
            }
        }
        let mut prefix = String::new();
        let mut dir = std::path::Path::new(&root).parent();
        while let Some(d) = dir {
            if d.join("Cargo.toml").exists() {
                prefix = format!("{}/", d.display());
                break;
            }
            dir = d.parent();
        }
        *cell = Some((root.clone(), prefix.clone()));
        prefix
    });
    if !prefix.is_empty() {
        if let Some(rest) = path.strip_prefix(&prefix) {
            return rest.to_string();
        }
    }
    // No crate root found (single-file model outside a
    // crate): keep the `src/...` tail when present so
    // KDB source paths stay project-relative in form.
    if let Some(pos) = path.rfind("/src/") {
        return path[pos + 1..].to_string();
    }
    path.to_string()
}

fn loc_pair(model: &Model, loc: &Option<SrcLoc>) -> (String, u32) {
    match loc {
        Some(l) => (display_source_path(model, &l.file), l.line),
        None => (String::new(), 0),
    }
}

fn action_loc(a: &ActionDef) -> Option<SrcLoc> {
    match (&a.file, a.line) {
        (Some(f), line) if line > 0 => Some(SrcLoc {
            file: f.clone(),
            line: line as u32,
        }),
        _ => None,
    }
}

/// Argument definition sites aligned with `a.args`
/// (signature input idents in the action's file).
fn arg_locs(a: &ActionDef) -> Vec<Option<SrcLoc>> {
    let file = a.file.clone().unwrap_or_default();
    let mut out = Vec::new();
    for input in &a.sig.inputs {
        if let syn::FnArg::Typed(pt) = input {
            let loc = match &*pt.pat {
                syn::Pat::Ident(pi) => SrcLoc::at(&file, pi.ident.span()),
                _ => None,
            };
            out.push(loc);
        }
    }
    while out.len() < a.args.len() {
        out.push(None);
    }
    out
}

fn opt_str_source(v: &Option<String>) -> String {
    match v {
        Some(s) => format!("Some({s:?})"),
        None => "None".to_string(),
    }
}

/// Table-driven registration descriptor static for one
/// component (batch 9c), or None when registration
/// metadata is unavailable. The descriptor is stub
/// data for now (rustc-compiled statics); its shape is
/// the table frontend emission will produce, and
/// elaboration differentially checks it against the
/// typed registrar.
/// Descriptor summary refs with checked-helper calls
/// charged in (batch 10e), so raw registration can
/// decode them without helper resolution. Falls back
/// to uncharged refs when a helper cannot resolve
/// (raw registration then errors by name; dual
/// registration differential still passes).
fn charged_summary_refs(
    model: &Model,
    comp: &crate::model::ComponentDef,
    sm: &ratchet_derive::DerivedSummary,
) -> String {
    match crate::schedule::charged_summary(model, comp, sm) {
        Ok(charged) => summary_refs_source(&charged),
        Err(_) => summary_refs_source(sm),
    }
}

/// Charged summary refs as data (batch 12a): the same
/// encoding `charged_summary_refs` renders into the
/// stub descriptor, exported in the wasm sidecar so a
/// host driver elaborates from the identical tables.
fn charged_summary_refs_vec(
    model: &Model,
    comp: &crate::model::ComponentDef,
    sm: &ratchet_derive::DerivedSummary,
) -> Vec<String> {
    match crate::schedule::charged_summary(model, comp, sm) {
        Ok(charged) => summary_refs_vec(&charged),
        Err(_) => summary_refs_vec(sm),
    }
}

fn raw_desc_source(
    layouts: &LayoutPlan,
    model: &Model,
    cg: &codegen::CodegenOutput,
    comp: &crate::model::ComponentDef,
) -> Option<String> {
    let reg = comp.registration.as_ref()?;
    let canon = layouts.canonical.get(&format!("s_{}", comp.name));
    let offset_of = |name: &str| -> u64 {
        canon
            .and_then(|c| {
                c.field_offsets
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, o)| *o)
            })
            .unwrap_or(u64::MAX)
    };
    let mut s = String::new();
    // Extern declarations for trampoline/exec symbols
    // the descriptor points at.
    let mut externs: Vec<String> = Vec::new();
    for a in &comp.actions {
        let key = format!("{}::{}", comp.name, a.name);
        if cg.tramp_compiled.contains(&key) {
            externs.push(format!(
                "fn __cl_tramp_{}_{}(instance: u64, index: u64, args: u64, out: u64, desc: u64, entry: u64) -> i32;",
                comp.name, a.name
            ));
            externs.push(format!(
                "fn __cl_rdytramp_{}_{}(instance: u64, index: u64, desc: u64, entry: u64) -> i32;",
                comp.name, a.name
            ));
        }
        if cg.exec_compiled.contains(&key) {
            externs.push(format!(
                "fn __cl_exectramp_{}_{}(instance: u64, desc: u64) -> i32;",
                comp.name, a.name
            ));
        }
    }
    if cg.hook_compiled.contains(&comp.name) {
        for kind in ["reset", "auto_commit", "clear"] {
            externs.push(format!(
                "fn __cl_hooktramp_{}_{kind}(instance: u64, desc: u64) -> i32;",
                comp.name
            ));
        }
        for pr in &reg.probes {
            for kind in ["sample", "apply", "clear_force"] {
                if kind == "apply" && !pr.rw {
                    continue;
                }
                externs.push(format!(
                    "fn __cl_probetramp_{}_{}_{kind}(instance: u64, desc: u64) -> i32;",
                    comp.name, pr.name
                ));
            }
        }
        for a in &comp.actions {
            if a.kind == ActionKind::Latency {
                externs.push(format!(
                    "fn __cl_latencytramp_{}_{}_accept(instance: u64, index: u64, args: u64, out: u64, desc: u64, entry: u64) -> i32;",
                    comp.name, a.name
                ));
                externs.push(format!(
                    "fn __cl_latencytramp_{}_{}_rdy(instance: u64, index: u64, desc: u64, entry: u64) -> i32;",
                    comp.name, a.name
                ));
                for kind in ["advance", "clear"] {
                    externs.push(format!(
                        "fn __cl_latencytramp_{}_{}_{kind}(instance: u64, desc: u64) -> i32;",
                        comp.name, a.name
                    ));
                }
            }
        }
    }
    if !externs.is_empty() {
        s.push_str(&format!("extern \"C\" {{\n    {}\n}}\n", externs.join("\n    ")));
    }
    let fields: Vec<String> = comp
        .fields
        .iter()
        .map(|f| {
            let rf = reg.fields.iter().find(|x| x.name == f.name);
            let shape_len = match &f.ty {
                Ty::Array(_, n) => n.const_val().unwrap_or(0) as u64,
                Ty::Vec(_) => 0,
                _ => 1,
            };
            let size = layouts
                .canonical
                .get(&f.ty.key())
                .map(|c| c.size)
                .unwrap_or(0);
            let (loc_file, loc_line) = loc_pair(model, &f.loc);
            format!(
                "::ratchet::RawFieldDesc {{ name: {:?}, class: {:?}, vis: {}, shape: {:?}, shape_len: {}, offset: {}, size: {}, batch: {}, paired_state: {}, loc_file: {:?}, loc_line: {} }}",
                f.name,
                rf.map(|x| x.class.as_str()).unwrap_or("plain"),
                opt_str_source(&rf.and_then(|x| x.vis.clone())),
                rf.map(|x| x.shape.as_str()).unwrap_or("single"),
                shape_len,
                offset_of(&f.name),
                size,
                rf.map(|x| x.batch).unwrap_or(false),
                opt_str_source(&rf.and_then(|x| x.paired_state.clone())),
                loc_file,
                loc_line,
            )
        })
        .collect();
    let actions: Vec<String> = comp
        .actions
        .iter()
        .filter(|a| matches!(a.kind, ActionKind::Once | ActionKind::Commit))
        .map(|a| {
            let key = format!("{}::{}", comp.name, a.name);
            let exec = if cg.exec_compiled.contains(&key) {
                format!("Some(__cl_exectramp_{}_{})", comp.name, a.name)
            } else {
                "None".to_string()
            };
            let (loc_file, loc_line) = loc_pair(model, &action_loc(a));
            format!(
                "::ratchet::RawActionDesc {{ name: {:?}, kind: {:?}, exec: {}, summary: {}, loc_file: {:?}, loc_line: {} }}",
                a.name,
                if a.kind == ActionKind::Once { "once" } else { "commit" },
                exec,
                charged_summary_refs(model, comp, &a.summary),
                loc_file,
                loc_line,
            )
        })
        .collect();
    let methods: Vec<String> = comp
        .actions
        .iter()
        .filter(|a| matches!(a.kind, ActionKind::Callee | ActionKind::Latency))
        .map(|a| {
            let key = format!("{}::{}", comp.name, a.name);
            let (call, rdy) = if a.latency.is_some()
                && cg.hook_compiled.contains(&comp.name)
            {
                (
                    format!("Some(__cl_latencytramp_{}_{}_accept)", comp.name, a.name),
                    format!("Some(__cl_latencytramp_{}_{}_rdy)", comp.name, a.name),
                )
            } else if cg.tramp_compiled.contains(&key) {
                (
                    format!("Some(__cl_tramp_{}_{})", comp.name, a.name),
                    format!("Some(__cl_rdytramp_{}_{})", comp.name, a.name),
                )
            } else {
                ("None".to_string(), "None".to_string())
            };
            let (resp_size, resp_align, entry_stride, payload_off) =
                if a.latency.is_some() {
                    match layouts.canonical.get(&a.ret.key()) {
                        Some(cl) => {
                            let align = (cl.align as usize).max(1);
                            let poff = (4 + align - 1) & !(align - 1);
                            let ea = align.max(4);
                            let stride =
                                (poff + cl.size as usize + ea - 1) & !(ea - 1);
                            (cl.size, cl.align, stride as u64, poff as u64)
                        }
                        None => (0, 0, 0, 0),
                    }
                } else {
                    (0, 0, 0, 0)
                };
            let (lat_cycles, lat_kind) = match &a.latency {
                Some((c, k)) => (*c as u64, format!("Some({k:?})")),
                None => (0, "None".to_string()),
            };
            // Trace leaf tables (batch 10c); empty on
            // uncovered types (typed metadata serves).
            let arg_leaves = crate::trace_table::method_arg_leaves(model, &a.args, &arg_locs(a), a.family)
                .map(|l| crate::trace_table::leaves_source(&l))
                .unwrap_or_else(|_| "&[]".to_string());
            let ret_leaves = crate::trace_table::method_ret_leaves(model, &a.ret, "ret", &action_loc(a))
                .map(|l| crate::trace_table::leaves_source(&l))
                .unwrap_or_else(|_| "&[]".to_string());
            let resp_leaves = if a.latency.is_some() {
                crate::trace_table::method_ret_leaves(model, &a.ret, "resp", &action_loc(a))
                    .map(|l| crate::trace_table::leaves_source(&l))
                    .unwrap_or_else(|_| "&[]".to_string())
            } else {
                "&[]".to_string()
            };
            let (advance_fn, clear_fn) =
                if a.latency.is_some() && cg.hook_compiled.contains(&comp.name) {
                    (
                        format!("Some(__cl_latencytramp_{}_{}_advance)", comp.name, a.name),
                        format!("Some(__cl_latencytramp_{}_{}_clear)", comp.name, a.name),
                    )
                } else {
                    ("None".to_string(), "None".to_string())
                };
            let (loc_file, loc_line) = loc_pair(model, &action_loc(a));
            format!(
                "::ratchet::RawMethodDesc {{ name: {:?}, family: {}, vis: {}, latency_cycles: {}, latency_kind: {}, call: {}, rdy: {}, advance_fn: {}, clear_fn: {}, resp_size: {}, resp_align: {}, entry_stride: {}, payload_off: {}, arg_leaves: {}, ret_leaves: {}, resp_leaves: {}, summary: {}, guard_summary: {}, loc_file: {:?}, loc_line: {} }}",
                a.name,
                a.family,
                opt_str_source(&a.callee_vis),
                lat_cycles,
                lat_kind,
                call,
                rdy,
                advance_fn,
                clear_fn,
                resp_size,
                resp_align,
                entry_stride,
                payload_off,
                arg_leaves,
                ret_leaves,
                resp_leaves,
                charged_summary_refs(model, comp, &a.summary),
                charged_summary_refs(model, comp, &a.guard_summary),
                loc_file,
                loc_line,
            )
        })
        .collect();
    let caller_fields: Vec<String> = reg
        .caller_fields
        .iter()
        .map(|name| {
            let f = comp.fields.iter().find(|x| &x.name == name);
            let elems = match f.map(|x| &x.ty) {
                Some(Ty::Array(_, n)) => n.const_val().unwrap_or(0) as u64,
                Some(Ty::Vec(_)) => 0,
                _ => 1,
            };
            let (loc_file, loc_line) =
                loc_pair(model, &f.and_then(|x| x.loc.clone()));
            format!(
                "::ratchet::RawCallerFieldDesc {{ name: {:?}, offset: {}, elems: {}, stride: 16, loc_file: {:?}, loc_line: {} }}",
                name,
                offset_of(name),
                elems,
                loc_file,
                loc_line,
            )
        })
        .collect();
    let hooks = |v: &[ratchet_derive::HookOp]| -> Vec<String> {
        v.iter()
            .map(|h| {
                format!(
                    "::ratchet::RawHookDesc {{ op: {:?}, field: {:?}, shape: {:?}, paired: {} }}",
                    h.op,
                    h.field,
                    h.shape,
                    opt_str_source(&h.paired),
                )
            })
            .collect()
    };
    let hook_fn = |kind: &str| -> String {
        if cg.hook_compiled.contains(&comp.name) {
            format!("Some(__cl_hooktramp_{}_{kind})", comp.name)
        } else {
            "None".to_string()
        }
    };
    let probes: Vec<String> = reg
        .probes
        .iter()
        .map(|pr| {
            let f = |kind: &str| -> String {
                if cg.hook_compiled.contains(&comp.name)
                    && (kind != "apply" || pr.rw)
                {
                    format!("Some(__cl_probetramp_{}_{}_{kind})", comp.name, pr.name)
                } else {
                    "None".to_string()
                }
            };
            let (loc_file, loc_line) = loc_pair(
                model,
                &comp
                    .fields
                    .iter()
                    .find(|x| x.name == pr.name)
                    .and_then(|x| x.loc.clone()),
            );
            format!(
                "::ratchet::RawProbeDesc {{ name: {:?}, layer: {:?}, rw: {}, apply_at_end: {}, sample_fn: {}, apply_fn: {}, clear_force_fn: {}, loc_file: {:?}, loc_line: {} }}",
                pr.name,
                pr.layer,
                pr.rw,
                pr.apply_at_end,
                f("sample"),
                f("apply"),
                f("clear_force"),
                loc_file,
                loc_line,
            )
        })
        .collect();
    // Trace sections (batch 10c); empty table on any
    // uncovered field (typed closures serve).
    let trace_fields = crate::trace_table::comp_trace_sections(model, comp, &offset_of)
        .map(|secs| crate::trace_table::sections_source(&secs))
        .unwrap_or_default();
    s.push_str(&format!(
        "pub static __CL_RAW_DESC_{}: ::ratchet::RawCompDesc = ::ratchet::RawCompDesc {{\n    name: {:?},\n    mangled: {:?},\n    synth: {:?},\n    loc_file: {:?},\n    loc_line: {},\n    instance_size: {},\n    fields: &[{}],\n    actions: &[{}],\n    methods: &[{}],\n    caller_fields: &[{}],\n    reset: &[{}],\n    auto_commit: &[{}],\n    clear: &[{}],\n    reset_fn: {},\n    auto_commit_fn: {},\n    clear_fn: {},\n    probes: &[{}],\n    trace_fields: &[{}],\n    fault_panic: Some(__cl_fault_panic),\n}};\n\n",
        comp.name,
        reg.name,
        comp.name,
        reg.synth,
        loc_pair(model, &comp.loc).0,
        loc_pair(model, &comp.loc).1,
        canon.map(|c| c.size).unwrap_or(0),
        fields.join(", "),
        actions.join(", "),
        methods.join(", "),
        caller_fields.join(", "),
        hooks(&reg.reset).join(", "),
        hooks(&reg.auto_commit).join(", "),
        hooks(&reg.clear).join(", "),
        hook_fn("reset"),
        hook_fn("auto_commit"),
        hook_fn("clear"),
        probes.join(", "),
        trace_fields,
    ));
    Some(s)
}

fn sim_facade_source(layouts: &LayoutPlan, model: &Model, cg: &codegen::CodegenOutput) -> String {
    let mut s = String::new();
    // Batch 9c: descriptor statics for every component
    // added or bound through a compiled shim.
    let mut desc_comps: std::collections::BTreeSet<String> = Default::default();
    desc_comps.extend(cg.sim_add_named.iter().cloned());
    desc_comps.extend(cg.bind_shims.values().map(|v| v.1.clone()));
    let mut has_desc: std::collections::BTreeSet<String> = Default::default();
    for cname in &desc_comps {
        let Some(comp) = model.components.get(cname) else { continue };
        if comp.is_generic {
            continue;
        }
        if let Some(text) = raw_desc_source(layouts, model, cg, comp) {
            has_desc.insert(cname.clone());
            s.push_str(&text);
        }
    }
    // Batch 11a descriptor completeness: everything raw
    // registration/bind needs is in the table (exec /
    // hook / dispatch trampolines compiled, trace
    // sections covered, summary refs charged, caller
    // offsets known, no probes/latency/interfaces).
    // Complete components register/bind descriptor-only
    // through the generic host shims; incomplete ones
    // keep a typed arm inside the generic shim (or
    // their per-component shim when codegen's gate
    // already excluded them).
    let complete = |cname: &str| -> bool {
        if !has_desc.contains(cname) || !cg.hook_compiled.contains(cname) {
            return false;
        }
        let Some(comp) = model.components.get(cname) else {
            return false;
        };
        let Some(reg) = &comp.registration else {
            return false;
        };
        if !reg.probes.is_empty() || !reg.implements.is_empty() {
            return false;
        }
        let Some(canon) = layouts.canonical.get(&format!("s_{cname}")) else {
            return false;
        };
        if (canon.size == 0 && !comp.fields.is_empty())
            || !reg
                .caller_fields
                .iter()
                .all(|n| canon.field_offsets.iter().any(|(f, _)| f == n))
        {
            return false;
        }
        for a in &comp.actions {
            let key = format!("{cname}::{}", a.name);
            let ok = match a.kind {
                ActionKind::Once | ActionKind::Commit => {
                    cg.exec_compiled.contains(&key)
                }
                ActionKind::Callee => cg.tramp_compiled.contains(&key),
                ActionKind::Latency => {
                    cg.hook_compiled.contains(cname)
                        && layouts.canonical.contains_key(&a.ret.key())
                }
                _ => true,
            };
            if !ok {
                return false;
            }
            if charged_summary_refs(model, comp, &a.summary)
                .contains("helper_call")
                || charged_summary_refs(model, comp, &a.guard_summary)
                    .contains("helper_call")
            {
                return false;
            }
        }
        let offset_of = |name: &str| -> u64 {
            canon
                .field_offsets
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, o)| *o)
                .unwrap_or(u64::MAX)
        };
        crate::trace_table::comp_trace_sections(model, comp, &offset_of)
            .is_ok()
    };
    let complete_comps: std::collections::BTreeSet<String> = desc_comps
        .iter()
        .filter(|c| complete(c))
        .cloned()
        .collect();
    // Descriptor table (batch 11a): mangled name ->
    // descriptor for every complete component; the
    // generic host shims resolve names through it. This
    // is the table a JS/C host driver resolves against
    // the wasm sidecar descriptor list.
    if !cg.generic_add_named.is_empty() || !cg.generic_binds.is_empty() {
        let rows: Vec<String> = complete_comps
            .iter()
            .map(|c| format!("({c:?}, &__CL_RAW_DESC_{c})"))
            .collect();
        s.push_str(&format!(
            "pub static __CL_DESC_TABLE: &[(&str, &::ratchet::RawCompDesc)] = &[{}];\n\n",
            rows.join(", ")
        ));
    }
    let register_raw = |cname: &str| -> String {
        if has_desc.contains(cname) {
            format!(
                "        (*(sim as *mut Sim)).__cl_register_raw(h.id(), h.__cl_raw_ptr() as u64, &crate::__CL_LAYOUTS as *const crate::Layouts as u64, &__CL_RAW_DESC_{cname});\n        h.__cl_set_descriptor(&__CL_RAW_DESC_{cname} as *const ::ratchet::RawCompDesc as u64);\n"
            )
        } else {
            String::new()
        }
    };
    for cname in &cg.sim_add_named {
        if cg.generic_add_named.contains(cname) {
            continue;
        }
        let Some(comp) = model.components.get(cname) else { continue };
        if comp.is_generic {
            continue;
        }
        let cty = comp.rust_path.clone();
        let register = register_raw(cname);
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn __cl_sim_add_named_{cname}(sim: *mut u8, name: *const u8, comp: *const u8, out: *mut u8) {{\n    unsafe {{\n        let name = std::ptr::read(name as *const String);\n        let comp = std::ptr::read(comp as *const {cty});\n        let h = (*(sim as *mut Sim)).add_named(&name, comp);\n{register}        std::ptr::write(out as *mut CompHandle<{cty}>, h);\n    }}\n}}\n\n"
        ));
    }
    // Generic host add_named (batch 11a).
    if !cg.generic_add_named.is_empty() {
        let mut arms = String::new();
        for cname in &cg.generic_add_named {
            if complete_comps.contains(cname) {
                continue;
            }
            let Some(comp) = model.components.get(cname) else { continue };
            if comp.is_generic {
                continue;
            }
            let cty = comp.rust_path.clone();
            let register = register_raw(cname);
            arms.push_str(&format!(
                "            {cname:?} => {{\n                let comp = std::ptr::read(comp as *const {cty});\n                let h = (*(sim as *mut Sim)).add_named(&name, comp);\n{register}                std::ptr::write(out as *mut CompHandle<{cty}>, h);\n            }}\n"
            ));
        }
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_add_named(sim: *mut u8, name: *const u8, comp: *const u8, out: *mut u8, mangled_ptr: *const u8, mangled_len: u64) {{\n    unsafe {{\n        let name = std::ptr::read(name as *const String);\n        let mangled = std::str::from_utf8(std::slice::from_raw_parts(mangled_ptr, mangled_len as usize)).unwrap_or(\"\");\n        if let Some((_, desc)) = __CL_DESC_TABLE.iter().find(|(n, _)| *n == mangled) {{\n            (*(sim as *mut Sim)).__cl_add_raw_handle(&name, comp as u64, &crate::__CL_LAYOUTS as *const crate::Layouts as u64, desc, out as u64).unwrap_or_else(|e| panic!(\"__cl_host_add_named {{mangled}}: {{e}}\"));\n            return;\n        }}\n        match mangled {{\n{arms}            other => panic!(\"__cl_host_add_named: unknown component {{other}}\"),\n        }}\n    }}\n}}\n\n"
        ));
    }
    // Typed-bind trampoline install (batch 9b/9c),
    // shared by per-bind shims and generic typed arms.
    let bind_install = |caller_ty: &crate::types::Ty,
                        comp_name: &str,
                        action_name: &str,
                        cty: &str,
                        caller_rty: &str|
     -> String {
        let tramp_key = format!("{comp_name}::{action_name}");
        if cg.tramp_compiled.contains(&tramp_key) {
            let (arg_rty, ret_rty) = match caller_ty {
                crate::types::Ty::Caller(a, r) => (
                    rust_type(a, &model.structs),
                    rust_type(r, &model.structs),
                ),
                _ => ("()".to_string(), "()".to_string()),
            };
            let descriptor = if has_desc.contains(comp_name) {
                format!("&__CL_RAW_DESC_{comp_name} as *const ::ratchet::RawCompDesc as u64")
            } else {
                "0".to_string()
            };
            format!(
                "        extern \"C\" {{ fn __cl_tramp_{comp_name}_{action_name}(instance: u64, index: u64, args: u64, out: u64, desc: u64, entry: u64) -> i32; fn __cl_rdytramp_{comp_name}_{action_name}(instance: u64, index: u64, desc: u64, entry: u64) -> i32; }}\n        (*(caller as *const {caller_rty})).__cl_install_raw((*(handle as *const CompHandle<{cty}>)).__cl_raw_ptr() as u64, __cl_tramp_{comp_name}_{action_name} as *const () as usize as u64, __cl_rdytramp_{comp_name}_{action_name} as *const () as usize as u64, &crate::__CL_LAYOUTS as *const crate::Layouts as u64, std::mem::size_of::<{arg_rty}>() as u64, std::mem::size_of::<{ret_rty}>() as u64, {descriptor});\n"
            )
        } else {
            String::new()
        }
    };
    for (name, (caller_ty, comp_name, ref_expr, ndyn, action_name)) in &cg.bind_shims {
        if cg.generic_binds.contains(name) {
            continue;
        }
        let Some(comp) = model.components.get(comp_name) else { continue };
        if comp.is_generic {
            continue;
        }
        let cty = comp.rust_path.clone();
        let caller_rty = rust_type(caller_ty, &model.structs);
        let dyn_params: String = (0..*ndyn)
            .map(|i| format!(", __cl_arg{i}: usize"))
            .collect();
        let install =
            bind_install(caller_ty, comp_name, action_name, &cty, &caller_rty);
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn {name}(caller: *mut u8, handle: *const u8{dyn_params}) {{\n    unsafe {{\n        bind(&mut *(caller as *mut {caller_rty}), &*(handle as *const CompHandle<{cty}>), {ref_expr});\n{install}    }}\n}}\n\n"
        ));
    }
    // Generic host bind / bind_latency (batch
    // 11a/11c): descriptor-table bind for complete
    // components (identity from the handle arena
    // entry), typed arms otherwise.
    for (bind_kind, host_fn) in [
        ("", "__cl_host_bind"),
        ("latency", "__cl_host_bind_latency"),
        ("declared", "__cl_host_bind_declared"),
        ("contract", "__cl_host_bind_contract"),
    ] {
        let is_latency = bind_kind == "latency";
        let binds: Vec<&String> = cg
            .generic_binds
            .iter()
            .filter(|name| {
                let info_kind = cg
                    .generic_bind_info
                    .get(*name)
                    .map(|(k, _)| k.as_str())
                    .unwrap_or("");
                if bind_kind == "declared" || bind_kind == "contract" {
                    return info_kind == bind_kind;
                }
                if !info_kind.is_empty() {
                    return false;
                }
                cg.bind_shims.get(*name).map(|v| {
                    matches!(v.0, crate::types::Ty::LatencyCaller(_, _))
                        == is_latency
                }) == Some(true)
            })
            .collect();
        if binds.is_empty() {
            continue;
        }
        let mut arms = String::new();
        for name in &binds {
            let Some((caller_ty, comp_name, ref_expr, ndyn, action_name)) =
                cg.bind_shims.get(*name)
            else {
                continue;
            };
            if complete_comps.contains(comp_name) {
                continue;
            }
            let Some(comp) = model.components.get(comp_name) else { continue };
            if comp.is_generic {
                continue;
            }
            let cty = comp.rust_path.clone();
            let caller_rty = rust_type(caller_ty, &model.structs);
            let install = if is_latency {
                String::new()
            } else {
                bind_install(caller_ty, comp_name, action_name, &cty, &caller_rty)
            };
            let bind_fn = if is_latency { "bind_latency" } else { "bind" };
            let inner = ref_expr
                .rsplit_once('(')
                .and_then(|(_, rest)| rest.strip_suffix(')'))
                .unwrap_or("")
                .trim();
            let (index_pat, ref_typed) = if *ndyn > 0 {
                (
                    "_".to_string(),
                    ref_expr.replace("__cl_arg0", "(index as usize)"),
                )
            } else if inner.is_empty() {
                ("-1".to_string(), ref_expr.clone())
            } else {
                (inner.to_string(), ref_expr.clone())
            };
            let arm_key = cg
                .generic_bind_info
                .get(*name)
                .map(|(_, info)| info.clone())
                .unwrap_or_else(|| caller_ty.key());
            let set_info = match bind_kind {
                "declared" => "                ::ratchet::__cl_set_caller_declared(caller as u64, key);\n",
                "contract" => "                ::ratchet::__cl_set_caller_contract(caller as u64, key, method);\n",
                _ => "",
            };
            arms.push_str(&format!(
                "            ({arm_key:?}, {comp_name:?}, {action_name:?}, {index_pat}) => {{\n                {bind_fn}(&mut *(caller as *mut {caller_rty}), &*(handle as *const CompHandle<{cty}>), {ref_typed});\n{install}{set_info}            }}\n"
            ));
        }
        let raw_set_info = match bind_kind {
            "declared" => "            ::ratchet::__cl_set_caller_declared(caller as u64, key);\n",
            "contract" => "            ::ratchet::__cl_set_caller_contract(caller as u64, key, method);\n",
            _ => "",
        };
        let raw_call = if is_latency {
            "::ratchet::__cl_bind_latency_raw_entry(caller as u64, instance, &crate::__CL_LAYOUTS as *const crate::Layouts as u64, desc, sim_id, comp_id as usize, method, arg_size, ret_size)"
        } else {
            "::ratchet::__cl_bind_raw_entry(caller as u64, instance, &crate::__CL_LAYOUTS as *const crate::Layouts as u64, desc, sim_id, comp_id as usize, method, if index < 0 { None } else { Some(index as usize) }, arg_size, ret_size)"
        };
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn {host_fn}(caller: *mut u8, handle: *const u8, comp_ptr: *const u8, comp_len: u64, meth_ptr: *const u8, meth_len: u64, index: i64, arg_size: u64, ret_size: u64, key_ptr: *const u8, key_len: u64) {{\n    unsafe {{\n        let comp_name = std::str::from_utf8(std::slice::from_raw_parts(comp_ptr, comp_len as usize)).unwrap_or(\"\");\n        let method = std::str::from_utf8(std::slice::from_raw_parts(meth_ptr, meth_len as usize)).unwrap_or(\"\");\n        let key = std::str::from_utf8(std::slice::from_raw_parts(key_ptr, key_len as usize)).unwrap_or(\"\");\n        if let Some((_, desc)) = __CL_DESC_TABLE.iter().find(|(n, _)| *n == comp_name) {{\n            let entry = *(handle as *const u64);\n            let instance = *((entry + 16) as *const u64);\n            let sim_id = *((entry + 24) as *const u64);\n            let comp_id = *((entry + 32) as *const u64);\n            {raw_call}.unwrap_or_else(|e| panic!(\"{host_fn} {{comp_name}}.{{method}}: {{e}}\"));\n{raw_set_info}            return;\n        }}\n        match (key, comp_name, method, index) {{\n{arms}            other => panic!(\"{host_fn}: unknown bind {{other:?}}\"),\n        }}\n    }}\n}}\n\n"
        ));
    }
    // Generic host elaborate/trace_finish (batch 11b):
    // fixed Result shapes, canonical ClRes out.
    if cg.host_sim_ops.contains("elaborate") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_elaborate(sim: *mut u8, out: *mut u8) {\n    unsafe { let v = (*(sim as *mut Sim)).elaborate().map_err(|e| e.to_string()); let v = match v { Ok(v) => ::ratchet::ClRes::Ok(v), Err(v) => ::ratchet::ClRes::Err(v) }; std::ptr::write(out as *mut ::ratchet::ClRes<(), ::std::string::String>, v); }\n}\n\n",
        );
    }
    if cg.host_sim_ops.contains("trace_finish") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_trace_finish(sim: *mut u8, out: *mut u8) {\n    unsafe { let v = (*(sim as *mut Sim)).trace_finish(); let v = match v { Ok(v) => ::ratchet::ClRes::Ok(v), Err(v) => ::ratchet::ClRes::Err(v) }; std::ptr::write(out as *mut ::ratchet::ClRes<(), ::std::io::Error>, v); }\n}\n\n",
        );
    }
    // Host trace-range ops (seeded TB entry methods call
    // Sim::trace_range / trace_range_clear /
    // trace_ranges_from_spec / trace_range_from_env).
    if cg.host_sim_ops.contains("trace_range") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_trace_range(sim: *mut u8, start: u64, stop: u64) {\n    unsafe { (*(sim as *mut Sim)).trace_range(start, stop); }\n}\n\n",
        );
    }
    if cg.host_sim_ops.contains("trace_range_clear") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_trace_range_clear(sim: *mut u8) {\n    unsafe { (*(sim as *mut Sim)).trace_range_clear(); }\n}\n\n",
        );
    }
    if cg.host_sim_ops.contains("trace_ranges_from_spec") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_trace_ranges_from_spec(sim: *mut u8, ptr: *const u8, len: u64, out: *mut u8) {\n    unsafe { let spec = std::str::from_utf8(std::slice::from_raw_parts(ptr, len as usize)).unwrap_or(\"\"); let v = (*(sim as *mut Sim)).trace_ranges_from_spec(spec); let v = match v { Ok(v) => ::ratchet::ClRes::Ok(v), Err(v) => ::ratchet::ClRes::Err(v) }; std::ptr::write(out as *mut ::ratchet::ClRes<(), ::std::string::String>, v); }\n}\n\n",
        );
    }
    if cg.host_sim_ops.contains("trace_range_from_env") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_trace_range_from_env(sim: *mut u8, out: *mut u8) {\n    unsafe { let v = (*(sim as *mut Sim)).trace_range_from_env(); let v = match v { Ok(v) => ::ratchet::ClRes::Ok(v), Err(v) => ::ratchet::ClRes::Err(v) }; std::ptr::write(out as *mut ::ratchet::ClRes<bool, ::std::string::String>, v); }\n}\n\n",
        );
    }
    // Host monitor taps: typed Sim::tap / drain. The
    // receiver blob holds the typed TapReceiver (<= 64 B);
    // drain converts typed events to the canonical
    // {cycle, args, ret} layout. Dispatch by sizes when
    // several tap types are in use.
    {
        let tap_types: Vec<(&str, &str)> = cg
            .host_sim_ops
            .iter()
            .filter_map(|op| {
                let mut it = op.split('\t');
                match (it.next(), it.next(), it.next()) {
                    (Some("tap"), Some(a), Some(r)) => Some((a, r)),
                    _ => None,
                }
            })
            .collect();
        if !tap_types.is_empty() {
            let mut arms = String::new();
            for (a, r) in &tap_types {
                arms.push_str(&format!(
                    "        (a, r) if a == std::mem::size_of::<{a}>() as u64 && r == std::mem::size_of::<{r}>() as u64 => {{\n            let recv = (*(sim as *mut Sim)).tap(&*(caller as *const ::ratchet::Caller<{a}, {r}>), name);\n            assert!(std::mem::size_of::<::ratchet::TapReceiver<{a}, {r}>>() <= 64);\n            std::ptr::write_bytes(out, 0, 64);\n            std::ptr::write(out as *mut ::ratchet::TapReceiver<{a}, {r}>, recv);\n        }}\n"
                ));
            }
            s.push_str(&format!(
                "#[no_mangle]\npub extern \"C\" fn __cl_host_sim_tap(sim: *mut u8, caller: *const u8, name_ptr: *const u8, name_len: u64, out: *mut u8, arg_size: u64, ret_size: u64) {{\n    unsafe {{\n        let name = std::str::from_utf8(std::slice::from_raw_parts(name_ptr, name_len as usize)).unwrap_or(\"\");\n        match (arg_size, ret_size) {{\n{arms}            other => panic!(\"__cl_host_sim_tap: unknown tap sizes {{other:?}}\"),\n        }}\n    }}\n}}\n\n"
            ));
        }
        let drain_types: Vec<(&str, &str)> = cg
            .host_sim_ops
            .iter()
            .filter_map(|op| {
                let mut it = op.split('\t');
                match (it.next(), it.next(), it.next()) {
                    (Some("tap_drain"), Some(a), Some(r)) => Some((a, r)),
                    _ => None,
                }
            })
            .collect();
        if !drain_types.is_empty() {
            let mut arms = String::new();
            for (a, r) in &drain_types {
                arms.push_str(&format!(
                    "        (e, a, r) if e == event_size && a == std::mem::size_of::<{a}>() as u64 && r == std::mem::size_of::<{r}>() as u64 => {{\n            let events = (*(recv as *const ::ratchet::TapReceiver<{a}, {r}>)).drain();\n            let mut buf: Vec<u8> = Vec::with_capacity(events.len() * event_size as usize);\n            buf.resize(events.len() * event_size as usize, 0);\n            for (i, ev) in events.iter().enumerate() {{\n                let base = buf.as_mut_ptr().add(i * event_size as usize);\n                std::ptr::write(base as *mut u64, ev.cycle);\n                std::ptr::copy_nonoverlapping(&ev.args as *const {a} as *const u8, base.add(8), std::mem::size_of::<{a}>());\n                std::ptr::copy_nonoverlapping(&ev.ret as *const {r} as *const u8, base.add(8 + ((std::mem::size_of::<{a}>() + 7) & !7)), std::mem::size_of::<{r}>());\n            }}\n            let len = events.len() as u64;\n            let cap = if event_size == 0 {{ 0 }} else {{ (buf.capacity() / event_size as usize) as u64 }};\n            let ptr = if buf.is_empty() {{ 8u64 }} else {{ buf.as_mut_ptr() as u64 }};\n            std::mem::forget(buf);\n            std::ptr::write(out as *mut u64, cap);\n            std::ptr::write(out.add(8) as *mut u64, ptr);\n            std::ptr::write(out.add(16) as *mut u64, len);\n        }}\n"
                ));
            }
            s.push_str(&format!(
                "#[no_mangle]\npub extern \"C\" fn __cl_host_tap_drain(recv: *const u8, out: *mut u8, event_size: u64, arg_size: u64, ret_size: u64) {{\n    unsafe {{\n        match (event_size, arg_size, ret_size) {{\n{arms}            other => panic!(\"__cl_host_tap_drain: unknown tap sizes {{other:?}}\"),\n        }}\n    }}\n}}\n\n"
            ));
            // tap_len shares the drain type dispatch by
            // receiver identity: first type wins (len is
            // layout-independent queue length at a fixed
            // offset in TapReceiver's Rc queue is not
            // accessible; use the typed len()).
            let (a, r) = drain_types[0];
            s.push_str(&format!(
                "#[no_mangle]\npub extern \"C\" fn __cl_host_tap_len(recv: *const u8) -> u64 {{\n    unsafe {{ (*(recv as *const ::ratchet::TapReceiver<{a}, {r}>)).len() as u64 }}\n}}\n\n"
            ));
        }
    }
    // Generic host tick (batch 11c): plain tick with no
    // testbench closure; tick_with keeps the ctx ABI.
    if cg.host_sim_ops.contains("tick") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_tick(sim: *mut u8) {\n    unsafe { (*(sim as *mut Sim)).tick(); }\n}\n\n",
        );
    }
    // Host env::var: (name_ptr, name_len, out_string) ->
    // status (0 Ok / 1 NotPresent / 2 NotUnicode). The C
    // and JS hosts provide the same import for NO_STUB /
    // wasm; the NotUnicode OsString contents are dropped
    // on every host (canonical discriminant only).
    if cg.host_sim_ops.contains("env_var") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_env_var(name_ptr: *const u8, name_len: u64, out: *mut u8) -> u64 {\n    unsafe {\n        let name = std::str::from_utf8(std::slice::from_raw_parts(name_ptr, name_len as usize)).unwrap_or(\"\");\n        match std::env::var(name) {\n            Ok(v) => { std::ptr::write(out as *mut String, v); 0 }\n            Err(std::env::VarError::NotPresent) => 1,\n            Err(std::env::VarError::NotUnicode(_)) => 2,\n        }\n    }\n}\n\n",
        );
    }
    // Generic host declare_external (batch 11a).
    if cg.host_sim_ops.contains("declare_external") {
        s.push_str(
            "#[no_mangle]\npub extern \"C\" fn __cl_host_declare_external(sim: *mut u8, caller: *const u8) {\n    unsafe { (*(sim as *mut Sim)).__cl_declare_external_raw(caller as u64); }\n}\n\n",
        );
    }
    s
}

fn std_shims_source(layouts: &LayoutPlan, model: &Model, cg: &CodegenOutput) -> String {
    let mut s = String::new();
    for (req, ty) in &cg.std_shims {
        let Some((kind, key)) = req.split_once(':') else { continue };
        if ty_has_param(ty) {
            continue;
        }
        let rty = rust_type(ty, &model.structs);
        match kind {
            "hashmap_new" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_new_{key}(out: *mut u8) {{\n    unsafe {{ std::ptr::write(out as *mut {rty}, <{rty}>::default()); }}\n}}\n\n"
                ));
            }
            "hashmap_get" => {
                let Ty::HashMap(k, v) = ty else { continue };
                let krty = rust_type(k, &model.structs);
                let vrty = rust_type(v, &model.structs);
                // Option<&V> and Option<&mut V> share layout,
                // so one shim serves get and get_mut.
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_get_{key}(map: *const u8, key: *const u8, out: *mut u8) {{\n    unsafe {{\n        let v: Option<&{vrty}> = (*(map as *const {rty})).get(&*(key as *const {krty}));\n        std::ptr::write(out as *mut ::ratchet::ClOpt<&{vrty}>, v.into());\n    }}\n}}\n\n"
                ));
            }
            "hashmap_contains_key" => {
                let Ty::HashMap(k, _) = ty else { continue };
                let krty = rust_type(k, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_contains_key_{key}(map: *const u8, key: *const u8) -> i32 {{\n    unsafe {{ if (*(map as *const {rty})).contains_key(&*(key as *const {krty})) {{ 1 }} else {{ 0 }} }}\n}}\n\n"
                ));
            }
            "hashmap_len" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_len_{key}(map: *const u8) -> i64 {{\n    unsafe {{ (*(map as *const {rty})).len() as i64 }}\n}}\n\n"
                ));
            }
            "hashmap_get_mut" => {
                let Ty::HashMap(k, v) = ty else { continue };
                let krty = rust_type(k, &model.structs);
                let vrty = rust_type(v, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_get_mut_{key}(map: *mut u8, key: *const u8, out: *mut u8) {{\n    unsafe {{ let v: Option<&mut {vrty}> = (*(map as *mut {rty})).get_mut(&*(key as *const {krty})); std::ptr::write(out as *mut ::ratchet::ClOpt<&mut {vrty}>, v.into()); }}\n}}\n\n"
                ));
            }
            "hashmap_remove" => {
                let Ty::HashMap(k, v) = ty else { continue };
                let krty = rust_type(k, &model.structs);
                let vrty = rust_type(v, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_remove_{key}(map: *mut u8, key: *const u8, out: *mut u8) {{\n    unsafe {{ let v: Option<{vrty}> = (*(map as *mut {rty})).remove(&*(key as *const {krty})); std::ptr::write(out as *mut ::ratchet::ClOpt<{vrty}>, v.into()); }}\n}}\n\n"
                ));
            }
            "hashmap_insert" => {
                let Ty::HashMap(k, v) = ty else { continue };
                let krty = rust_type(k, &model.structs);
                let vrty = rust_type(v, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_insert_{key}(map: *mut u8, key: *const u8, value: *const u8, out: *mut u8) {{\n    unsafe {{ let v: Option<{vrty}> = (*(map as *mut {rty})).insert(std::ptr::read(key as *const {krty}), std::ptr::read(value as *const {vrty})); std::ptr::write(out as *mut ::ratchet::ClOpt<{vrty}>, v.into()); }}\n}}\n\n"
                ));
            }
            "hashmap_clear" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_clear_{key}(map: *mut u8) {{\n    unsafe {{ (*(map as *mut {rty})).clear(); }}\n}}\n\n"
                ));
            }
            "vec_len_data" => {
                // Batch 8a: len/data are inline; this shim
                // request now only carries the non-plain-data
                // clear fallback. Wrappers source emits the
                // clear definition for layout-plan types;
                // emit it here for local-only Vecs.
                if !layouts.types.contains_key(key) {
                    s.push_str(&format!(
                        "#[no_mangle]\npub extern \"C\" fn __cl_vec_{key}_clear(ptr: *mut u8) {{\n    unsafe {{ (*(ptr as *mut {rty})).clear(); }}\n}}\n\n"
                    ));
                }
            }
            "sim_declare_external" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_sim_declare_external_{key}(sim: *mut u8, caller: *const u8) {{\n    unsafe {{ (*(sim as *mut Sim)).declare_external(&*(caller as *const {rty})); }}\n}}\n\n"
                ));
            }
            "sim_elaborate" => {
                let conv = conv_expr("v", ty, true, model);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_sim_elaborate_{key}(sim: *mut u8, out: *mut u8) {{\n    unsafe {{ let v = (*(sim as *mut Sim)).elaborate().map_err(|e| e.to_string()); let v = {conv}; std::ptr::write(out as *mut {rty}, v); }}\n}}\n\n"
                ));
            }
            "sim_trace_finish" => {
                let conv = conv_expr("v", ty, true, model);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_sim_trace_finish_{key}(sim: *mut u8, out: *mut u8) {{\n    unsafe {{ let v = (*(sim as *mut Sim)).trace_finish(); let v = {conv}; std::ptr::write(out as *mut {rty}, v); }}\n}}\n\n"
                ));
            }
            "clone" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_clone_{key}(src: *const u8, out: *mut u8) {{\n    unsafe {{ std::ptr::write(out as *mut {rty}, (*(src as *const {rty})).clone()); }}\n}}\n\n"
                ));
            }
            "vecdeque_new" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_vecdeque_new_{key}(out: *mut u8) {{\n    unsafe {{ std::ptr::write(out as *mut {rty}, <{rty}>::new()); }}\n}}\n\n"
                ));
            }
            "vecdeque_push_back" | "vecdeque_push_front" => {
                let Ty::VecDeque(elem) = ty else { continue };
                let erty = rust_type(elem, &model.structs);
                let method = if kind.ends_with("back") { "push_back" } else { "push_front" };
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_{kind}_{key}(vd: *mut u8, elem: *const u8) {{\n    unsafe {{ (*(vd as *mut {rty})).{method}(*(elem as *const {erty})); }}\n}}\n\n"
                ));
            }
            "vecdeque_len" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_vecdeque_len_{key}(vd: *const u8) -> i64 {{\n    unsafe {{ (*(vd as *const {rty})).len() as i64 }}\n}}\n\n"
                ));
            }
            "vecdeque_clear" => {
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_vecdeque_clear_{key}(vd: *mut u8) {{\n    unsafe {{ (*(vd as *mut {rty})).clear(); }}\n}}\n\n"
                ));
            }
            "vecdeque_pop_front" => {
                let Ty::VecDeque(elem) = ty else { continue };
                let erty = rust_type(elem, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_vecdeque_pop_front_{key}(vd: *mut u8, out: *mut u8) {{\n    unsafe {{\n        let v: Option<{erty}> = (*(vd as *mut {rty})).pop_front();\n        std::ptr::write(out as *mut ::ratchet::ClOpt<{erty}>, v.into());\n    }}\n}}\n\n"
                ));
            }
            "vecdeque_front" => {
                let Ty::VecDeque(elem) = ty else { continue };
                let erty = rust_type(elem, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_vecdeque_front_{key}(vd: *const u8, out: *mut u8) {{\n    unsafe {{\n        let v: Option<&{erty}> = (*(vd as *const {rty})).front();\n        std::ptr::write(out as *mut ::ratchet::ClOpt<&{erty}>, v.into());\n    }}\n}}\n\n"
                ));
            }
            "hashmap_entry_or_insert_with" => {
                let Ty::HashMap(k, v) = ty else { continue };
                let krty = rust_type(k, &model.structs);
                let vrty = rust_type(v, &model.structs);
                s.push_str(&format!(
                    "#[no_mangle]\npub extern \"C\" fn __cl_hashmap_entry_or_insert_with_{key}(map: *mut u8, key: *const u8, init: extern \"C\" fn(*mut u8, *mut u8), ctx: *mut u8, out: *mut u8) {{\n    unsafe {{\n        let m = &mut *(map as *mut {rty});\n        let k = ::std::ptr::read(key as *const {krty});\n        let v = m.entry(k).or_insert_with(|| {{\n            let mut tmp = ::std::mem::MaybeUninit::<{vrty}>::uninit();\n            init(ctx, tmp.as_mut_ptr() as *mut u8);\n            tmp.assume_init()\n        }});\n        std::ptr::write(out as *mut *mut {vrty}, v as *mut {vrty});\n    }}\n}}\n\n"
                ));
            }
            _ => {}
        }
    }
    s
}

fn format_shims_source(cg: &codegen::CodegenOutput, model: &Model) -> String {
    let mut s = String::new();
    for (name, (fmt, arg_tys)) in &cg.format_shims {
        let params: Vec<String> = arg_tys.iter().enumerate().map(|(i, _)| format!("a{i}: *const u8")).collect();
        let args: Vec<String> = arg_tys.iter().enumerate().map(|(i, t)| {
            let rty = rust_type(t, &model.structs);
            format!("*(a{i} as *const {rty})")
        }).collect();
        let mut all_params = params;
        all_params.push("out: *mut u8".to_string());
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn {name}({}) {{\n    unsafe {{ std::ptr::write(out as *mut String, format!({fmt:?}{})); }}\n}}\n\n",
            all_params.join(", "),
            if args.is_empty() { String::new() } else { format!(", {}", args.join(", ")) }
        ));
    }
    s
}

fn struct_binop_wrappers_source(model: &Model, cg: &CodegenOutput) -> String {
    let mut s = String::new();
    for (tykey, op) in &cg.struct_binops {
        // Equality inlines in codegen (batch 4d); arithmetic
        // struct binops still delegate to the stub.
        if op == "eq" || op == "ne" {
            continue;
        }
        let rt_owned: String;
        let rt = if let Some(sd) = model
            .structs
            .values()
            .find(|sd| &Ty::Struct(sd.name.clone()).key() == tykey)
        {
            &sd.rust_path
        } else if let Some(ed) = model
            .enums
            .values()
            .find(|ed| &Ty::Enum(ed.name.clone()).key() == tykey)
        {
            if op != "eq" && op != "ne" {
                continue;
            }
            rt_owned = ed.rust_path.clone();
            &rt_owned
        } else {
            continue;
        };
        let sym = match op.as_str() {
            "add" => "+",
            "sub" => "-",
            "mul" => "*",
            "div" => "/",
            "rem" => "%",
            "bitand" => "&",
            "bitor" => "|",
            "bitxor" => "^",
            "shl" => "<<",
            "shr" => ">>",
            "eq" => "==",
            "ne" => "!=",
            _ => continue,
        };
        if op == "eq" || op == "ne" {
            // Borrow rather than ptr::read: equality must not
            // bitwise-copy (and potentially drop) either side.
            s.push_str(&format!(
                "#[no_mangle]\npub extern \"C\" fn __cl_op_{op}_{tykey}(a: *const u8, b: *const u8, out: *mut u8) {{\n    let a = unsafe {{ &*(a as *const {rt}) }};\n    let b = unsafe {{ &*(b as *const {rt}) }};\n    let v = a {sym} b;\n    unsafe {{ std::ptr::write(out as *mut bool, v); }}\n}}\n\n"
            ));
            continue;
        }
        s.push_str(&format!(
            "#[no_mangle]\npub extern \"C\" fn __cl_op_{op}_{tykey}(a: *const u8, b: *const u8, out: *mut u8) {{\n    let a = unsafe {{ std::ptr::read(a as *const {rt}) }};\n    let b = unsafe {{ std::ptr::read(b as *const {rt}) }};\n    let v = a {sym} b;\n    unsafe {{ std::ptr::write(out as *mut {rt}, v); }}\n}}\n\n"
        ));
    }
    s
}

/// Stub signature: exact structural hash of everything
/// `emit_stub` consumes, except bodies that the stub
/// replaces with frontend-compiled wrappers. A body-only
/// edit to a compiled action/plain method/pure helper
/// therefore leaves the signature unchanged and the 19 MB
/// stub render (and write) is skipped entirely; any
/// signature, layout, shim, fallback-body, or
/// header change re-renders. Blanking is conservative:
/// a body is excluded only where the corresponding patch
/// function provably replaces it (mirroring its
/// conditions); everything else is hashed in full.
const STUB_SIGNATURE_VERSION: u64 = 52;

#[derive(Serialize, Deserialize)]
struct StubRecord {
    sig: u64,
    stub_hash: u64,
    stub_len: u64,
    stdlib: bool,
    /// Signature prefix (shape/layouts/cg/pure/env) the
    /// per-file contributions below were computed under.
    #[serde(default)]
    prefix: u64,
    /// (file hash, first module path, item count,
    /// contribution) per source-file segment, in collect
    /// order. Reused when prefix and file content are
    /// unchanged, so a one-file edit rehashes one file's
    /// items instead of the whole tree.
    #[serde(default)]
    files: Vec<(u64, String, usize, u64)>,
    /// Split-crate layout was used; `generated` lists every
    /// generated stub file (relpath, hash) and `crates` the
    /// workspace members with their path dependencies, so a
    /// signature hit can restore Cargo.tomls and the manifest
    /// without re-rendering.
    #[serde(default)]
    split: bool,
    #[serde(default)]
    generated: Vec<(String, u64)>,
    #[serde(default)]
    crates: Vec<(String, Vec<String>)>,
}

fn hash_token_stream(
    h: &mut crate::hash::FastHasher,
    ts: TokenStream,
    scratch: &mut String,
) {
    use std::fmt::Write as _;
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Group(g) => {
                h.write_u64(g.delimiter() as u64 + 1);
                hash_token_stream(h, g.stream(), scratch);
                h.write_u64(0xff);
            }
            proc_macro2::TokenTree::Ident(id) => {
                scratch.clear();
                let _ = write!(scratch, "{id}");
                h.write_str(scratch);
            }
            proc_macro2::TokenTree::Punct(p) => {
                h.write_u64(p.as_char() as u64);
                h.write_u64(p.spacing() as u64);
            }
            proc_macro2::TokenTree::Literal(l) => {
                scratch.clear();
                let _ = write!(scratch, "{l}");
                h.write_str(scratch);
            }
        }
    }
}

fn hash_tokens_of<T: ToTokens>(
    h: &mut crate::hash::FastHasher,
    t: &T,
    scratch: &mut String,
) {
    hash_token_stream(h, t.to_token_stream(), scratch);
}

fn hash_tokens_idents_of<T: ToTokens>(
    h: &mut crate::hash::FastHasher,
    t: &T,
    scratch: &mut String,
    idents: &mut FastSet<String>,
) {
    let ts = t.to_token_stream();
    collect_idents(ts.clone(), idents);
    hash_token_stream(h, ts, scratch);
}

/// Module source hash + identifier set for the patch
/// cache, exact under lazy bodies: fn bodies contribute
/// their recorded body hash and body identifiers instead
/// of the blank header block, so a header-only model
/// keys identically to the full model (when bodies are
/// registered; unregistered bodies hash their tokens).
fn hash_item_source(
    h: &mut crate::hash::FastHasher,
    item: &syn::Item,
    model: &Model,
    scratch: &mut String,
    idents: &mut FastSet<String>,
) {
    fn body(
        h: &mut crate::hash::FastHasher,
        sig: &syn::Signature,
        block: &syn::Block,
        model: &Model,
        scratch: &mut String,
        idents: &mut FastSet<String>,
    ) {
        let pos = sig.ident.span().start();
        match model
            .bodies
            .get(&(sig.ident.to_string(), pos.line, pos.column))
        {
            Some(entries) => {
                let mut hashes: Vec<u64> =
                    entries.iter().map(|e| e.info.hash).collect();
                hashes.sort_unstable();
                hashes.dedup();
                for hash in hashes {
                    h.write_u64(hash);
                }
                for e in entries {
                    idents.extend(e.info.idents.iter().cloned());
                }
            }
            None => hash_tokens_idents_of(h, block, scratch, idents),
        }
    }
    match item {
        syn::Item::Fn(f) => {
            for a in &f.attrs {
                hash_tokens_idents_of(h, a, scratch, idents);
            }
            hash_tokens_idents_of(h, &f.vis, scratch, idents);
            hash_tokens_idents_of(h, &f.sig, scratch, idents);
            body(h, &f.sig, &f.block, model, scratch, idents);
        }
        syn::Item::Impl(imp) => {
            for a in &imp.attrs {
                hash_tokens_idents_of(h, a, scratch, idents);
            }
            hash_tokens_idents_of(h, &imp.generics, scratch, idents);
            if let Some((bang, trait_path, _)) = &imp.trait_ {
                h.write_u64(bang.is_some() as u64);
                hash_tokens_idents_of(h, trait_path, scratch, idents);
            }
            hash_tokens_idents_of(h, &imp.self_ty, scratch, idents);
            for ii in &imp.items {
                match ii {
                    syn::ImplItem::Fn(f) => {
                        for a in &f.attrs {
                            hash_tokens_idents_of(h, a, scratch, idents);
                        }
                        hash_tokens_idents_of(h, &f.vis, scratch, idents);
                        hash_tokens_idents_of(h, &f.sig, scratch, idents);
                        body(h, &f.sig, &f.block, model, scratch, idents);
                    }
                    other => hash_tokens_idents_of(h, other, scratch, idents),
                }
            }
        }
        syn::Item::Trait(tr) => {
            for a in &tr.attrs {
                hash_tokens_idents_of(h, a, scratch, idents);
            }
            hash_tokens_idents_of(h, &tr.vis, scratch, idents);
            idents.insert(tr.ident.to_string());
            h.write_str(&tr.ident.to_string());
            hash_tokens_idents_of(h, &tr.generics, scratch, idents);
            for ti in &tr.items {
                match ti {
                    syn::TraitItem::Fn(f) => {
                        for a in &f.attrs {
                            hash_tokens_idents_of(h, a, scratch, idents);
                        }
                        hash_tokens_idents_of(h, &f.sig, scratch, idents);
                        match &f.default {
                            Some(b) => body(h, &f.sig, b, model, scratch, idents),
                            None => h.write_u64(0),
                        }
                    }
                    other => hash_tokens_idents_of(h, other, scratch, idents),
                }
            }
        }
        syn::Item::Mod(m) => match &m.content {
            Some((_, items)) => {
                for a in &m.attrs {
                    hash_tokens_idents_of(h, a, scratch, idents);
                }
                hash_tokens_idents_of(h, &m.vis, scratch, idents);
                idents.insert(m.ident.to_string());
                h.write_str(&m.ident.to_string());
                for it in items {
                    hash_item_source(h, it, model, scratch, idents);
                }
            }
            None => hash_tokens_idents_of(h, item, scratch, idents),
        },
        other => hash_tokens_idents_of(h, other, scratch, idents),
    }
}

/// Whether patch_cl_impl / patch_plain_impl /
/// patch_pure_impl replaces this method's body in the
/// stub, so the body cannot affect stub text.
fn body_replaced_in_stub(
    item: &syn::Item,
    imp: &syn::ItemImpl,
    f: &syn::ImplItemFn,
    model: &Model,
    cg: &codegen::CodegenOutput,
) -> bool {
    let tname = match &*imp.self_ty {
        syn::Type::Path(tp) => match tp.path.segments.last() {
            Some(seg) => seg.ident.to_string(),
            None => return false,
        },
        _ => return false,
    };
    let mname = f.sig.ident.to_string();
    if item_has_attr(item, "cl_impl") {
        if std::env::var_os("RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS").is_some() {
            return false;
        }
        let Some(comp) = model.components.get(&tname) else {
            return false;
        };
        if comp.is_generic
            && !model
                .instantiations
                .iter()
                .any(|i| i.comp_name == comp.name)
        {
            return false;
        }
        if action_has_fallback(model, cg, comp, &mname) {
            // Body retained as rustc fallback; it affects
            // stub text.
            return false;
        }
        return comp.actions.iter().any(|a| {
            a.name == mname
                && !matches!(a.kind, ActionKind::Latency | ActionKind::Probe)
        });
    }
    if item_has_attr(item, "cl_pure") {
        if std::env::var_os("RATCHET_FRONTEND_SKIP_HELPERS").is_some() {
            return false;
        }
        if f.sig.constness.is_some()
            || !f.sig.generics.params.is_empty()
            || f.sig
                .inputs
                .iter()
                .any(|i| matches!(i, syn::FnArg::Receiver(_)))
        {
            return false;
        }
        // patch_pure_impl also requires every arg pattern to
        // be a plain ident.
        if !f.sig.inputs.iter().all(|i| match i {
            syn::FnArg::Typed(pt) => matches!(&*pt.pat, syn::Pat::Ident(_)),
            syn::FnArg::Receiver(_) => false,
        }) {
            return false;
        }
        let wname = format!("__cl_helper_impl_{tname}_{}_{}", mname, f.sig.inputs.len());
        return cg.compiled_helpers.contains_key(&wname);
    }
    if imp.trait_.is_some() || model.components.contains_key(&tname) {
        return false;
    }
    // patch_plain_impl conditions.
    if model
        .structs
        .get(&tname)
        .map(|s| s.is_generic)
        .unwrap_or(false)
    {
        return false;
    }
    if f.sig.constness.is_some()
        || f.sig.asyncness.is_some()
        || f.sig.unsafety.is_some()
        || !f.sig.generics.params.is_empty()
    {
        return false;
    }
    if !model
        .plain_methods
        .contains_key(&(tname.clone(), mname.clone()))
    {
        return false;
    }
    if cg
        .fallback_plain_methods
        .contains(&format!("{tname}::{mname}"))
    {
        return false;
    }
    // patch_plain_impl requires plain-ident arg patterns,
    // and a return type it can name for non-unit methods.
    if !f.sig.inputs.iter().all(|i| match i {
        syn::FnArg::Typed(pt) => matches!(&*pt.pat, syn::Pat::Ident(_)),
        syn::FnArg::Receiver(_) => true,
    }) {
        return false;
    }
    let pm = &model.plain_methods[&(tname, mname)];
    pm.ret.is_unit() || matches!(f.sig.output, syn::ReturnType::Type(_, _))
}

fn hash_item_for_stub(
    h: &mut crate::hash::FastHasher,
    path: &[String],
    item: &syn::Item,
    model: &Model,
    cg: &codegen::CodegenOutput,
    scratch: &mut String,
) {
    for seg in path {
        h.write_str(seg);
    }
    h.write_u64(0x9e37);
    // With lazy bodies, fn bodies in items are blank;
    // hash the recorded body hash instead of the blank
    // block wherever the body is not replaced in the stub.
    let body_hash = |h: &mut crate::hash::FastHasher,
                     sig: &syn::Signature,
                     block: &syn::Block,
                     scratch: &mut String| {
        let pos = sig.ident.span().start();
        match model
            .body_hashes
            .get(&(sig.ident.to_string(), pos.line, pos.column))
        {
            Some(entries) => {
                // Hash all candidates: conservative when a
                // name+position is shared across containers.
                let mut hashes: Vec<u64> = entries.iter().map(|(_, hash)| *hash).collect();
                hashes.sort_unstable();
                for hash in hashes {
                    h.write_u64(hash);
                }
            }
            None => hash_tokens_of(h, block, scratch),
        }
    };
    match item {
        syn::Item::Impl(imp) => {
            for a in &imp.attrs {
                hash_tokens_of(h, a, scratch);
            }
            hash_tokens_of(h, &imp.generics, scratch);
            if let Some((bang, trait_path, _)) = &imp.trait_ {
                h.write_u64(bang.is_some() as u64);
                hash_tokens_of(h, trait_path, scratch);
            }
            hash_tokens_of(h, &imp.self_ty, scratch);
            for ii in &imp.items {
                match ii {
                    syn::ImplItem::Fn(f) => {
                        for a in &f.attrs {
                            hash_tokens_of(h, a, scratch);
                        }
                        hash_tokens_of(h, &f.vis, scratch);
                        hash_tokens_of(h, &f.sig, scratch);
                        if body_replaced_in_stub(item, imp, f, model, cg)
                            && !model.pure_paths.contains(path)
                        {
                            h.write_u64(0xb0d1);
                        } else {
                            body_hash(h, &f.sig, &f.block, scratch);
                        }
                    }
                    other => hash_tokens_of(h, other, scratch),
                }
            }
        }
        syn::Item::Fn(f) => {
            for a in &f.attrs {
                hash_tokens_of(h, a, scratch);
            }
            hash_tokens_of(h, &f.vis, scratch);
            hash_tokens_of(h, &f.sig, scratch);
            body_hash(h, &f.sig, &f.block, scratch);
        }
        syn::Item::Trait(t) => {
            for a in &t.attrs {
                hash_tokens_of(h, a, scratch);
            }
            hash_tokens_of(h, &t.vis, scratch);
            h.write_str(&t.ident.to_string());
            hash_tokens_of(h, &t.generics, scratch);
            for ti in &t.items {
                match ti {
                    syn::TraitItem::Fn(f) => {
                        for a in &f.attrs {
                            hash_tokens_of(h, a, scratch);
                        }
                        hash_tokens_of(h, &f.sig, scratch);
                        match &f.default {
                            Some(b) => body_hash(h, &f.sig, b, scratch),
                            None => h.write_u64(0),
                        }
                    }
                    other => hash_tokens_of(h, other, scratch),
                }
            }
        }
        syn::Item::Mod(m) => {
            // Inline mods are normally recursed into
            // module_items; an unrecursed mod item here may
            // contain blanked bodies, so hash its structure
            // plus every recorded body hash in its span is
            // not available: fall back to full token hash
            // plus source-hash sensitivity via item count
            // is unsafe. Instead hash tokens and mark with
            // a volatile component when lazy.
            // Inline mods are recursed into module_items
            // by collect, so a Mod item here has no content
            // (or is cfg-test/unresolved); token hash is
            // exact either way.
            let _ = m;
            hash_tokens_of(h, item, scratch);
        }
        other => hash_tokens_of(h, other, scratch),
    }
}

fn stub_signature(
    model: &Model,
    layouts: &LayoutPlan,
    cg: &codegen::CodegenOutput,
    cg_json: &str,
    cached: Option<&StubRecord>,
) -> (u64, u64, Vec<(u64, String, usize, u64)>) {
    let timing = std::env::var_os("RATCHET_FRONTEND_TIMING").is_some();
    let t_sig = Instant::now();
    let mut h = crate::hash::FastHasher::new();
    h.write_u64(STUB_SIGNATURE_VERSION);
    // Header text is part of every generated crate; hashing
    // it makes allow-list/header edits invalidate the stub
    // instead of silently keeping the old render.
    h.write_u64(crate::hash::fast_hash(
        stub_header(has_plain_methods(model)).as_bytes(),
    ));
    h.write_u64(SPLIT_RENDER_CACHE_VERSION);
    h.write_u64(SPLIT_CHUNK_TARGET as u64);
    h.write_u64(model_shape_hash(model));
    for f in &layouts.fields {
        h.write_str(&f.name);
        h.write_str(&f.expr);
    }
    h.write_bytes(cg_json.as_bytes());
    let mut pure: Vec<&Vec<String>> = model.pure_paths.iter().collect();
    pure.sort();
    for p in pure {
        for seg in p {
            h.write_str(seg);
        }
        h.write_u64(0x7075);
    }
    for var in [
        "RATCHET_FRONTEND_SKIP_HELPERS",
        "RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS",
        "RATCHET_FRONTEND_TRACE_HELPERS",
        "RATCHET_FRONTEND_NO_DECL_CHUNK",
    ] {
        h.write_u64(std::env::var_os(var).is_some() as u64);
    }
    let prefix = h.finish();
    if timing {
        eprintln!("timing stub signature prefix: {:.3}s", t_sig.elapsed().as_secs_f64());
    }
    // Per-file-segment contributions, cached in the stub
    // record under the same prefix: blanking decisions
    // depend only on prefix inputs plus the item itself,
    // so an unchanged file under an unchanged prefix
    // contributes identically.
    let cache: std::collections::HashMap<(u64, &str, usize), u64> = match cached {
        Some(r) if r.prefix == prefix => r
            .files
            .iter()
            .map(|(fh, path, n, c)| ((*fh, path.as_str(), *n), *c))
            .collect(),
        _ => Default::default(),
    };
    let items = &model.module_items;
    let mut files: Vec<(u64, String, usize, u64)> = Vec::new();
    let mut scratch = String::new();
    let mut i = 0;
    while i < items.len() {
        let fid = model.item_files.get(i).copied().unwrap_or(u32::MAX);
        let mut j = i + 1;
        while j < items.len() && model.item_files.get(j).copied().unwrap_or(u32::MAX) == fid {
            j += 1;
        }
        let file_hash = model
            .source_files
            .get(fid as usize)
            .map(|(_, fh)| *fh)
            .unwrap_or(0);
        // Stub text embeds display source paths.
        if let Some((p, _)) = model.source_files.get(fid as usize) {
            h.write_str(&display_source_path(model, p));
        }
        let first_path = items[i].0.join("::");
        let count = j - i;
        let contrib = match cache.get(&(file_hash, first_path.as_str(), count)) {
            Some(c) => *c,
            None => {
                let mut ch = crate::hash::FastHasher::new();
                for (path, item) in &items[i..j] {
                    hash_item_for_stub(&mut ch, path, item, model, cg, &mut scratch);
                }
                ch.finish()
            }
        };
        h.write_u64(contrib);
        files.push((file_hash, first_path, count, contrib));
        i = j;
    }
    (h.finish(), prefix, files)
}


/// Classify one shim/import symbol for the runtime-emit
/// inventory (docs/FRONTEND_RUNTIME_EMIT.md). Classes:
/// `pure` (frontend-computable, no layout/alloc/runtime
/// state), `layout` (needs a type's memory representation),
/// `alloc` (heap container/string semantics), `runtime`
/// (Sim/slot/caller state machine), `construction`
/// (component/const construction), `driver` (plain Rust
/// body retained for the driver tier). Returns (class, op);
/// op is the shim operation where the name carries one.
fn classify_import(name: &str) -> (&'static str, String) {
    // Suffix ops shared by the slot/batch/caller families.
    fn suffix_op(rest: &str, ops: &[&str]) -> String {
        let mut best: Option<&str> = None;
        for op in ops {
            if rest == *op || rest.ends_with(&format!("_{op}")) {
                if best.map(|b| op.len() > b.len()).unwrap_or(true) {
                    best = Some(op);
                }
            }
        }
        best.unwrap_or("other").to_string()
    }
    fn prefix_op(rest: &str, ops: &[&str]) -> String {
        let mut best: Option<&str> = None;
        for op in ops {
            if rest == *op || rest.starts_with(&format!("{op}_")) {
                if best.map(|b| op.len() > b.len()).unwrap_or(true) {
                    best = Some(op);
                }
            }
        }
        best.unwrap_or("other").to_string()
    }
    if let Some(rest) = name.strip_prefix("__cl_helper_") {
        let _ = rest;
        return ("pure", "helper_forward".to_string());
    }
    if name.starts_with("__cl_pure_") {
        // Compiled helpers are defined cross-object and
        // never import; a __cl_pure_ import is a helper the
        // frontend did not compile (rustc fallback body).
        return ("driver", "pure_fallback".to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_enum_") {
        let op = if rest.contains("_make_") {
            "make".to_string()
        } else if rest.contains("_field_") {
            "field".to_string()
        } else {
            suffix_op(rest, &["from_tag", "tag", "disc"])
        };
        return ("layout", op);
    }
    if let Some(rest) = name.strip_prefix("__cl_opt_") {
        return (
            "layout",
            prefix_op(
                rest,
                &["is_some", "some", "none", "payload", "unwrap_or", "eq", "and", "or"],
            ),
        );
    }
    if let Some(rest) = name.strip_prefix("__cl_res_") {
        return (
            "layout",
            prefix_op(rest, &["is_ok", "ok", "err", "payload_ok", "payload_err"]),
        );
    }
    if name.starts_with("__cl_op_") {
        return ("layout", prefix_op(&name["__cl_op_".len()..], &["eq", "ne", "add", "sub", "mul", "div", "rem", "bitand", "bitor", "bitxor", "shl", "shr"]));
    }
    if let Some(rest) = name.strip_prefix("__cl_pending_") {
        return (
            "runtime",
            suffix_op(rest, &["set", "try_consume", "consume", "valid", "peek", "consumed"]),
        );
    }
    if let Some(rest) = name.strip_prefix("__cl_next_") {
        return ("runtime", suffix_op(rest, &["set", "valid", "peek", "take"]));
    }
    if let Some(rest) = name.strip_prefix("__cl_poison_") {
        return (
            "runtime",
            suffix_op(rest, &["uninit", "set", "get", "is_init"]),
        );
    }
    if let Some(rest) = name.strip_prefix("__cl_batch_") {
        return (
            "runtime",
            suffix_op(rest, &["new", "push", "len", "entry", "clear", "drain"]),
        );
    }
    if let Some(rest) = name.strip_prefix("__cl_caller_") {
        if let Some(u) = rest.strip_prefix("unbound_") {
            let _ = u;
            return ("runtime", "unbound".to_string());
        }
        return ("runtime", suffix_op(rest, &["try_call", "call", "rdy"]));
    }
    if let Some(rest) = name.strip_prefix("__cl_latcaller_") {
        return (
            "runtime",
            suffix_op(rest, &["rdy", "call", "resp_valid", "resp"]),
        );
    }
    if name.starts_with("__cl_bind_") || name == "__cl_host_bind" {
        return ("runtime", "bind".to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_host_") {
        return ("host", rest.to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_sim_") {
        return (
            "runtime",
            prefix_op(rest, &["add_named", "declare_external", "elaborate", "trace_finish"]),
        );
    }
    if name.starts_with("ratchet_") {
        return ("runtime", name["ratchet_".len()..].to_string());
    }
    if name.starts_with("__cl_const_") {
        return ("construction", "const".to_string());
    }
    if name.starts_with("__cl_cl_new_") {
        return ("construction", "cl_new".to_string());
    }
    if name.starts_with("__cl_plaincall_") {
        return ("driver", "plaincall".to_string());
    }
    if matches!(name, "__cl_alloc" | "__cl_realloc" | "__cl_free") {
        return ("host", name["__cl_".len()..].to_string());
    }
    if name.starts_with("__cl_format_") {
        return ("alloc", "format".to_string());
    }
    if name.starts_with("__cl_clone_") {
        return ("alloc", "clone".to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_vecdeque_") {
        return (
            "alloc",
            prefix_op(rest, &["new", "push_back", "push_front", "len", "clear", "pop_front", "front"]),
        );
    }
    if let Some(rest) = name.strip_prefix("__cl_vec_") {
        // __cl_vec_new_<key> / push / remove / as_slice forms
        // carry the op first; __cl_vec_<key>_len|data|clear
        // carry it last.
        let pre = prefix_op(rest, &["new", "push", "remove", "as_mut_slice", "as_slice"]);
        if pre != "other" {
            return ("alloc", pre);
        }
        return ("alloc", suffix_op(rest, &["len", "data", "clear"]));
    }
    if let Some(rest) = name.strip_prefix("__cl_hashmap_") {
        return (
            "alloc",
            prefix_op(
                rest,
                &[
                    "new",
                    "get_mut",
                    "get",
                    "contains_key",
                    "len",
                    "remove",
                    "insert",
                    "clear",
                    "entry_or_insert_with",
                ],
            ),
        );
    }
    if name.starts_with("__cl_box_") {
        return ("alloc", "box_new".to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_string_") {
        return (
            "alloc",
            prefix_op(rest, &["from_str", "as_mut_str", "as_str"]),
        );
    }
    if let Some(rest) = name.strip_prefix("__cl_bits_") {
        // __cl_bits_<width>_<op> (op may carry a width tail).
        let op = rest
            .split_once('_')
            .map(|(_, o)| o)
            .unwrap_or("other")
            .to_string();
        return ("pure", op);
    }
    if name == "__cl_copy" {
        return ("pure", "copy".to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_i128_") {
        return ("pure", rest.to_string());
    }
    if let Some(rest) = name.strip_prefix("__cl_u128_") {
        return ("pure", rest.to_string());
    }
    ("driver", "other".to_string())
}

/// Descriptor-field kind from its layout key
/// (`ty.<type>.<kind>`, `ty.<type>.f.<field>.off`,
/// `ty.<type>.v.<variant>.tag`, `ty.<tuple>.f<i>.<kind>`).
fn layout_field_kind(key: &str) -> String {
    if key.contains(".f.") && key.ends_with(".off") {
        return "field_off".to_string();
    }
    if key.contains(".v.") && key.ends_with(".tag") {
        return "variant_tag".to_string();
    }
    let last = key.rsplit('.').next().unwrap_or("");
    let prev = key
        .rsplit('.')
        .nth(1)
        .unwrap_or("");
    if prev.len() > 1
        && prev.starts_with('f')
        && prev[1..].chars().all(|c| c.is_ascii_digit())
    {
        return format!("tuple_field_{last}");
    }
    last.to_string()
}

/// Value of a descriptor expr the frontend already knows
/// without rustc (integer literals: tags, array/batch
/// lengths, Bits widths, scalar sizes). `None` means the
/// expr is rustc-derived (`size_of!`/`offset_of!`/…) or a
/// const-generic parameter name.
fn layout_known_value(expr: &str) -> Option<u64> {
    expr.strip_suffix("usize")?.parse::<u64>().ok()
}

/// Runtime-ABI sidecar block (docs/FRONTEND_RUNTIME_EMIT.md):
/// the layout/const/type facts later batches need to emit
/// the runtime without rustc, exported from the model the
/// frontend already built. Additive to the wasm sidecar;
/// the native emit can reuse this builder unchanged.
fn runtime_abi_sidecar(
    model: &Model,
    layouts: &LayoutPlan,
    cg: &codegen::CodegenOutput,
) -> serde_json::Value {
    // Const shim symbols, mirroring wrappers_source: a
    // const gets a __cl_const_<name> shim unless it is a
    // scalar with a frontend-known value.
    let mut const_shims: std::collections::BTreeSet<String> = Default::default();
    {
        let mut seen: FastSet<String> = FastSet::default();
        for (name, _item) in &model.const_items {
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(cd) = model.consts.get(name) {
                if !(cd.ty.is_scalar() && cd.value_known)
                    && !cg.const_compiled.contains(name)
                {
                    const_shims.insert(format!(
                        "__cl_const_{}",
                        crate::layouts::sanitize(name)
                    ));
                }
            }
        }
    }
    let mut layout_fields: Vec<serde_json::Value> = vec![serde_json::Value::Null; layouts.fields.len()];
    for (key, idx) in &layouts.index {
        if let Some(f) = layouts.fields.get(*idx) {
            layout_fields[*idx] = serde_json::json!({
                "index": idx,
                "key": key,
                "kind": layout_field_kind(key),
                "expr": f.expr,
                // Batch 4c: migrated fields are known at
                // their canonical value; others only when
                // the expr is a literal.
                "known_value": if f.migrated {
                    f.canonical_value
                } else {
                    layout_known_value(&f.expr)
                },
                // Batch 3: frontend-computed canonical value
                // (null when the type is uncovered) and
                // whether the descriptor expr is that value
                // as a frontend literal (migrated class).
                "canonical_value": f.canonical_value,
                "migrated": f.migrated,
            });
        }
    }
    let types: Vec<serde_json::Value> = layouts
        .types
        .iter()
        .map(|(key, ty)| {
            // Batch 3 per-type transition flag: "canonical"
            // types have frontend-literal descriptor values,
            // "rustc" types are computed canonically but
            // keep rustc descriptor exprs until their family
            // migrates, "uncovered" types have no canonical
            // layout yet (reason exported).
            let canonical = layouts.canonical.get(key);
            serde_json::json!({
                "key": key,
                "ty": serde_json::to_value(ty).unwrap_or(serde_json::Value::Null),
                "rust_type": rust_type(ty, &model.structs),
                "size_index": layouts.get(&format!("ty.{key}.size")),
                "align_index": layouts.get(&format!("ty.{key}.align")),
                "layout_source": match canonical {
                    Some(l) if l.migrated => "canonical",
                    Some(_) => "rustc",
                    None => "uncovered",
                },
                "canonical": canonical.map(|l| serde_json::json!({
                    "size": l.size,
                    "align": l.align,
                    "migrated": l.migrated,
                    "field_offsets": l.field_offsets.iter()
                        .map(|(n, o)| serde_json::json!([n, o]))
                        .collect::<Vec<_>>(),
                    "variants": l.variants.iter().map(|v| serde_json::json!({
                        "name": v.name,
                        "tag": v.tag,
                        "payload_off": v.payload_off,
                        "field_offsets": v.field_offsets,
                    })).collect::<Vec<_>>(),
                })),
                "uncovered_reason": layouts.uncovered.get(key),
            })
        })
        .collect();
    let layout_summary = serde_json::json!({
        "types": layouts.types.len(),
        "canonical_covered": layouts.canonical.len(),
        "uncovered": layouts.uncovered.len(),
        "migrated_types": layouts.canonical.values().filter(|l| l.migrated).count(),
        "rustc_types": layouts.canonical.values().filter(|l| !l.migrated).count(),
        "descriptor_fields": layouts.fields.len(),
        "known_values": layouts.fields.iter()
            .filter(|f| (f.migrated && f.canonical_value.is_some())
                || layout_known_value(&f.expr).is_some()).count(),
        "canonical_values": layouts.fields.iter()
            .filter(|f| f.canonical_value.is_some()).count(),
        "migrated_fields": layouts.fields.iter().filter(|f| f.migrated).count(),
    });
    let enums: Vec<serde_json::Value> = model
        .enums
        .values()
        .map(|ed| {
            serde_json::json!({
                "name": ed.name,
                "rust_path": ed.rust_path,
                "is_generic": ed.is_generic,
                "type_params": ed.type_params,
                "variants": ed.variants.iter().enumerate().map(|(i, v)| {
                    serde_json::json!({
                        "name": v,
                        // Canonical tag = discriminant bits
                        // (batch 4b); index when unknown.
                        "tag": ed.discriminants.get(i)
                            .and_then(|d| *d)
                            .map(|d| d as i32 as u32 as u64)
                            .unwrap_or(i as u64),
                        "named": ed.variant_named.get(v).copied().unwrap_or(false),
                        "field_names": ed.variant_field_names.get(v).cloned().unwrap_or_default(),
                        "fields": ed.variant_fields.get(v).map(|fs| {
                            fs.iter().map(|t| serde_json::to_value(t).unwrap_or(serde_json::Value::Null)).collect::<Vec<_>>()
                        }).unwrap_or_default(),
                    })
                }).collect::<Vec<_>>(),
            })
        })
        .collect();
    let structs: Vec<serde_json::Value> = model
        .structs
        .values()
        .map(|sd| {
            serde_json::json!({
                "name": sd.name,
                "rust_path": sd.rust_path,
                "is_component": sd.is_component,
                "is_generic": sd.is_generic,
                "type_params": sd.type_params,
                "const_params": sd.const_params,
                "fields": sd.fields.iter().map(|f| {
                    serde_json::json!({
                        "name": f.name,
                        "class": format!("{:?}", f.class),
                        "ty": serde_json::to_value(&f.ty).unwrap_or(serde_json::Value::Null),
                        "ty_key": f.ty.key(),
                    })
                }).collect::<Vec<_>>(),
            })
        })
        .collect();
    // model.consts keys are the shim-relevant identity:
    // duplicate bare names that differ get module-qualified
    // keys (`cl::types::TRANSLATE_REQ_EMPTY`), and the shim
    // symbol sanitizes that key, not the bare name.
    let consts: Vec<serde_json::Value> = model
        .consts
        .iter()
        .map(|(name, cd)| {
            let shim = format!("__cl_const_{}", crate::layouts::sanitize(name));
            serde_json::json!({
                "name": name,
                "path": model.const_paths.get(name),
                "ty": serde_json::to_value(&cd.ty).unwrap_or(serde_json::Value::Null),
                "rust_type": rust_type(&cd.ty, &model.structs),
                // i128 does not fit JSON numbers exactly.
                "value": cd.value.to_string(),
                "value_known": cd.value_known,
                "shim": if const_shims.contains(&shim) { Some(shim) } else { None },
                "compiled": cg.const_compiled.contains(name),
                "fallback": cg.const_fallbacks.get(name),
            })
        })
        .collect();
    // Batch 5b: per-action derived summary + guard +
    // derived-rdy compilation status, the input the arena
    // binding table / Sim emission will consume.
    let slot_json = |v: &[ratchet_derive::SummarySlotRef]| -> Vec<serde_json::Value> {
        v.iter()
            .map(|r| {
                let elem = match r.elem {
                    ratchet_derive::SummaryElem::Whole => serde_json::json!("whole"),
                    ratchet_derive::SummaryElem::Index(i) => serde_json::json!({"index": i}),
                    ratchet_derive::SummaryElem::Family => serde_json::json!("family"),
                };
                serde_json::json!({"field": r.field, "elem": elem})
            })
            .collect()
    };
    let summary_json = |sm: &ratchet_derive::DerivedSummary| -> serde_json::Value {
        serde_json::json!({
            "valid_tests": slot_json(&sm.valid_tests),
            "peeks": slot_json(&sm.peeks),
            "consumed_tests": slot_json(&sm.consumed_tests),
            "control_tests": slot_json(&sm.control_tests),
            "batch_pushes": slot_json(&sm.batch_pushes),
            "batch_checks": sm.batch_checks.iter().map(|b| {
                let elem = match b.elem {
                    ratchet_derive::SummaryElem::Whole => serde_json::json!("whole"),
                    ratchet_derive::SummaryElem::Index(i) => serde_json::json!({"index": i}),
                    ratchet_derive::SummaryElem::Family => serde_json::json!("family"),
                };
                serde_json::json!({
                    "field": b.field, "elem": elem,
                    "initial": b.initial, "segment_max": b.segment_max,
                })
            }).collect::<Vec<_>>(),
            "set_writes": slot_json(&sm.set_writes),
            "consume_writes": slot_json(&sm.consume_writes),
            "payload_writes": slot_json(&sm.payload_writes),
            "takes": slot_json(&sm.takes),
            "gets": slot_json(&sm.gets),
            "field_reads": sm.field_reads,
            "const_reads": sm.const_reads,
            "field_writes": sm.field_writes,
            "helper_mut": sm.helper_mut,
            "helper_ref": sm.helper_ref,
            "helper_calls": sm.helper_calls.iter().map(|h| {
                let elem = match h.elem {
                    ratchet_derive::SummaryElem::Whole => serde_json::json!("whole"),
                    ratchet_derive::SummaryElem::Index(i) => serde_json::json!({"index": i}),
                    ratchet_derive::SummaryElem::Family => serde_json::json!("family"),
                };
                serde_json::json!({
                    "field": h.field, "elem": elem, "descriptor": h.descriptor,
                })
            }).collect::<Vec<_>>(),
            "calls": sm.calls.iter().map(|c| {
                let elem = match c.elem {
                    ratchet_derive::SummaryElem::Whole => serde_json::json!("whole"),
                    ratchet_derive::SummaryElem::Index(i) => serde_json::json!({"index": i}),
                    ratchet_derive::SummaryElem::Family => serde_json::json!("family"),
                };
                serde_json::json!({
                    "caller_field": c.caller_field, "elem": elem, "form": c.form,
                })
            }).collect::<Vec<_>>(),
            "consume_before_set": slot_json(&sm.consume_before_set),
            "ghost_updates": sm.ghost_updates,
            "probe_updates": sm.probe_updates,
        })
    };
    let mut actions: Vec<serde_json::Value> = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        for a in &comp.actions {
            let key = format!("{}::{}", comp.name, a.name);
            actions.push(serde_json::json!({
                "comp": comp.name,
                "name": a.name,
                "kind": format!("{:?}", a.kind).to_lowercase(),
                "args": a.args.iter().map(|(n, t)| {
                    serde_json::json!({"name": n, "ty_key": t.key()})
                }).collect::<Vec<_>>(),
                "ret_key": a.ret.key(),
                "guard": a.guard.as_ref().map(|g| {
                    quote::ToTokens::to_token_stream(g).to_string()
                }),
                "vis": a.callee_vis,
                "family": a.family,
                "latency": a.latency.as_ref().map(|(c, v)| {
                    serde_json::json!({"cycles": c, "variant": v})
                }),
                "summary": summary_json(&a.summary),
                "guard_summary": summary_json(&a.guard_summary),
                "summary_error": a.summary_error,
                "rdy_symbol": if a.kind == crate::model::ActionKind::Callee {
                    Some(format!("__cl_{}___cl_rdy_{}", comp.name, a.name))
                } else {
                    None
                },
                "rdy_compiled": cg.rdy_compiled.contains(&key),
                "rdy_fallback": cg.rdy_fallbacks.get(&key),
                "tramp_symbol": if a.kind == crate::model::ActionKind::Callee {
                    Some(format!("__cl_tramp_{}_{}", comp.name, a.name))
                } else {
                    None
                },
                "rdytramp_symbol": if a.kind == crate::model::ActionKind::Callee {
                    Some(format!("__cl_rdytramp_{}_{}", comp.name, a.name))
                } else {
                    None
                },
                "tramp_compiled": cg.tramp_compiled.contains(&key),
                "tramp_fallback": cg.tramp_fallbacks.get(&key),
                "exec_tramp_symbol": if matches!(a.kind, crate::model::ActionKind::Once | crate::model::ActionKind::Commit) {
                    Some(format!("__cl_exectramp_{}_{}", comp.name, a.name))
                } else {
                    None
                },
                "exec_compiled": cg.exec_compiled.contains(&key),
                "exec_fallback": cg.exec_fallbacks.get(&key),
            }));
        }
    }
    // Batch 5b/5c: structured registration metadata per
    // component (field table, caller fields, probes, hooks,
    // synth, interfaces) + interface contracts — the input
    // arena binding / Sim registration emission consumes.
    // Field entries merge the registration record with the
    // substituted field type key and canonical offset.
    let contracts_by_iface: std::collections::BTreeMap<
        String,
        Vec<ratchet_derive::ContractRegistration>,
    > = model
        .interface_traits
        .iter()
        .filter_map(|tr| {
            ratchet_derive::derive_interface_contracts(tr)
                .ok()
                .map(|cs| (tr.ident.to_string(), cs))
        })
        .collect();
    let contract_json = |c: &ratchet_derive::ContractRegistration| {
        serde_json::json!({
            "interface": c.interface,
            "method": c.method,
            "bound": c.bound.iter()
                .map(|(k, v)| serde_json::json!([k, v]))
                .collect::<Vec<_>>(),
        })
    };
    let contracts: Vec<serde_json::Value> = contracts_by_iface
        .values()
        .flat_map(|cs| cs.iter().map(&contract_json))
        .collect();
    // cl_impl-side `implements = ..` registrations, by
    // component name (the component-attr form is in the
    // registration record itself).
    let mut impl_implements: std::collections::BTreeMap<String, Vec<String>> =
        Default::default();
    for imp in &model.cl_impls {
        let comp_name = match &*imp.self_ty {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => continue,
        };
        for a in &imp.attrs {
            if a.path()
                .segments
                .last()
                .map(|s| s.ident == "cl_impl")
                .unwrap_or(false)
            {
                if let syn::Meta::List(l) = &a.meta {
                    let toks = l.tokens.to_string();
                    if let Some(rest) = toks.split("implements =").nth(1) {
                        impl_implements
                            .entry(comp_name.clone())
                            .or_default()
                            .push(rest.trim().to_string());
                    }
                }
            }
        }
    }
    let hook_json = |v: &[ratchet_derive::HookOp]| -> Vec<serde_json::Value> {
        v.iter()
            .map(|h| {
                serde_json::json!({
                    "op": h.op, "field": h.field, "shape": h.shape,
                    "paired": h.paired,
                    "default": h.default.as_ref()
                        .map(|d| d.to_token_stream().to_string()),
                })
            })
            .collect()
    };
    let mut components: Vec<serde_json::Value> = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        let reg = comp.registration.as_ref();
        let canon = layouts.canonical.get(&format!("s_{}", comp.name));
        let fields: Vec<serde_json::Value> = comp
            .fields
            .iter()
            .map(|f| {
                let rf = reg.and_then(|r| r.fields.iter().find(|x| x.name == f.name));
                serde_json::json!({
                    "name": f.name,
                    "class": rf.map(|x| x.class.clone()),
                    "vis": rf.and_then(|x| x.vis.clone()),
                    "shape": rf.map(|x| x.shape.clone()),
                    "paired_state": rf.and_then(|x| x.paired_state.clone()),
                    "batch": rf.map(|x| x.batch),
                    "ty_key": f.ty.key(),
                    "offset": canon.and_then(|c| {
                        c.field_offsets.iter()
                            .find(|(n, _)| n == &f.name)
                            .map(|(_, o)| *o)
                    }),
                    "default": rf.and_then(|x| x.default.as_ref())
                        .map(|d| d.to_token_stream().to_string()),
                    "uninit": rf.map(|x| x.uninit),
                    "const_cfg": rf.map(|x| x.const_cfg),
                    "caller_kind": rf.and_then(|x| x.caller_kind.clone()),
                    "trace": rf.map(|x| x.trace),
                    "handle_types": rf.map(|x| x.handle_types.clone()),
                })
            })
            .collect();
        let implements: Vec<String> = reg.map(|r| r.implements.clone()).unwrap_or_default();
        let impl_impl: Vec<String> = impl_implements
            .get(&comp.name)
            .cloned()
            .unwrap_or_default();
        let iface_contracts: Vec<serde_json::Value> = implements
            .iter()
            .chain(impl_impl.iter())
            .flat_map(|t| {
                let head = t
                    .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .find(|s| !s.is_empty())
                    .unwrap_or("")
                    .to_string();
                contracts_by_iface
                    .get(&head)
                    .map(|cs| cs.iter().map(&contract_json).collect::<Vec<_>>())
                    .unwrap_or_default()
            })
            .collect();
        components.push(serde_json::json!({
            "name": comp.name,
            "rust_name": comp.rust_name,
            "synth": reg.map(|r| r.synth.clone()),
            "registration_error": comp.registration_error,
            "fields": fields,
            "caller_fields": reg.map(|r| r.caller_fields.clone()),
            "probes": reg.map(|r| r.probes.iter().map(|pr| {
                serde_json::json!({
                    "name": pr.name, "layer": pr.layer, "rw": pr.rw,
                    "expr": pr.expr.as_ref()
                        .map(|e| e.to_token_stream().to_string()),
                    "target": pr.target,
                    "target_field": pr.target_field,
                    "target_index": pr.target_index,
                    "target_kind": pr.target_kind,
                    "apply_at_end": pr.apply_at_end,
                    "inner_ty": pr.inner_ty,
                    "state": pr.state,
                    "default": pr.default.as_ref()
                        .map(|e| e.to_token_stream().to_string()),
                })
            }).collect::<Vec<_>>()),
            "reset": reg.map(|r| hook_json(&r.reset)),
            "auto_commit": reg.map(|r| hook_json(&r.auto_commit)),
            "clear": reg.map(|r| hook_json(&r.clear)),
            "plain_fields": reg.map(|r| r.plain_fields.clone()),
            "latencies": comp.actions.iter()
                .filter(|a| a.kind == crate::model::ActionKind::Latency)
                .map(|a| {
                    let (cycles, variant) = a.latency.clone().unwrap_or_default();
                    serde_json::json!({
                        "name": a.name, "cycles": cycles, "variant": variant,
                        "state_field": format!("__latency_{}", a.name),
                        "ret_key": a.ret.key(),
                    })
                })
                .collect::<Vec<_>>(),
            "implements": implements,
            "impl_implements": impl_impl,
            "contracts": iface_contracts,
        }));
    }
    let registration_summary = serde_json::json!({
        "components": components.len(),
        "registration_errors": components.iter()
            .filter(|c| !c["registration_error"].is_null()).count(),
        "caller_fields": components.iter()
            .map(|c| c["caller_fields"].as_array().map(|a| a.len()).unwrap_or(0))
            .sum::<usize>(),
        "probes": components.iter()
            .map(|c| c["probes"].as_array().map(|a| a.len()).unwrap_or(0))
            .sum::<usize>(),
        "latencies": components.iter()
            .map(|c| c["latencies"].as_array().map(|a| a.len()).unwrap_or(0))
            .sum::<usize>(),
        "contracts": contracts.len(),
    });
    let construction_summary = serde_json::json!({
        "const_compiled": cg.const_compiled.len(),
        "const_fallbacks": cg.const_fallbacks,
        "cl_new_compiled": cg.cl_new_compiled.len(),
        "cl_new_fallbacks": cg.cl_new_fallbacks,
        "plaincall_compiled": cg.plaincall_compiled.len(),
        "plaincall_fallbacks": cg.plaincall_fallbacks,
    });
    let action_summary = serde_json::json!({
        "actions": actions.len(),
        "callees": actions.iter().filter(|a| a["kind"] == "callee").count(),
        "summary_errors": actions.iter().filter(|a| !a["summary_error"].is_null()).count(),
        "rdy_compiled": cg.rdy_compiled.len(),
        "rdy_fallbacks": cg.rdy_fallbacks.len(),
        "tramp_compiled": cg.tramp_compiled.len(),
        "tramp_fallbacks": cg.tramp_fallbacks.len(),
        "exec_compiled": cg.exec_compiled.len(),
        "exec_fallbacks": cg.exec_fallbacks.len(),
        "hook_compiled": cg.hook_compiled.len(),
        "hook_fallbacks": cg.hook_fallbacks,
    });
    // Batch 12a: full descriptor tables for the host
    // driver — the JSON form of the stub's
    // `__CL_RAW_DESC_<Comp>` statics (fields, actions
    // and methods with charged summary refs, caller
    // fields, hook ops + trampoline symbols, probes,
    // trace leaf sections, latency geometry), for every
    // component wired through the generic host imports.
    // A JS/C host driver registers, binds, elaborates
    // and ticks from these tables alone; `complete`
    // mirrors the stub descriptor-table completeness
    // gate (batch 11a/11c).
    let loc_json = |loc: &Option<SrcLoc>| -> serde_json::Value {
        match loc {
            Some(l) => serde_json::json!({
                "file": display_source_path(model, &l.file),
                "line": l.line,
            }),
            None => serde_json::Value::Null,
        }
    };
    let leaf_json = |l: &crate::trace_table::TraceLeaf| {
        serde_json::json!({
            "path": l.path, "width": l.width, "kind": l.kind,
            "enum_names": l.enum_names, "offset": l.offset,
            "byte_len": l.byte_len, "mode": l.mode,
            "conds": l.conds.iter().map(|(o, v, k)| serde_json::json!([o, v, k])).collect::<Vec<_>>(),
            "tag_map": l.tag_map,
            "loc": loc_json(&l.loc),
        })
    };
    // Referenced model source contents for KDB source
    // locations (host KDB source table). Only files a
    // descriptor/struct/enum location points into.
    let source_files_json: Vec<serde_json::Value> = {
        let mut files: std::collections::BTreeSet<String> = Default::default();
        let mut note = |loc: &Option<SrcLoc>, files: &mut std::collections::BTreeSet<String>| {
            if let Some(l) = loc {
                files.insert(l.file.clone());
            }
        };
        for comp in model.components.values() {
            note(&comp.loc, &mut files);
            for f in &comp.fields {
                note(&f.loc, &mut files);
            }
            for a in &comp.actions {
                note(&action_loc(a), &mut files);
            }
        }
        for sd in model.structs.values() {
            note(&sd.loc, &mut files);
            for f in &sd.fields {
                note(&f.loc, &mut files);
            }
        }
        for ed in model.enums.values() {
            note(&ed.loc, &mut files);
        }
        files
            .iter()
            .filter_map(|path| {
                std::fs::read_to_string(path).ok().map(|content| {
                    serde_json::json!({
                        "path": display_source_path(model, path),
                        "content": content,
                    })
                })
            })
            .collect()
    };
    let descriptors: Vec<serde_json::Value> = model
        .components
        .values()
        .filter(|c| !c.is_generic)
        .filter(|c| {
            cg.generic_add_named.contains(&c.name)
                || cg.bind_shims.values().any(|v| v.1 == c.name)
                || cg.sim_add_named.contains(&c.name)
        })
        .map(|comp| {
            let reg = comp.registration.as_ref();
            let canon = layouts.canonical.get(&format!("s_{}", comp.name));
            let offset_of = |name: &str| -> Option<u64> {
                canon.and_then(|c| {
                    c.field_offsets.iter().find(|(n, _)| n == name).map(|(_, o)| *o)
                })
            };
            let hook_compiled = cg.hook_compiled.contains(&comp.name);
            let trace_sections = crate::trace_table::comp_trace_sections(
                model,
                comp,
                &|name: &str| offset_of(name).unwrap_or(u64::MAX),
            );
            let summary_clean = comp.actions.iter().all(|a| {
                !charged_summary_refs_vec(model, comp, &a.summary)
                    .iter()
                    .any(|r| r.starts_with("helper_call:"))
                    && !charged_summary_refs_vec(model, comp, &a.guard_summary)
                        .iter()
                        .any(|r| r.starts_with("helper_call:"))
            });
            // Batch 13d: probes/contracts are descriptor
            // content (probe trampolines, contracts
            // table), not completeness exclusions.
            let complete = reg.is_some()
                && hook_compiled
                && canon
                    .map(|c| c.size > 0 || comp.fields.is_empty())
                    .unwrap_or(false)
                && reg
                    .map(|r| r.caller_fields.iter().all(|n| offset_of(n).is_some()))
                    .unwrap_or(false)
                && summary_clean
                && trace_sections.is_ok()
                && comp.actions.iter().all(|a| {
                    let key = format!("{}::{}", comp.name, a.name);
                    match a.kind {
                        crate::model::ActionKind::Once
                        | crate::model::ActionKind::Commit => {
                            cg.exec_compiled.contains(&key)
                        }
                        crate::model::ActionKind::Callee => {
                            cg.tramp_compiled.contains(&key)
                        }
                        crate::model::ActionKind::Latency => {
                            hook_compiled
                                && layouts.canonical.contains_key(&a.ret.key())
                        }
                        _ => true,
                    }
                });
            let hook_json = |v: &[ratchet_derive::HookOp]| -> Vec<serde_json::Value> {
                v.iter()
                    .map(|h| {
                        serde_json::json!({
                            "op": h.op, "field": h.field,
                            "shape": h.shape, "paired": h.paired,
                        })
                    })
                    .collect()
            };
            serde_json::json!({
                "mangled": comp.name,
                "loc": loc_json(&comp.loc),
                "name": reg.map(|r| r.name.clone()),
                "synth": reg.map(|r| r.synth.clone()),
                "instance_size": canon.map(|c| c.size).unwrap_or(0),
                "instance_align": canon.map(|c| c.align).unwrap_or(0),
                "generic_add_named": cg.generic_add_named.contains(&comp.name),
                "hook_compiled": hook_compiled,
                "complete": complete,
                "fields": comp.fields.iter().map(|f| {
                    let rf = reg.and_then(|r| r.fields.iter().find(|x| x.name == f.name));
                    let shape_len = match &f.ty {
                        crate::types::Ty::Array(_, n) => n.const_val().unwrap_or(0) as u64,
                        crate::types::Ty::Vec(_) => 0,
                        _ => 1,
                    };
                    serde_json::json!({
                        "name": f.name,
                        "class": rf.map(|x| x.class.clone()).unwrap_or_else(|| "plain".to_string()),
                        "vis": rf.and_then(|x| x.vis.clone()),
                        "shape": rf.map(|x| x.shape.clone()).unwrap_or_else(|| "single".to_string()),
                        "shape_len": shape_len,
                        "offset": offset_of(&f.name),
                        "size": layouts.canonical.get(&f.ty.key()).map(|c| c.size).unwrap_or(0),
                        "batch": rf.map(|x| x.batch).unwrap_or(false),
                        "paired_state": rf.and_then(|x| x.paired_state.clone()),
                        "ty_key": f.ty.key(),
                        "loc": loc_json(&f.loc),
                    })
                }).collect::<Vec<_>>(),
                "caller_fields": reg.map(|r| r.caller_fields.iter().map(|name| {
                    let f = comp.fields.iter().find(|x| &x.name == name);
                    let elems = match f.map(|x| &x.ty) {
                        Some(crate::types::Ty::Array(_, n)) => n.const_val().unwrap_or(0) as u64,
                        Some(crate::types::Ty::Vec(_)) => 0,
                        _ => 1,
                    };
                    serde_json::json!({
                        "name": name, "offset": offset_of(name),
                        "elems": elems, "stride": 16,
                        "loc": loc_json(&f.and_then(|x| x.loc.clone())),
                    })
                }).collect::<Vec<_>>()).unwrap_or_default(),
                "methods": comp.actions.iter()
                    .filter(|a| matches!(a.kind, crate::model::ActionKind::Callee | crate::model::ActionKind::Latency))
                    .map(|a| {
                        let key = format!("{}::{}", comp.name, a.name);
                        let latency = a.latency.is_some();
                        let (resp_size, resp_align, entry_stride, payload_off) =
                            if latency {
                                match layouts.canonical.get(&a.ret.key()) {
                                    Some(cl) => {
                                        let align = (cl.align as usize).max(1);
                                        let poff = (4 + align - 1) & !(align - 1);
                                        let ea = align.max(4);
                                        let stride = (poff + cl.size as usize + ea - 1) & !(ea - 1);
                                        (cl.size, cl.align, stride as u64, poff as u64)
                                    }
                                    None => (0, 0, 0, 0),
                                }
                            } else {
                                (0, 0, 0, 0)
                            };
                        serde_json::json!({
                            "name": a.name,
                            "loc": loc_json(&action_loc(a)),
                            "family": a.family,
                            "vis": a.callee_vis,
                            "latency": a.latency.as_ref().map(|(c, k)| serde_json::json!({"cycles": c, "kind": k})),
                            "call_symbol": if latency {
                                format!("__cl_latencytramp_{}_{}_accept", comp.name, a.name)
                            } else {
                                format!("__cl_tramp_{}_{}", comp.name, a.name)
                            },
                            "rdy_symbol": if latency {
                                format!("__cl_latencytramp_{}_{}_rdy", comp.name, a.name)
                            } else {
                                format!("__cl_rdytramp_{}_{}", comp.name, a.name)
                            },
                            "advance_symbol": latency.then(|| format!("__cl_latencytramp_{}_{}_advance", comp.name, a.name)),
                            "clear_symbol": latency.then(|| format!("__cl_latencytramp_{}_{}_clear", comp.name, a.name)),
                            "tramp_compiled": cg.tramp_compiled.contains(&key)
                                || (latency && hook_compiled),
                            "resp_size": resp_size, "resp_align": resp_align,
                            "entry_stride": entry_stride, "payload_off": payload_off,
                            "arg_leaves": crate::trace_table::method_arg_leaves(model, &a.args, &arg_locs(a), a.family)
                                .map(|ls| ls.iter().map(&leaf_json).collect::<Vec<_>>())
                                .unwrap_or_default(),
                            "ret_leaves": crate::trace_table::method_ret_leaves(model, &a.ret, "ret", &action_loc(a))
                                .map(|ls| ls.iter().map(&leaf_json).collect::<Vec<_>>())
                                .unwrap_or_default(),
                            "resp_leaves": if latency {
                                crate::trace_table::method_ret_leaves(model, &a.ret, "resp", &action_loc(a))
                                    .map(|ls| ls.iter().map(&leaf_json).collect::<Vec<_>>())
                                    .unwrap_or_default()
                            } else {
                                Vec::new()
                            },
                            "summary_refs": charged_summary_refs_vec(model, comp, &a.summary),
                            "guard_summary_refs": charged_summary_refs_vec(model, comp, &a.guard_summary),
                        })
                    })
                    .collect::<Vec<_>>(),
                "actions": comp.actions.iter()
                    .filter(|a| matches!(a.kind, crate::model::ActionKind::Once | crate::model::ActionKind::Commit))
                    .map(|a| serde_json::json!({
                        "name": a.name,
                        "loc": loc_json(&action_loc(a)),
                        "kind": if a.kind == crate::model::ActionKind::Once { "once" } else { "commit" },
                        "exec_symbol": format!("__cl_exectramp_{}_{}", comp.name, a.name),
                        "exec_compiled": cg.exec_compiled.contains(&format!("{}::{}", comp.name, a.name)),
                        "summary_refs": charged_summary_refs_vec(model, comp, &a.summary),
                    }))
                    .collect::<Vec<_>>(),
                "reset": reg.map(|r| hook_json(&r.reset)).unwrap_or_default(),
                "auto_commit": reg.map(|r| hook_json(&r.auto_commit)).unwrap_or_default(),
                "clear": reg.map(|r| hook_json(&r.clear)).unwrap_or_default(),
                "reset_symbol": hook_compiled.then(|| format!("__cl_hooktramp_{}_reset", comp.name)),
                "auto_commit_symbol": hook_compiled.then(|| format!("__cl_hooktramp_{}_auto_commit", comp.name)),
                "clear_symbol": hook_compiled.then(|| format!("__cl_hooktramp_{}_clear", comp.name)),
                "probes": reg.map(|r| r.probes.iter().map(|pr| serde_json::json!({
                    "name": pr.name, "layer": pr.layer, "rw": pr.rw,
                    "loc": loc_json(&comp.fields.iter().find(|x| x.name == pr.name).and_then(|x| x.loc.clone())),
                    "state": pr.state,
                    "target": pr.target,
                    "inner_ty": pr.inner_ty,
                    "default": pr.default.as_ref()
                        .map(|e| e.to_token_stream().to_string()),
                    "apply_at_end": pr.apply_at_end,
                    "sample_symbol": hook_compiled.then(|| format!("__cl_probetramp_{}_{}_sample", comp.name, pr.name)),
                    "apply_symbol": (hook_compiled && pr.rw).then(|| format!("__cl_probetramp_{}_{}_apply", comp.name, pr.name)),
                    "clear_force_symbol": hook_compiled.then(|| format!("__cl_probetramp_{}_{}_clear_force", comp.name, pr.name)),
                })).collect::<Vec<_>>()).unwrap_or_default(),
                "trace_fields": trace_sections.as_ref().map(|secs| secs.iter().map(|sec| serde_json::json!({
                    "name": sec.name, "class": sec.class,
                    "repeat_kind": sec.repeat_kind,
                    "base_offset": sec.base_offset,
                    "aux_offset": sec.aux_offset,
                    // count null = vec dimension (u64::MAX
                    // in the stub table; frozen at trace start).
                    "repeats": sec.repeats.iter().map(|(c, st)| serde_json::json!({
                        "count": if *c == u64::MAX { serde_json::Value::Null } else { serde_json::json!(c) },
                        "stride": st,
                    })).collect::<Vec<_>>(),
                    "leaves": sec.leaves.iter().map(&leaf_json).collect::<Vec<_>>(),
                })).collect::<Vec<_>>()).unwrap_or_default(),
                "trace_covered": trace_sections.is_ok(),
                "contracts": reg.map(|r| r.implements.clone()).unwrap_or_default()
                    .iter()
                    .chain(impl_implements.get(&comp.name).map(|v| v.iter()).into_iter().flatten())
                    .flat_map(|t| {
                        let head = t
                            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                            .find(|x| !x.is_empty())
                            .unwrap_or("")
                            .to_string();
                        contracts_by_iface
                            .get(&head)
                            .map(|cs| cs.iter().map(&contract_json).collect::<Vec<_>>())
                            .unwrap_or_default()
                    })
                    .collect::<Vec<_>>(),
            })
        })
        .collect();
    // Batch 12a: format shim definitions + plain-method
    // signatures, so the host driver implements the
    // `__cl_format_*` import and calls TB entry methods
    // without rustc type knowledge.
    let format_shims: Vec<serde_json::Value> = cg
        .format_shims
        .iter()
        .map(|(name, (fmt, arg_tys))| {
            serde_json::json!({
                "name": name, "format": fmt,
                "arg_ty_keys": arg_tys.iter().map(|t| t.key()).collect::<Vec<_>>(),
            })
        })
        .collect();
    let mut plain_methods: Vec<serde_json::Value> = model
        .plain_methods
        .iter()
        .filter(|((cname, mname), pm)| {
            // Generic-base, generic-method, and fallback
            // plain methods are not compiled objects
            // (mirrors method_decl_items); listing them
            // would make the C host table reference
            // missing symbols.
            if codegen::pm_is_generic(pm) {
                return false;
            }
            if let Some(comp) = model.components.get(cname) {
                if comp.is_generic {
                    return false;
                }
            }
            if is_unspecialized_generic_enum_pm(model, cname, pm) {
                return false;
            }
            !cg.fallback_plain_methods
                .contains(&format!("{cname}::{mname}"))
        })
        .map(|(_, pm)| {
            serde_json::json!({
                "comp": pm.comp, "name": pm.name,
                "self_kind": format!("{:?}", pm.self_kind),
                "args": pm.args.iter().map(|(n, t)| serde_json::json!({
                    "name": n, "ty_key": t.key(),
                })).collect::<Vec<_>>(),
                "ret_key": pm.ret.key(),
                "symbol": format!("__cl_method_{}_{}", pm.comp, pm.name),
            })
        })
        .collect();
    // Seeded default-instantiation TB entry methods
    // (codegen::seed_tb_entry_plaincalls): compiled
    // plaincall instances of generic-with-defaults TB
    // structs, listed so the C/JS host drivers can call
    // them by comp/name. Fallbacks are not listed (the
    // symbol would be missing in NO_STUB / wasm).
    for (fname, shim) in &cg.plain_call_shims {
        if shim.generic_method
            || fname != &format!("__cl_plaincall_{}_{}", shim.mangled, shim.method)
            || !cg.plaincall_compiled.contains(fname)
        {
            continue;
        }
        let Some(pm) = model
            .generic_plain_methods
            .get(&(shim.base.clone(), shim.method.clone()))
        else {
            continue;
        };
        // Only the seeded TB entry instances, not every
        // exact-instantiation plaincall a compiled caller
        // happened to name.
        match model.structs.get(&shim.base) {
            Some(sd) if sd.rust_path.contains("::tb::") => {}
            _ => continue,
        }
        plain_methods.push(serde_json::json!({
            "comp": shim.base, "name": shim.method,
            "self_kind": format!("{:?}", pm.self_kind),
            "args": shim.args.iter().enumerate().map(|(i, t)| serde_json::json!({
                "name": pm.args.get(i).map(|(n, _)| n.clone())
                    .unwrap_or_else(|| format!("arg{i}")),
                "ty_key": t.key(),
            })).collect::<Vec<_>>(),
            "ret_key": shim.ret.key(),
            "symbol": fname,
        }));
    }
    let wiring_summary = serde_json::json!({
        "generic_add_named": cg.generic_add_named.len(),
        "generic_binds": cg.generic_binds.len(),
        "per_bind_shims": cg.bind_shims.len() - cg.generic_binds.len(),
        "host_sim_ops": cg.host_sim_ops,
        "descriptors": descriptors.len(),
    });
    serde_json::json!({
        "abi": {
            "desc_word_bits": 64,
            "desc_stride_bytes": 8,
            "pointer_bits": {"native": 64, "wasm": 32},
            "fat_pair": {"ptr_off": 0, "len_off": 8, "word_bits": 64, "size": 16, "align": 8},
            "frame": {
                "local_stride_bytes": codegen::LOCAL_STRIDE,
                "native_frame_bytes": codegen::STACK_SIZE,
                "wasm_stack_top": crate::wasm::STACK_TOP,
                "wasm_data_base": crate::wasm::DATA_BASE,
            },
            "fault_return": "i32",
            "import_module": "env",
            // Canonical container headers, machine-readable
            // so external hosts never guess field order
            // (a WHAT host wrote Vec {ptr,len,cap} and
            // silently deposited nothing; the order is
            // std {cap,ptr,len}). All words u64 LE.
            // Mirrors layouts.rs canonical layouts +
            // crates/ratchet/src/canon.rs. Docs:
            // docs/FRONTEND_RUNTIME_EMIT.md "Host ABI".
            "containers": [
                {"name": "Vec", "rust_type": "Vec<T>", "size": 24, "align": 8,
                 "fields": [
                     {"name": "cap", "offset": 0, "size": 8, "type": "u64",
                      "meaning": "capacity in elements"},
                     {"name": "ptr", "offset": 8, "size": 8, "type": "u64",
                      "meaning": "element buffer address (dangling = elem align when cap 0)"},
                     {"name": "len", "offset": 16, "size": 8, "type": "u64",
                      "meaning": "length in elements"}],
                 "notes": "cap/len in elements, not bytes; empty = {0, elem_align, 0} (ZST cap = u64::MAX)"},
                {"name": "String", "rust_type": "String", "size": 24, "align": 8,
                 "fields": [
                     {"name": "cap", "offset": 0, "size": 8, "type": "u64",
                      "meaning": "capacity in bytes"},
                     {"name": "ptr", "offset": 8, "size": 8, "type": "u64",
                      "meaning": "UTF-8 byte buffer address (1 when empty)"},
                     {"name": "len", "offset": 16, "size": 8, "type": "u64",
                      "meaning": "length in bytes"}],
                 "notes": "Vec<u8> header order {cap,ptr,len}; UTF-8 invariant"},
                {"name": "Box", "rust_type": "Box<T>", "size": 8, "align": 8,
                 "fields": [
                     {"name": "ptr", "offset": 0, "size": 8, "type": "u64",
                      "meaning": "pointee address"}],
                 "notes": "single word"},
                {"name": "slice", "rust_type": "&[T] / &mut [T] / &str", "size": 16, "align": 8,
                 "fields": [
                     {"name": "ptr", "offset": 0, "size": 8, "type": "u64",
                      "meaning": "first element address"},
                     {"name": "len", "offset": 8, "size": 8, "type": "u64",
                      "meaning": "length in elements (bytes for &str)"}],
                 "notes": "fat pair; thin references are one u64 address word"},
                {"name": "VecDeque", "rust_type": "VecDeque<T> (ClVecDeque)", "size": 32, "align": 8,
                 "fields": [
                     {"name": "cap", "offset": 0, "size": 8, "type": "u64",
                      "meaning": "ring capacity in elements, power of two or 0"},
                     {"name": "ptr", "offset": 8, "size": 8, "type": "u64",
                      "meaning": "ring buffer address"},
                     {"name": "len", "offset": 16, "size": 8, "type": "u64",
                      "meaning": "length in elements"},
                     {"name": "head", "offset": 24, "size": 8, "type": "u64",
                      "meaning": "ring head index"}],
                 "notes": "canonical ClVecDeque repr(C); hosts should not construct directly"},
                {"name": "HashMap", "rust_type": "HashMap<K,V> (ClHashMap)", "size": 32, "align": 8,
                 "fields": [
                     {"name": "cap", "offset": 0, "size": 8, "type": "u64",
                      "meaning": "slot capacity, power of two or 0"},
                     {"name": "ptr", "offset": 8, "size": 8, "type": "u64",
                      "meaning": "slot array address; slot = {hash u64, key, value} repr(C)"},
                     {"name": "len", "offset": 16, "size": 8, "type": "u64",
                      "meaning": "live entries"},
                     {"name": "tomb", "offset": 24, "size": 8, "type": "u64",
                      "meaning": "tombstone count"}],
                 "notes": "canonical ClHashMap repr(C), open addressing; hosts should not construct directly"},
            ],
            // Supported host entry protocol (JS:
            // frontend/host/ratchet-host.mjs RatchetHost;
            // C: frontend/host/ratchet-host.h). There is
            // no compiled main: the host calls the TB
            // construct plain method, then elaborate/tick.
            "host_entry": {
                "plain_methods": "runtime.plain_methods[] {comp,name,self_kind,args[{name,ty_key}],ret_key,symbol}; find entry by comp+name (e.g. SocCL::construct), call symbol via host callMethod",
                "sim_arg": "a Sim argument is passed by reference: allocate a cell, host simNew(cell), pass a second cell containing the first cell's address (simRef -> sim cell)",
                "container_args": "Vec/String/Box/slice arguments are pointers to headers laid out per abi.containers; use host makeVecU32/makeString/makeSlice helpers, never hand-guess order",
                "sequence": ["instantiate module with env imports (wasm) or link objects+descriptors.c with C host (NO_STUB)",
                             "simNew(sim cell)",
                             "call construct plain method (simRef, container args...) -> top handle",
                             "elaborateSim(sim)",
                             "tickSim(sim) per cycle; poll model state via descriptor field offsets"],
                "imports": "wasm: top-level sidecar imports[] (env module); native NO_STUB: undefined __cl_host_*/__cl_alloc symbols declared in frontend/host/ratchet-host.h",
            },
        },
        "layout_summary": layout_summary,
        "layout_fields": layout_fields,
        "types": types,
        "enums": enums,
        "structs": structs,
        "consts": consts,
        "actions": actions,
        "action_summary": action_summary,
        "components": components,
        "contracts": contracts,
        "registration_summary": registration_summary,
        "construction_summary": construction_summary,
        "descriptors": descriptors,
        "source_files": source_files_json,
        "format_shims": format_shims,
        "plain_methods": plain_methods,
        "wiring_summary": wiring_summary,
    })
}

/// emit-wasm: capture CLIF for the model (same entry
/// selection as emit) and translate to one wasm module
/// plus a JSON sidecar (imports, exports, layout keys in
/// descriptor order, faults, fallbacks). `out` is the
/// .wasm path; sidecar is `<out>.json`. With `tb`, plain
/// (non-CL) methods are compiled too, mirroring
/// emit-tree-tb's M3 testbench tier.
pub fn emit_wasm(model_paths: &[&Path], out: &Path, tree: bool, tb: bool) -> Result<(), String> {
    crate::model::set_seed_tb_host(true);
    let cache_dir = std::env::temp_dir().join("ratchet-frontend-wasm-cache");
    let _ = std::fs::create_dir_all(&cache_dir);
    let model = crate::model::parse_model_cached(model_paths, tree, tb, &cache_dir)?;
    let model = if model.body_lookup_failed {
        crate::model::parse_model_full_cached(model_paths, tree, tb, &cache_dir)?
    } else {
        model
    };
    let layouts = crate::layouts::build_memo(&model);
    let (captured, cg, mut fallbacks) = codegen::capture_model(&model, &layouts)?;
    let report = crate::wasm::translate(captured, &cg.faults)?;
    fallbacks.extend(report.fallbacks.iter().cloned());
    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
        }
    }
    std::fs::write(out, &report.bytes).map_err(|e| format!("write {}: {e}", out.display()))?;
    let mut layout_keys: Vec<String> = vec![String::new(); layouts.fields.len()];
    for (k, i) in &layouts.index {
        if *i < layout_keys.len() {
            layout_keys[*i] = k.clone();
        }
    }
    let mut import_classes: std::collections::BTreeMap<String, usize> = Default::default();
    for (n, _, _) in &report.imports {
        *import_classes.entry(classify_import(n).0.to_string()).or_insert(0) += 1;
    }
    let sidecar = serde_json::json!({
        "version": 2,
        "tree": tree,
        "tb": tb,
        "stack_top": crate::wasm::STACK_TOP,
        "data_base": crate::wasm::DATA_BASE,
        "data_end": report.data_end,
        "fault_table": report.fault_table,
        "fault_table_len": report.fault_table_len,
        "exports": report.exports,
        "export_sigs": report.export_sigs.iter().map(|(n, p, r, fb)| {
            serde_json::json!({"name": n, "params": p, "returns": r, "fallback": fb})
        }).collect::<Vec<_>>(),
        "defined": report.defined,
        "imports": report.imports.iter().map(|(n, p, r)| {
            let (class, op) = classify_import(n);
            serde_json::json!({"name": n, "params": p, "returns": r, "class": class, "op": op})
        }).collect::<Vec<_>>(),
        "import_classes": import_classes,
        "runtime": runtime_abi_sidecar(&model, &layouts, &cg),
        "layouts": layout_keys,
        "faults": cg.faults.iter().map(|(c, m)| serde_json::json!([c, m])).collect::<Vec<_>>(),
        "fallbacks": fallbacks.iter().map(|(n, e)| serde_json::json!({"name": n, "error": e})).collect::<Vec<_>>(),
        "op_histogram": report.op_histogram,
    });
    let sidecar_path = out.with_extension("wasm.json");
    std::fs::write(
        &sidecar_path,
        serde_json::to_string(&sidecar).unwrap_or_default(),
    )
    .map_err(|e| format!("write {}: {e}", sidecar_path.display()))?;
    println!(
        "emitted {} ({} bytes, {} defined, {} imports, {} fallbacks)",
        out.display(),
        report.bytes.len(),
        report.defined.len(),
        report.imports.len(),
        fallbacks.len()
    );
    for (n, e) in &fallbacks {
        eprintln!("wasm fallback: {n}: {e}");
    }
    Ok(())
}

pub fn emit_crate(model_paths: &[&Path], out_dir: &Path) -> Result<(), String> {
    emit_crate_with(model_paths, out_dir, false, false, false)
}

pub fn emit_crate_tree(model_paths: &[&Path], out_dir: &Path) -> Result<(), String> {
    emit_crate_with(model_paths, out_dir, true, false, false)
}

pub fn emit_crate_tb(model_paths: &[&Path], out_dir: &Path) -> Result<(), String> {
    emit_crate_with(model_paths, out_dir, false, true, false)
}

pub fn emit_crate_tree_tb(model_paths: &[&Path], out_dir: &Path) -> Result<(), String> {
    emit_crate_with(model_paths, out_dir, true, true, false)
}

// ---- Split stub crates -------------------------------------------
//
// The monolithic stub is one rustc invocation over ~20 MB of
// token soup (Nova): clean build ~260 s, and any shim-body
// edit (e.g. O3Core::build, a plain-method fallback living in
// its module) recompiles all of it. Splitting by module into
// workspace crates lets cargo compile modules in parallel
// (leaf modules mostly depend only on types/params) and
// confines an edit to its module crate plus dependents:
// write_if_changed keeps unchanged crate files' mtimes, so
// cargo does not even re-fingerprint them.
//
// Layout:
//   retire_m0_iface   Layouts type + extern __CL_LAYOUTS decl
//                     only (stable unless layout count moves).
//   retire_m0_iface_decl[_<chunk>]  extern decls for
//                     compiled actions/methods/helpers,
//                     chunked by owning module (see
//                     decl_chunk_plan). Depends on iface.
//   retire_m0_fault   fault messages + __cl_fault_panic
//                     symbol. No deps; only main depends
//                     on it (wrappers declare it extern).
//                     Splitting decl/fault out of iface keeps
//                     layout/wrap chunks (Layouts-only users)
//                     out of decl/fault-change rebuilds.
//   retire_m0_<path>  one crate per module (SCC-merged when
//                     modules reference each other cyclically),
//                     contents nested at their original module
//                     path so super::/self:: keep meaning.
//   retire_m0_root    crate-root items, if any.
//   retire_m0_layouts the __CL_LAYOUTS static (size_of init
//                     references every type, so it depends on
//                     all module crates; nobody depends on it
//                     except main, modules use the iface
//                     extern decl).
//   retire_m0_wrap    no_mangle wrappers/shims (depend on
//                     the types they wrap).
//   retire_m0         main: re-exports preserving the
//                     monolithic crate's paths, build.rs
//                     response-file link args, tests.
//
// References are rewritten textually (crate::<path> ->
// <owning crate>::<path>, crate::__cl_* -> iface), skipping
// string literals and comments. Dependency edges come from
// the same scan; a reference the scan cannot place (bare
// intermediate module, root item with no root crate) aborts
// the split and the caller falls back to the monolith.

const IFACE_CRATE: &str = "retire_m0_iface";
const DECL_CRATE: &str = "retire_m0_iface_decl";
const FAULT_CRATE: &str = "retire_m0_fault";
const LAYOUTS_CRATE: &str = "retire_m0_layouts";
const WRAP_CRATE: &str = "retire_m0_wrap";
const ROOT_CRATE: &str = "retire_m0_root";

pub struct SplitCrate {
    pub name: String,
    pub text: String,
    pub deps: std::collections::BTreeSet<String>,
}

fn stub_header(has_plain_methods: bool) -> String {
    let mut out = String::new();
    out.push_str("#![allow(unexpected_cfgs, non_snake_case, non_camel_case_types, dead_code, unused_imports, unused_variables, unused_mut, unused_parens, unused_braces, unreachable_code, unreachable_patterns, redundant_semicolons, non_upper_case_globals, clippy::all)]\n\n");
    if has_plain_methods {
        out.push_str("extern crate ratchet_abi;\n\n");
    }
    out.push_str("use ratchet::{bind, bind_latency, Bits, Caller, CompHandle, Const, LatencyCaller, Next, Pending, PendingBatch, Poison, Probe, ProbeState, ProbeVal, Sim, TraceValue, const_lit, ghost, probe, specialize};\n\n");
    // Fault panic entry point, defined in the fault crate
    // (see fault_message_source). Declared extern in every
    // crate so wrappers need no fault-crate dependency.
    out.push_str("extern \"C-unwind\" { fn __cl_fault_panic(code: i32) -> !; }\n\n");
    out
}

fn has_plain_methods(model: &Model) -> bool {
    model
        .plain_methods
        .keys()
        .any(|(c, _)| !model.components.contains_key(c))
}

/// Module paths that get their own node: own items, pure
/// modules, or components (dispatch impls). Root excluded.
fn split_nodes(model: &Model, index: &ModuleIndex) -> Vec<Vec<String>> {
    let mut nodes: Vec<Vec<String>> = Vec::new();
    for (path, idxs) in &index.items {
        if !path.is_empty() && !idxs.is_empty() {
            nodes.push(path.clone());
        }
    }
    for p in &model.pure_paths {
        if !nodes.contains(p) {
            nodes.push(p.clone());
        }
    }
    for p in index.comps_by_module.keys() {
        if !p.is_empty() && !nodes.contains(p) {
            nodes.push(p.clone());
        }
    }
    nodes.sort();
    nodes
}

struct SplitCtx {
    nodes: FastSet<Vec<String>>,
    group_of: FastMap<Vec<String>, usize>,
    group_crates: Vec<String>,
    has_root: bool,
    /// Extern decl name -> decl chunk crate holding it.
    decl_crate_of: FastMap<String, String>,
}

impl SplitCtx {
    /// Longest node path that prefixes `segs`.
    fn resolve(&self, segs: &[String]) -> Option<(Vec<String>, usize)> {
        for l in (1..=segs.len()).rev() {
            let p: Vec<String> = segs[..l].to_vec();
            if self.nodes.contains(&p) {
                return Some((p, l));
            }
        }
        None
    }
    fn is_intermediate(&self, segs: &[String]) -> bool {
        self.nodes
            .iter()
            .any(|n| n.len() > segs.len() && n[..segs.len()] == segs[..])
    }
}

/// Scan `text` outside strings/comments, calling `f` on each
/// `crate :: seg (:: seg)*` / `super :: seg` reference.
/// Returns rewritten text when `rewrite` is set; the callback
/// returns the replacement (or None to keep) and may record
/// dependencies. Err aborts the split.
fn scan_refs(
    text: &str,
    mut f: impl FnMut(&str, &[String]) -> Result<Option<String>, String>,
) -> Result<String, String> {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    let mut depth = 0i32;
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    while i < b.len() {
        let c = b[i];
        // comments
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            let start = i;
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            out.push_str(&text[start..i]);
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            let start = i;
            let mut depth = 0usize;
            while i < b.len() {
                if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            out.push_str(&text[start..i]);
            continue;
        }
        // raw string r#*"..."#*
        if c == b'r' && (i == 0 || !ident(b[i - 1])) {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < b.len() && b[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < b.len() && b[j] == b'"' {
                let start = i;
                i = j + 1;
                loop {
                    if i >= b.len() {
                        break;
                    }
                    if b[i] == b'"'
                        && (0..hashes).all(|k| i + 1 + k < b.len() && b[i + 1 + k] == b'#')
                    {
                        i += 1 + hashes;
                        break;
                    }
                    i += 1;
                }
                out.push_str(&text[start..i]);
                continue;
            }
        }
        // string literal
        if c == b'"' {
            let start = i;
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if b[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&text[start..i]);
            continue;
        }
        // Widen depth-0 private items to pub: a pure
        // submodule split into its own crate can no longer
        // see private parent items (consts, use imports).
        if depth == 0 && (c.is_ascii_alphabetic() || c == b'_') && (i == 0 || !ident(b[i - 1])) {
            let prev = out.trim_end().chars().last();
            if matches!(prev, None | Some('}') | Some(';') | Some(']')) {
                for kw in ["const", "fn", "struct", "enum", "trait", "type", "static", "mod", "union", "use", "async", "unsafe"] {
                    if text[i..].starts_with(kw)
                        && !ident(b.get(i + kw.len()).copied().unwrap_or(b' '))
                    {
                        // `const` as generic param / `mod` in
                        // paths are excluded by prev-char rule;
                        // `use` of std/ratchet re-export is fine.
                        out.push_str("pub ");
                        break;
                    }
                }
            }
        }
        if c == b'{' {
            depth += 1;
        } else if c == b'}' {
            depth -= 1;
        }
        // pub(crate) / pub (crate) -> pub (cross-crate access)
        if c == b'p'
            && text[i..].starts_with("pub")
            && (i == 0 || !ident(b[i - 1]))
        {
            let rest = &text[i + 3..];
            let trimmed = rest.trim_start_matches(' ');
            if trimmed.starts_with("(crate)") {
                out.push_str("pub");
                i += 3 + (rest.len() - trimmed.len()) + "(crate)".len();
                continue;
            }
        }
        // crate:: / super:: references
        let kw = if text[i..].starts_with("crate") && (i == 0 || !ident(b[i - 1])) {
            Some("crate")
        } else if text[i..].starts_with("super") && (i == 0 || !ident(b[i - 1])) {
            Some("super")
        } else {
            None
        };
        if let Some(kw) = kw {
            let mut j = i + kw.len();
            // must be followed by :: (not an ident char)
            let mut k = j;
            while k < b.len() && b[k] == b' ' {
                k += 1;
            }
            if k + 1 < b.len() && b[k] == b':' && b[k + 1] == b':' {
                j = k + 2;
                let mut segs: Vec<String> = Vec::new();
                loop {
                    while j < b.len() && b[j] == b' ' {
                        j += 1;
                    }
                    let start = j;
                    while j < b.len() && ident(b[j]) {
                        j += 1;
                    }
                    if start == j {
                        break;
                    }
                    segs.push(text[start..j].to_string());
                    let mut k2 = j;
                    while k2 < b.len() && b[k2] == b' ' {
                        k2 += 1;
                    }
                    if k2 + 1 < b.len() && b[k2] == b':' && b[k2 + 1] == b':' {
                        // peek: next must be ident (not < for turbofish)
                        let mut k3 = k2 + 2;
                        while k3 < b.len() && b[k3] == b' ' {
                            k3 += 1;
                        }
                        if k3 < b.len() && (b[k3].is_ascii_alphabetic() || b[k3] == b'_') {
                            j = k2 + 2;
                            continue;
                        }
                    }
                    break;
                }
                if segs.is_empty() {
                    // crate::{...} / super::{...} brace form:
                    // callback with empty segs replaces kw::.
                    let mut k3 = j;
                    while k3 < b.len() && b[k3] == b' ' {
                        k3 += 1;
                    }
                    if k3 < b.len() && b[k3] == b'{' {
                        match f(kw, &segs)? {
                            Some(rep) => out.push_str(&rep),
                            None => out.push_str(&text[i..j]),
                        }
                        i = j;
                        continue;
                    }
                }
                if !segs.is_empty() {
                    match f(kw, &segs)? {
                        Some(rep) => out.push_str(&rep),
                        None => out.push_str(&text[i..j]),
                    }
                    i = j;
                    continue;
                }
            }
        }
        // copy one char (UTF-8 safe: advance by char len)
        let ch_len = text[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
        out.push_str(&text[i..i + ch_len]);
        i += ch_len;
    }
    Ok(out)
}


/// `use crate::a::b::c;` / `use super::c as x;` aliases in a
/// node's text: alias name -> module path. Needed because a
/// submodule split into its own crate (e.g. `types::pure`)
/// does not exist under the imported module alias.
fn use_aliases(text: &str, own: &[String]) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    for line in text.lines() {
        let t = line.trim();
        // Items are visibility-widened before split
        // rendering, so imports may read `pub use ...`.
        let t = t
            .strip_prefix("pub(crate) ")
            .or_else(|| t.strip_prefix("pub(super) "))
            .or_else(|| t.strip_prefix("pub "))
            .unwrap_or(t);
        let Some(rest) = t.strip_prefix("use ") else { continue };
        let rest = rest.trim_end_matches(';').trim();
        if rest.contains('*') {
            continue;
        }
        if rest.contains('{') {
            // `use crate::a::b::{self, X};` binds alias `b`.
            let inner = rest.split('{').nth(1).unwrap_or("");
            let has_self = inner
                .split(',')
                .any(|x| x.trim() == "self" || x.trim().starts_with("self as "));
            if !has_self {
                continue;
            }
            let path_part = rest.split('{').next().unwrap_or("").trim().trim_end_matches("::").trim();
            let segs: Vec<String> = path_part
                .split("::")
                .map(|x| x.trim().to_string())
                .filter(|x| !x.is_empty())
                .collect();
            if segs.len() < 2 {
                continue;
            }
            let path: Vec<String> = if segs[0] == "crate" {
                segs[1..].to_vec()
            } else if segs[0] == "super" && !own.is_empty() {
                let mut p = own[..own.len() - 1].to_vec();
                p.extend(segs[1..].iter().cloned());
                p
            } else if segs[0] == "self" {
                let mut p = own.to_vec();
                p.extend(segs[1..].iter().cloned());
                p
            } else {
                continue;
            };
            let name = path.last().cloned().unwrap_or_default();
            if !name.is_empty() && !out.iter().any(|(n, _)| *n == name) {
                out.push((name, path));
            }
            continue;
        }
        let (path_part, alias) = match rest.split_once(" as ") {
            Some((p, a)) => (p.trim(), Some(a.trim().to_string())),
            None => (rest, None),
        };
        let segs: Vec<String> = path_part
            .split("::")
            .map(|x| x.trim().to_string())
            .filter(|x| !x.is_empty())
            .collect();
        if segs.len() < 2 {
            continue;
        }
        let path: Vec<String> = if segs[0] == "crate" {
            segs[1..].to_vec()
        } else if segs[0] == "super" && !own.is_empty() {
            let mut p = own[..own.len() - 1].to_vec();
            p.extend(segs[1..].iter().cloned());
            p
        } else if segs[0] == "self" {
            let mut p = own.to_vec();
            p.extend(segs[1..].iter().cloned());
            p
        } else {
            continue;
        };
        let name = alias.unwrap_or_else(|| path.last().cloned().unwrap_or_default());
        if !name.is_empty() && !out.iter().any(|(n, _)| *n == name) {
            out.push((name, path));
        }
    }
    out
}

/// `<alias>::<child>::` references where alias imports a
/// module whose child submodule is a separate split node.
/// Returns (alias, child, target node path).
fn alias_child_refs(
    ctx: &SplitCtx,
    own: &[String],
    text: &str,
) -> Vec<(String, String, Vec<String>)> {
    let mut out = Vec::new();
    for (alias, path) in use_aliases(text, own) {
        for n in &ctx.nodes {
            if n.len() == path.len() + 1 && n[..path.len()] == path[..] {
                let child = n[path.len()].clone();
                if text.contains(&format!("{alias} :: {child} ::"))
                    || text.contains(&format!("{alias}::{child}::"))
                {
                    out.push((alias.clone(), child, n.clone()));
                }
            }
        }
    }
    out
}

/// Supplement to `alias_child_refs` (which handles the common
/// `alias :: child ::` direct-child form): bare alias references
/// into split descendant modules at any depth, including forms
/// without a trailing `::` (`use types::pure;`) and `self::`
/// child references. The scan is word-boundary aware and skips
/// strings/comments, so it cannot corrupt longer identifiers
/// that merely contain the alias as a substring.

/// Module aliases imported by a node's text: `use crate::a::b;`,
/// `use crate::a::b::{self, X};`, `use super::b as c;` where the
/// target is a split node. Bare references through such an alias
/// (`b::pure::f`) break when a child module (`b::pure`) was split
/// into its own crate: the imported `b` module no longer contains
/// `pure`. Those references are rewritten to the child crate.
fn imported_module_aliases(
    ctx: &SplitCtx,
    own: &[String],
    text: &str,
) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    if !own.is_empty() && ctx.nodes.contains(own) {
        out.push(("self".to_string(), own.to_vec()));
    }
    // Tokenize into idents and punctuation, skipping strings and
    // comments (module text is token-stream rendered, so spacing
    // is uniform, but stay robust).
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut toks: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < b.len() {
        let c = b[i];
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' { i += 1; }
            continue;
        }
        if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' { i += 1; }
                i += 1;
            }
            i += 1;
            toks.push("\"\"".to_string());
            continue;
        }
        if ident(c) && !c.is_ascii_digit() {
            let start = i;
            while i < b.len() && ident(b[i]) { i += 1; }
            toks.push(text[start..i].to_string());
            continue;
        }
        if c == b':' && i + 1 < b.len() && b[i + 1] == b':' {
            toks.push("::".to_string());
            i += 2;
            continue;
        }
        if !c.is_ascii_whitespace() {
            toks.push((c as char).to_string());
        }
        i += 1;
    }
    let mut t = 0usize;
    while t < toks.len() {
        if toks[t] != "use" {
            t += 1;
            continue;
        }
        // Parse: use (crate|super|self) (:: seg)* then
        // `;` | `as alias ;` | `:: { self ... }`.
        let mut j = t + 1;
        let base = match toks.get(j).map(|x| x.as_str()) {
            Some("crate") => Vec::new(),
            Some("super") => {
                if own.is_empty() { t += 1; continue; }
                own[..own.len() - 1].to_vec()
            }
            Some("self") => own.to_vec(),
            _ => { t += 1; continue; }
        };
        j += 1;
        let mut segs: Vec<String> = Vec::new();
        let mut brace_self = false;
        let mut alias: Option<String> = None;
        let mut ok = true;
        loop {
            if toks.get(j).map(|x| x.as_str()) != Some("::") {
                break;
            }
            match toks.get(j + 1).map(|x| x.as_str()) {
                Some("{") => {
                    // scan brace group for `self`
                    let mut depth = 0usize;
                    let mut k = j + 1;
                    while k < toks.len() {
                        match toks[k].as_str() {
                            "{" => depth += 1,
                            "}" => {
                                depth -= 1;
                                if depth == 0 { break; }
                            }
                            "self" if depth == 1 => brace_self = true,
                            _ => {}
                        }
                        k += 1;
                    }
                    j = k + 1;
                    break;
                }
                Some("*") => { ok = false; break; }
                Some(seg) if seg.chars().next().map(|c| c.is_ascii_alphabetic() || c == '_').unwrap_or(false) => {
                    segs.push(seg.to_string());
                    j += 2;
                }
                _ => { ok = false; break; }
            }
        }
        if ok && toks.get(j).map(|x| x.as_str()) == Some("as") {
            alias = toks.get(j + 1).cloned();
        }
        if ok && (brace_self || alias.is_some() || toks.get(j).map(|x| x.as_str()) == Some(";")) {
            let mut path = base;
            path.extend(segs);
            if !path.is_empty() && ctx.nodes.contains(&path) {
                let name = alias.unwrap_or_else(|| path.last().unwrap().clone());
                if !out.iter().any(|(n, _)| *n == name) {
                    out.push((name, path));
                }
            }
        }
        t += 1;
    }
    out
}

/// Scan for bare `alias :: seg (:: seg)*` references (not
/// preceded by `::` or `.`), calling `f` with the imported
/// module path and the following segments; `f` returns a
/// replacement for the whole `alias::segs` span or None.
fn scan_alias_refs(
    text: &str,
    aliases: &[(String, Vec<String>)],
    mut f: impl FnMut(&[String], &[String]) -> Option<String>,
) -> String {
    if aliases.is_empty() {
        return text.to_string();
    }
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    while i < b.len() {
        let c = b[i];
        if c == b'/' && i + 1 < b.len() && (b[i + 1] == b'/' || b[i + 1] == b'*') {
            let start = i;
            if b[i + 1] == b'/' {
                while i < b.len() && b[i] != b'\n' { i += 1; }
            } else {
                let mut depth = 0usize;
                while i < b.len() {
                    if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
                        depth += 1; i += 2;
                    } else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                        depth -= 1; i += 2;
                        if depth == 0 { break; }
                    } else { i += 1; }
                }
            }
            out.push_str(&text[start..i]);
            continue;
        }
        // raw string r#*"..."#*
        if c == b'r' && (i == 0 || !ident(b[i - 1])) {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < b.len() && b[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < b.len() && b[j] == b'"' {
                let start = i;
                i = j + 1;
                loop {
                    if i >= b.len() {
                        break;
                    }
                    if b[i] == b'"'
                        && (0..hashes).all(|k| i + 1 + k < b.len() && b[i + 1 + k] == b'#')
                    {
                        i += 1 + hashes;
                        break;
                    }
                    i += 1;
                }
                out.push_str(&text[start..i]);
                continue;
            }
        }
        if c == b'"' {
            let start = i;
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' { i += 1; }
                i += 1;
            }
            i = (i + 1).min(b.len());
            out.push_str(&text[start..i]);
            continue;
        }
        if (c.is_ascii_alphabetic() || c == b'_')
            && (i == 0 || (!ident(b[i - 1]) && b[i - 1] != b':' && b[i - 1] != b'.'))
        {
            let start = i;
            while i < b.len() && ident(b[i]) { i += 1; }
            let word = &text[start..i];
            if let Some((_, path)) = aliases.iter().find(|(n, _)| n == word) {
                // Parse :: seg (:: seg)*
                let mut j = i;
                let mut segs: Vec<String> = Vec::new();
                loop {
                    let mut k = j;
                    while k < b.len() && b[k] == b' ' { k += 1; }
                    if k + 1 < b.len() && b[k] == b':' && b[k + 1] == b':' {
                        let mut k2 = k + 2;
                        while k2 < b.len() && b[k2] == b' ' { k2 += 1; }
                        if k2 < b.len() && (b[k2].is_ascii_alphabetic() || b[k2] == b'_') {
                            let s0 = k2;
                            while k2 < b.len() && ident(b[k2]) { k2 += 1; }
                            segs.push(text[s0..k2].to_string());
                            j = k2;
                            continue;
                        }
                    }
                    break;
                }
                if !segs.is_empty() {
                    if let Some(rep) = f(path, &segs) {
                        out.push_str(&rep);
                        i = j;
                        continue;
                    }
                }
            }
            out.push_str(&text[start..i]);
            continue;
        }
        let ch_len = text[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
        out.push_str(&text[i..i + ch_len]);
        i += ch_len;
    }
    out
}


/// Dependencies of one node's text: node paths referenced,
/// plus whether iface symbols are used.
fn node_deps(
    ctx: &SplitCtx,
    own: &[String],
    text: &str,
) -> Result<(FastSet<Vec<String>>, bool), String> {
    let mut deps: FastSet<Vec<String>> = FastSet::default();
    let mut iface = false;
    scan_refs(text, |kw, segs| {
        if segs.is_empty() {
            // brace form: super::{..} = parent items,
            // crate::{..} = root items
            if kw == "super" {
                if own.len() >= 2 {
                    let parent = own[..own.len() - 1].to_vec();
                    if ctx.nodes.contains(&parent) {
                        deps.insert(parent);
                    }
                }
            } else if ctx.has_root && !own.is_empty() {
                deps.insert(Vec::new());
            }
            return Ok(None);
        }
        if kw == "super" {
            if own.len() >= 2 {
                // super::<item> where the parent module is a
                // node (pure submodule referencing parent
                // consts), or super::<sibling module>::...
                let parent = own[..own.len() - 1].to_vec();
                let mut sib = parent.clone();
                sib.push(segs[0].clone());
                if ctx.nodes.contains(&sib) && sib != own {
                    deps.insert(sib);
                } else if ctx.nodes.contains(&parent) {
                    deps.insert(parent);
                }
            }
            return Ok(None);
        }
        let first = segs[0].as_str();
        if first.starts_with("__cl_")
            || matches!(
                first,
                "__CL_LAYOUTS" | "Layouts" | "__cl_fault_panic" | "__cl_align_up" | "__cl_max"
            )
        {
            iface = true;
            return Ok(None);
        }
        match ctx.resolve(segs) {
            Some((p, _)) => {
                if p != own {
                    deps.insert(p);
                }
            }
            None => {
                if ctx.is_intermediate(segs) {
                    return Err(format!(
                        "split: bare intermediate module reference crate::{}",
                        segs.join("::")
                    ));
                }
                if ctx.has_root {
                    if !own.is_empty() {
                        deps.insert(Vec::new());
                    }
                } else {
                    return Err(format!(
                        "split: root reference crate::{} with no root items",
                        segs.join("::")
                    ));
                }
            }
        }
        Ok(None)
    })?;
    for (_, _, target) in alias_child_refs(ctx, own, text) {
        if target != own {
            deps.insert(target);
        }
    }
    // Bare alias references into split descendant modules
    // (`types::pure::f` after `use ...::types;`).
    let aliases = imported_module_aliases(ctx, own, text);
    scan_alias_refs(text, &aliases, |path, segs| {
        let mut full = path.to_vec();
        full.extend(segs.iter().cloned());
        if let Some((q, _)) = ctx.resolve(&full) {
            if q.len() > path.len() && q != own {
                deps.insert(q);
            }
        }
        None
    });
    Ok((deps, iface))
}

fn rewrite_refs(
    ctx: &SplitCtx,
    own: &[String],
    own_group: Option<usize>,
    text: &str,
) -> Result<String, String> {
    let alias_refs = alias_child_refs(ctx, own, text);
    let rewritten = scan_refs(text, |kw, segs| {
        if segs.is_empty() {
            // super::{..} / crate::{..} brace form
            if kw == "super" {
                if own.len() >= 2 {
                    let parent = own[..own.len() - 1].to_vec();
                    if ctx.nodes.contains(&parent) {
                        let g = ctx.group_of[&parent];
                        if Some(g) != own_group {
                            return Ok(Some(format!(
                                "{}::{}::",
                                ctx.group_crates[g],
                                parent.join("::")
                            )));
                        }
                    }
                }
                return Ok(None);
            }
            if ctx.has_root && !own.is_empty() {
                if own_group == Some(ctx.group_of[&Vec::new()]) {
                    return Ok(Some("crate::".to_string()));
                }
                return Ok(Some(format!("{}::", ctx.group_crates[ctx.group_of[&Vec::new()]])));
            }
            return Ok(None);
        }
        if kw == "super" {
            if own.len() >= 2 {
                let parent = own[..own.len() - 1].to_vec();
                let mut sib = parent.clone();
                sib.push(segs[0].clone());
                let target = if ctx.nodes.contains(&sib) {
                    Some(sib)
                } else if ctx.nodes.contains(&parent) {
                    Some(parent)
                } else {
                    None
                };
                if let Some(target) = target {
                    let g = ctx.group_of[&target];
                    if Some(g) == own_group {
                        return Ok(None); // same crate: super:: still works
                    }
                    let rest = if target.len() == own.len() {
                        &segs[1..]
                    } else {
                        &segs[..]
                    };
                    let mut rep = format!("{}::{}", ctx.group_crates[g], target.join("::"));
                    if !rest.is_empty() {
                        rep.push_str("::");
                        rep.push_str(&rest.join("::"));
                    }
                    return Ok(Some(rep));
                }
            }
            return Ok(None);
        }
        let first = segs[0].as_str();
        if first.starts_with("__cl_lookup_") {
            // Lookup fns live in the component's own module.
            if own.is_empty() {
                return Ok(Some(format!("crate::{}", segs.join("::"))));
            }
            return Ok(Some(format!(
                "crate::{}::{}",
                own.join("::"),
                segs.join("::")
            )));
        }
        if first == "__cl_fault_panic" {
            // Extern decl in every crate root (stub header);
            // no fault-crate dependency.
            return Ok(Some(format!("crate::{}", segs.join("::"))));
        }
        if first.starts_with("__cl_")
            && !matches!(first, "__cl_align_up" | "__cl_max")
        {
            let dc = ctx
                .decl_crate_of
                .get(first)
                .map(|c| c.as_str())
                .unwrap_or(DECL_CRATE);
            return Ok(Some(format!("{dc}::{}", segs.join("::"))));
        }
        if matches!(
            first,
            "__CL_LAYOUTS" | "Layouts" | "__cl_align_up" | "__cl_max"
        ) {
            return Ok(Some(format!("{IFACE_CRATE}::{}", segs.join("::"))));
        }
        match ctx.resolve(segs) {
            Some((p, _)) => {
                let g = ctx.group_of[&p];
                if Some(g) == own_group {
                    Ok(Some(format!("crate::{}", segs.join("::"))))
                } else {
                    Ok(Some(format!(
                        "{}::{}",
                        ctx.group_crates[g],
                        segs.join("::")
                    )))
                }
            }
            None => {
                if ctx.has_root {
                    if own.is_empty()
                        || own_group == Some(ctx.group_of[&Vec::new()])
                    {
                        Ok(Some(format!("crate::{}", segs.join("::"))))
                    } else {
                        Ok(Some(format!("{}::{}", ctx.group_crates[ctx.group_of[&Vec::new()]], segs.join("::"))))
                    }
                } else {
                    Err(format!(
                        "split: root reference crate::{} with no root items",
                        segs.join("::")
                    ))
                }
            }
        }
    })?;
    // `<alias>::<child>::` -> owning crate's full path (the
    // child submodule lives in its own crate, not under the
    // imported alias).
    let mut out = rewritten;
    for (alias, child, target) in alias_refs {
        let g = ctx.group_of[&target];
        let prefix = if Some(g) == own_group {
            format!("crate::{}::", target.join("::"))
        } else {
            format!("{}::{}::", ctx.group_crates[g], target.join("::"))
        };
        for pat in [format!("{alias} :: {child} ::"), format!("{alias}::{child}::")] {
            let mut res = String::with_capacity(out.len());
            let mut start = 0usize;
            while let Some(pos) = out[start..].find(&pat) {
                let at = start + pos;
                let before = out[..at].trim_end();
                res.push_str(&out[start..at]);
                if before.ends_with("::") || before.ends_with('.') {
                    res.push_str(&pat);
                } else {
                    res.push_str(&prefix);
                }
                start = at + pat.len();
            }
            res.push_str(&out[start..]);
            out = res;
        }
    }
    // Remaining bare alias references into split descendant
    // modules (deeper than a direct child, or without a
    // trailing `::`): `types::pure::f` ->
    // `<types_pure crate>::...::types::pure::f` when the child
    // module lives in another group. Same-group children stay
    // nested and need no rewrite.
    let aliases = imported_module_aliases(ctx, own, text);
    let out = scan_alias_refs(&out, &aliases, |path, segs| {
        let mut full = path.to_vec();
        full.extend(segs.iter().cloned());
        let (q, qlen) = ctx.resolve(&full)?;
        if q.len() <= path.len() {
            return None;
        }
        let g = ctx.group_of[&q];
        if Some(g) == own_group {
            return None;
        }
        let rest = &full[qlen..];
        let mut rep = format!("{}::{}", ctx.group_crates[g], q.join("::"));
        if !rest.is_empty() {
            rep.push_str("::");
            rep.push_str(&rest.join("::"));
        }
        Some(rep)
    });
    Ok(out)
}

/// Child-module names referenced bare (`use gen::...`,
/// `gen::phased::...`) in a node's text; those need
/// re-export shims inside the node.
fn referenced_children(text: &str, children: &[String]) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for child in children {
        if text.contains(&format!("self :: {child}"))
            || text.contains(&format!("self::{child}"))
        {
            found.push(child.clone());
            continue;
        }
        // word-boundary `child ::` not preceded by :: or .
        let pat = format!("{child} ::");
        let pat2 = format!("{child}::");
        for p in [&pat, &pat2] {
            let mut start = 0;
            while let Some(pos) = text[start..].find(p.as_str()) {
                let at = start + pos;
                let before = text[..at].trim_end();
                if !before.ends_with("::") && !before.ends_with('.') {
                    if !found.contains(child) {
                        found.push(child.clone());
                    }
                    break;
                }
                start = at + p.len();
            }
        }
    }
    found
}

fn group_crate_name(group: &[Vec<String>]) -> String {
    if group.len() == 1 {
        if group[0].is_empty() {
            return ROOT_CRATE.to_string();
        }
        return format!("retire_m0_{}", group[0].join("_"));
    }
    let mut h = crate::hash::FastHasher::new();
    for p in group {
        h.write_str(&p.join("::"));
    }
    let first = group
        .iter()
        .find(|p| !p.is_empty())
        .map(|p| p.join("_"))
        .unwrap_or_else(|| "root".to_string());
    format!("retire_m0_grp_{first}_{:08x}", h.finish() as u32)
}


/// Target size for layout/wrap chunk crates. The monolithic
/// layouts static (2.5 MB on Nova, deps on ~50 module
/// crates) and wrap crate (2.2 MB, 5k wrappers) were serial
/// tails: any module edit recompiled both whole. Contiguous
/// chunks (wrappers/layout fields are already ordered by
/// module/type locality) confine a shim edit to the chunk(s)
/// referencing the edited module, compiled in parallel.
const SPLIT_CHUNK_TARGET: usize = 128 * 1024;
/// Small signature groups are packed whole into bins of at
/// most this size (instead of flattening all groups and
/// chunking across signature boundaries, which unioned the
/// dep sets of adjacent groups into every boundary chunk:
/// a shim edit then recompiled ~300 KB layout/wrap chunks
/// that referenced the edited module in only a few items).
const SPLIT_CHUNK_SMALL_TARGET: usize = 16 * 1024;
/// Layout fields are cheap const exprs: packing their small
/// signature groups into 16 KB bins made 66 tiny crates on
/// Nova (rustc startup + metadata per crate dominated their
/// clean-build cost). 64 KB bins nearly halve the count; a
/// shim/signature edit recompiles one somewhat larger chunk,
/// still well under a second with incremental reuse.
const LAYOUTS_CHUNK_SMALL_TARGET: usize = 64 * 1024;
/// Wrap items that instantiate a generic shim/constructor
/// (`__cl_plaincall_*`, `__cl_cl_new_*`) cost orders of
/// magnitude more rustc time than their byte size suggests
/// (Nova: a 16 KB wrap bin holding O3Core::build plus eight
/// cl_new wrappers took 29 s, the clean-build tail, while
/// every other crate finished by ~76 s). Weight them so a
/// chunk holds at most a couple, letting cargo compile the
/// instantiations in parallel and start each when its own
/// deps are ready instead of after the whole bin's deps.
/// Items whose instantiation is pinned upstream by a
/// concrete wrapper (see concrete_wrappers) are cheap
/// extern bridges and are not weighted.
const WRAP_EXPENSIVE_ITEM_WEIGHT: usize = 64 * 1024;
const SPLIT_RENDER_CACHE_VERSION: u64 = 73;

/// Split generated source into top-level items. Generated
/// wrap text is fn items with attributes; the lexer handles
/// strings/raw strings/comments/char literals and nested
/// delimiters. An item ends at a depth-0 `}` or `;`.
fn split_top_level_items(text: &str) -> Vec<String> {
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut items = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut depth = 0i32;
    let mut saw_open = false;
    while i < b.len() {
        let c = b[i];
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' { i += 1; }
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            let mut d = 0usize;
            while i < b.len() {
                if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' { d += 1; i += 2; }
                else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    d -= 1; i += 2;
                    if d == 0 { break; }
                } else { i += 1; }
            }
            continue;
        }
        if c == b'r' && (i == 0 || !ident(b[i - 1])) {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < b.len() && b[j] == b'#' { hashes += 1; j += 1; }
            if j < b.len() && b[j] == b'"' {
                i = j + 1;
                while i < b.len() {
                    if b[i] == b'"' && (0..hashes).all(|k| i + 1 + k < b.len() && b[i + 1 + k] == b'#') {
                        i += 1 + hashes;
                        break;
                    }
                    i += 1;
                }
                continue;
            }
        }
        if c == b'"' {
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' { i += 2; continue; }
                if b[i] == b'"' { i += 1; break; }
                i += 1;
            }
            continue;
        }
        if c == b'\'' {
            // Char literal vs lifetime: '\'' or 'x' forms.
            if i + 1 < b.len() && b[i + 1] == b'\\' {
                i += 2;
                while i < b.len() && b[i] != b'\'' { i += 1; }
                i = (i + 1).min(b.len());
                continue;
            }
            if i + 2 < b.len() && b[i + 2] == b'\'' && b[i + 1] != b'\'' {
                i += 3;
                continue;
            }
            i += 1;
            continue;
        }
        match c {
            b'{' | b'(' | b'[' => { depth += 1; saw_open = true; i += 1; }
            b'}' | b')' | b']' => {
                depth -= 1;
                i += 1;
                if depth == 0 && c == b'}' && saw_open {
                    // Item may continue with `else`/`where` in
                    // generated code it does not; but a
                    // following `;` belongs to the item.
                    let mut j = i;
                    while j < b.len() && (b[j] == b' ' || b[j] == b'\n' || b[j] == b'\t' || b[j] == b'\r') { j += 1; }
                    if j < b.len() && b[j] == b';' {
                        i = j + 1;
                    }
                    let item = text[start..i].trim();
                    if !item.is_empty() {
                        items.push(format!("{item}\n\n"));
                    }
                    start = i;
                    saw_open = false;
                }
            }
            b';' if depth == 0 => {
                i += 1;
                let item = text[start..i].trim();
                if !item.is_empty() {
                    items.push(format!("{item}\n\n"));
                }
                start = i;
                saw_open = false;
            }
            _ => { i += 1; }
        }
    }
    let tail = text[start..].trim();
    if !tail.is_empty() {
        items.push(format!("{tail}\n\n"));
    }
    items
}

/// Pack dependency-signature groups into chunks without
/// crossing a large group's boundary: groups of at least
/// `SPLIT_CHUNK_SMALL_TARGET` bytes are chunked alone at
/// `SPLIT_CHUNK_TARGET`; smaller groups are packed whole
/// (in signature order, so lexically adjacent signatures
/// share a bin) into bins of at most the small target.
/// A chunk's dep set is therefore one signature (large) or
/// a bounded union of small signatures, never the union of
/// two large groups' tails/heads.
fn pack_signature_groups<T>(
    groups: std::collections::BTreeMap<String, Vec<T>>,
    size: impl Fn(&T) -> usize,
    small_target: usize,
) -> Vec<Vec<T>> {
    let mut chunks: Vec<Vec<T>> = Vec::new();
    let mut bin: Vec<T> = Vec::new();
    let mut bin_bytes = 0usize;
    for (_sig, items) in groups {
        let total: usize = items.iter().map(&size).sum();
        if total >= small_target {
            let mut cur: Vec<T> = Vec::new();
            let mut cur_bytes = 0usize;
            for it in items {
                let n = size(&it);
                if !cur.is_empty() && cur_bytes + n > SPLIT_CHUNK_TARGET {
                    chunks.push(std::mem::take(&mut cur));
                    cur_bytes = 0;
                }
                cur_bytes += n;
                cur.push(it);
            }
            if !cur.is_empty() {
                chunks.push(cur);
            }
        } else {
            if !bin.is_empty() && bin_bytes + total > small_target {
                chunks.push(std::mem::take(&mut bin));
                bin_bytes = 0;
            }
            bin_bytes += total;
            bin.extend(items);
        }
    }
    if !bin.is_empty() {
        chunks.push(bin);
    }
    chunks
}

/// Decl chunking plan: chunk crate name -> decl lines,
/// plus decl name -> chunk crate. Decls are grouped by
/// owning module; small owners hash into a fixed number
/// of bins (stable under decl additions: only the edited
/// owner's bin file changes), and an owner larger than
/// the bin target (Nova's isa pure helpers, ~900 decls)
/// is split by decl-name hash into sub-chunks. A decl
/// change then recompiles one chunk plus only the crates
/// referencing that chunk's decls, instead of every
/// decl-dependent crate (84 on Nova, 175 with transitive
/// dependents). Small models keep the single decl crate.
struct DeclPlan {
    chunks: Vec<(String, Vec<String>)>,
    crate_of: FastMap<String, String>,
    mapping_hash: u64,
}

const DECL_CHUNK_TARGET: usize = 12 * 1024;
const DECL_CHUNK_MIN_TOTAL: usize = 64 * 1024;

fn decl_chunk_plan(
    model: &Model,
    cg: &codegen::CodegenOutput,
    nodes: &[Vec<String>],
) -> DeclPlan {
    let items = decl_items(model, cg, nodes);
    let total: usize = items.iter().map(|it| it.line.len()).sum();
    let chunked = total >= DECL_CHUNK_MIN_TOTAL
        && std::env::var_os("RATCHET_FRONTEND_NO_DECL_CHUNK").is_none();
    let mut owner_bytes: FastMap<&str, usize> = FastMap::default();
    for it in &items {
        *owner_bytes.entry(it.owner.as_str()).or_default() += it.line.len();
    }
    let bins = (total / DECL_CHUNK_TARGET).clamp(4, 32) as u64;
    let mut by_chunk: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    let mut crate_of: FastMap<String, String> = FastMap::default();
    for it in &items {
        let chunk = if !chunked {
            DECL_CRATE.to_string()
        } else if owner_bytes[it.owner.as_str()] > DECL_CHUNK_TARGET * 2 {
            let subs = (owner_bytes[it.owner.as_str()] / DECL_CHUNK_TARGET).max(1) as u64;
            let sub = crate::hash::fast_hash_str(&it.name) % subs;
            format!(
                "{DECL_CRATE}_o{:08x}_{sub}",
                crate::hash::fast_hash_str(&it.owner) as u32
            )
        } else {
            let bin = crate::hash::fast_hash_str(&it.owner) % bins;
            format!("{DECL_CRATE}_{bin}")
        };
        crate_of.insert(it.name.clone(), chunk.clone());
        by_chunk.entry(chunk).or_default().push(it.line.clone());
    }
    if by_chunk.is_empty() {
        by_chunk.insert(DECL_CRATE.to_string(), Vec::new());
    }
    let mut h = crate::hash::FastHasher::new();
    let mut names: Vec<(&String, &String)> = crate_of.iter().collect();
    names.sort();
    for (n, c) in names {
        h.write_str(n);
        h.write_str(c);
    }
    DeclPlan {
        chunks: by_chunk.into_iter().collect(),
        crate_of,
        mapping_hash: h.finish(),
    }
}

/// Dispatch lookup bodies name action decls bare:
/// `Some(__cl_<Comp>_<action>)` -> chunk-qualified.
fn rewrite_decl_lookups(text: &str, crate_of: &FastMap<String, String>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    loop {
        let cand = ["Some (__cl_", "Some(__cl_"]
            .iter()
            .filter_map(|pat| rest.find(pat).map(|pos| (pos, pat.len())))
            .min_by_key(|(pos, _)| *pos);
        let Some((pos, pat_len)) = cand else {
            out.push_str(rest);
            return out;
        };
        let name_start = pos + pat_len - "__cl_".len();
        let name_len = rest[name_start..]
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let name = &rest[name_start..name_start + name_len];
        let chunk = crate_of.get(name).map(|c| c.as_str()).unwrap_or(DECL_CRATE);
        out.push_str(&rest[..name_start]);
        out.push_str(chunk);
        out.push_str("::");
        rest = &rest[name_start..];
    }
}

/// Add decl deps iff the final crate text actually
/// references them (rewritten references are crate-qualified,
/// so a substring check is exact up to string literals,
/// which can only add a harmless extra dep). Fault
/// references are extern (see fault_message_source), so
/// no crate depends on the fault crate except main.
fn add_decl_fault_deps(text: &str, deps: &mut std::collections::BTreeSet<String>) {
    // Decl chunk crates: retire_m0_iface_decl[_<chunk>]:: refs.
    let mut rest = text;
    while let Some(pos) = rest.find(DECL_CRATE) {
        let tail = &rest[pos + DECL_CRATE.len()..];
        let suffix_len = tail
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        if tail[suffix_len..].starts_with("::") {
            deps.insert(format!("{DECL_CRATE}{}", &tail[..suffix_len]));
        }
        rest = &rest[pos + DECL_CRATE.len()..];
    }
}

// Per-crate split-render cache: final crate text + deps,
// keyed by everything the render consumed. A shim edit
// re-renders only the edited module's group and the
// layout/wrap chunks referencing it; every other crate
// text is read back instead of re-scanned/rewritten.
thread_local! {
    /// Resident split-crate memo, same (name, key) identity
    /// as the disk split-crate cache.
    static SPLIT_MEMO: std::cell::RefCell<
        crate::resident::BoundedMemo<
            (String, u64),
            (std::rc::Rc<str>, std::collections::BTreeSet<String>),
        >,
    > = std::cell::RefCell::new(crate::resident::BoundedMemo::new(2048, 64 << 20));
}

/// Split-crate texts use the same shared per-key storage
/// as module texts (see shared_text_cache_dir): toggle
/// edits and fresh output dirs hit instead of re-rendering
/// every chunk. Legacy single-slot files are read and
/// migrated on hit.
fn split_crate_cache_read(
    cache_dir: &Path,
    name: &str,
    key: u64,
) -> Option<(String, std::collections::BTreeSet<String>)> {
    if crate::resident::enabled() {
        let hit = SPLIT_MEMO.with(|m| {
            m.borrow_mut()
                .get(&(name.to_string(), key))
                .map(|(t, d)| (t.to_string(), d.clone()))
        });
        if hit.is_some() {
            return hit;
        }
    }
    let dir = shared_text_cache_dir(cache_dir, "split_crates");
    let shared = dir.join(format!("{name}_{key:016x}.txt"));
    let legacy = cache_dir.join("split_crates").join(format!("{name}.txt"));
    for (candidate, is_legacy) in [(&shared, false), (&legacy, true)] {
        let Ok(text) = std::fs::read_to_string(candidate) else {
            continue;
        };
        let mut lines = text.splitn(3, '\n');
        if lines.next() != Some(format!("// key {key:016x}").as_str()) {
            continue;
        }
        let Some(deps_line) = lines.next() else { continue };
        let Some(deps_str) = deps_line.strip_prefix("// deps ") else {
            continue;
        };
        let deps: std::collections::BTreeSet<String> = deps_str
            .split(',')
            .filter(|d| !d.is_empty())
            .map(|d| d.to_string())
            .collect();
        let Some(body) = lines.next() else { continue };
        if is_legacy && shared != legacy {
            prune_text_cache(&dir);
            write_keyed_text(&shared, &text);
        }
        let body = body.to_string();
        if crate::resident::enabled() {
            SPLIT_MEMO.with(|m| {
                let bytes = name.len()
                    + body.len()
                    + deps.iter().map(|d| d.len() + 32).sum::<usize>()
                    + 64;
                m.borrow_mut().insert(
                    (name.to_string(), key),
                    (std::rc::Rc::from(body.as_str()), deps.clone()),
                    bytes,
                );
            });
        }
        return Some((body, deps));
    }
    None
}

fn split_crate_cache_write(
    cache_dir: &Path,
    name: &str,
    key: u64,
    text: &str,
    deps: &std::collections::BTreeSet<String>,
) {
    let dir = shared_text_cache_dir(cache_dir, "split_crates");
    prune_text_cache(&dir);
    let content = format!(
        "// key {key:016x}\n// deps {}\n{text}",
        deps.iter().cloned().collect::<Vec<_>>().join(",")
    );
    write_keyed_text(&dir.join(format!("{name}_{key:016x}.txt")), &content);
    if crate::resident::enabled() {
        SPLIT_MEMO.with(|m| {
            let bytes = name.len()
                + text.len()
                + deps.iter().map(|d| d.len() + 32).sum::<usize>()
                + 64;
            m.borrow_mut().insert(
                (name.to_string(), key),
                (std::rc::Rc::from(text), deps.clone()),
                bytes,
            );
        });
    }
}

fn split_hash(parts: &[u64]) -> u64 {
    let mut h = crate::hash::FastHasher::new();
    h.write_u64(SPLIT_RENDER_CACHE_VERSION);
    for part in parts {
        h.write_u64(*part);
    }
    h.finish()
}


/// Dependency signature of a generated fragment: sorted
/// module-group crates its `crate::` references resolve to.
/// Chunking by signature (instead of contiguous ranges)
/// concentrates each module's layout fields / wrappers into
/// few chunks, so a shim edit recompiles only those.
fn ref_signature(ctx: &SplitCtx, text: &str) -> String {
    let mut groups: Vec<String> = Vec::new();
    let _ = scan_refs(text, |kw, segs| {
        if kw == "crate" && !segs.is_empty() {
            let first = segs[0].as_str();
            // Decl/fault users group apart from no-dep items,
            // so a decl/fault change recompiles only chunks
            // that actually reference them.
            if first == "__cl_fault_panic" {
                if !groups.iter().any(|g| g == "@fault") {
                    groups.push("@fault".to_string());
                }
            } else if first.starts_with("__cl_")
                && !matches!(first, "__cl_align_up" | "__cl_max")
                && !first.starts_with("__cl_lookup_")
            {
                // Group by the decl chunk(s) referenced, so
                // wrap/layout chunks concentrate on few decl
                // chunks instead of unioning all of them.
                let g = match ctx.decl_crate_of.get(first) {
                    Some(c) => format!("@{c}"),
                    None => "@decl".to_string(),
                };
                if !groups.contains(&g) {
                    groups.push(g);
                }
            } else if !matches!(first, "__CL_LAYOUTS" | "Layouts") {
                if let Some((path, _)) = ctx.resolve(segs) {
                    let g = ctx.group_crates[ctx.group_of[&path]].clone();
                    if !groups.contains(&g) {
                        groups.push(g);
                    }
                } else if ctx.has_root {
                    let g = ctx.group_crates[ctx.group_of[&Vec::new()]].clone();
                    if !groups.contains(&g) {
                        groups.push(g);
                    }
                }
            }
        }
        Ok(None)
    });
    groups.sort();
    groups.join(",")
}

/// Emit the split stub: workspace member crates plus the
/// main crate text. Err means "cannot split safely" and the
/// caller falls back to the monolithic stub.
fn emit_split_crates(
    model: &Model,
    layouts: &LayoutPlan,
    cg: &codegen::CodegenOutput,
    cache_dir: &Path,
    _render_key: u64,
) -> Result<(Vec<SplitCrate>, String), String> {
    let timing = std::env::var_os("RATCHET_FRONTEND_TIMING").is_some();
    let t = Instant::now();
    let index = ModuleIndex::build(model);
    let mut ec = ExpandCache::load(cache_dir);
    let dep = DepHashes::build(model, cg, &index);
    let nodes = split_nodes(model, &index);
    if nodes.len() < 8 {
        return Err(format!("split: only {} module nodes", nodes.len()));
    }
    let decl_plan = decl_chunk_plan(model, cg, &nodes);
    // Own text per node (root included when it has items).
    let mut texts: FastMap<Vec<String>, String> = FastMap::default();
    let root_text = module_own_text(model, &[], cg, cache_dir, &dep, &index, &mut ec)?;
    let has_root = !root_text.trim().is_empty();
    if has_root {
        let mut root_text = root_text;
        let comps: &[String] = index
            .comps_by_module
            .get(&Vec::new())
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        if !comps.is_empty() {
            let lookups = dispatch_lookup_source(model, cg, Some(comps))?;
            let lookups = rewrite_decl_lookups(&lookups, &decl_plan.crate_of);
            root_text.push_str(&lookups);
        }
        texts.insert(Vec::new(), root_text);
    }
    for p in &nodes {
        let mut text = if model.pure_paths.contains(p) {
            pure_module_text(model, p, cg, cache_dir, &dep, &index, true, &mut ec)?
        } else {
            module_own_text(model, p, cg, cache_dir, &dep, &index, &mut ec)?
        };
        // Dispatch lookups for this module's generic comps.
        let comps: &[String] = index
            .comps_by_module
            .get(p)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        if !comps.is_empty() {
            let lookups = dispatch_lookup_source(model, cg, Some(comps))?;
            // Bare extern names in lookup bodies -> iface.
            let lookups = rewrite_decl_lookups(&lookups, &decl_plan.crate_of);
            text.push_str(&lookups);
        }
        texts.insert(p.clone(), text);
    }
    // Concrete build/cl_new wrappers in defining module
    // crates (see concrete_wrappers). Appended after the
    // module cache read, before text hashes/deps, so
    // dependency scanning and group cache keys cover them.
    // Wrappers for modules that are not split nodes are
    // skipped (fallback: downstream instantiation).
    let (concrete_by_module, concrete_covered) = concrete_wrappers(model, cg);
    for (module, text) in &concrete_by_module {
        if let Some(node_text) = texts.get_mut(module) {
            node_text.push_str(text);
        }
    }
    if timing {
        eprintln!("timing stub split texts: {:.3}s", t.elapsed().as_secs_f64());
    }
    let t_deps = Instant::now();
    let text_hashes: FastMap<Vec<String>, u64> = texts
        .iter()
        .map(|(p, t)| (p.clone(), crate::hash::fast_hash(t.as_bytes())))
        .collect();
    let mut nodes_sorted = nodes.clone();
    nodes_sorted.sort();
    let nodes_hash = {
        let mut h = crate::hash::FastHasher::new();
        for n in &nodes_sorted {
            h.write_str(&n.join("::"));
        }
        h.write_u64(has_root as u64);
        h.finish()
    };
    // Node dependency cache: deps are a pure function of the
    // node text + node set; a shim edit rescans one node.
    let deps_cache_path = cache_dir.join("split_deps.json");
    thread_local! {
        static DEPS_MEMO: std::cell::RefCell<Option<(std::path::PathBuf, std::collections::HashMap<String, Vec<String>>)>> =
            const { std::cell::RefCell::new(None) };
    }
    let mut deps_cache: std::collections::HashMap<String, Vec<String>> =
        if crate::resident::enabled() {
            DEPS_MEMO.with(|m| {
                let mut slot = m.borrow_mut();
                if slot.as_ref().map(|(p, _)| p.as_path()) == Some(deps_cache_path.as_path()) {
                    slot.take().map(|(_, c)| c)
                } else {
                    None
                }
            })
        } else {
            None
        }
        .unwrap_or_else(|| {
            std::fs::read_to_string(&deps_cache_path)
                .ok()
                .and_then(|t| serde_json::from_str(&t).ok())
                .unwrap_or_default()
        });
    let mut deps_cache_dirty = false;
    let mut ctx = SplitCtx {
        nodes: nodes.iter().cloned().collect(),
        group_of: FastMap::default(),
        group_crates: Vec::new(),
        has_root,
        decl_crate_of: decl_plan.crate_of.clone(),
    };
    // Dependency graph + SCC merge.
    let mut all_nodes: Vec<Vec<String>> = texts.keys().cloned().collect();
    all_nodes.sort();
    let mut deps: FastMap<Vec<String>, FastSet<Vec<String>>> = FastMap::default();
    for p in &all_nodes {
        let deps_key = format!(
            "{:016x}",
            split_hash(&[
                text_hashes[p],
                nodes_hash,
                crate::hash::fast_hash_str(&p.join("::")),
                4, // deps logic version (alias-child refs, pub use)
            ])
        );
        if let Some(cached) = deps_cache.get(&deps_key) {
            deps.insert(
                p.clone(),
                cached
                    .iter()
                    .map(|d| {
                        if d.is_empty() {
                            Vec::new()
                        } else {
                            d.split("::").map(|x| x.to_string()).collect()
                        }
                    })
                    .collect(),
            );
            continue;
        }
        let (mut d, _iface) = node_deps(&ctx, p, &texts[p])?;
        // Bare child-module references become re-export
        // shims, which are dependencies too (parent <-> pure
        // cycles must SCC-merge, not cycle in cargo).
        let mut child_names: Vec<String> = Vec::new();
        for n in &ctx.nodes {
            if n.len() > p.len() && n[..p.len()] == p[..] {
                let c = n[p.len()].clone();
                if !child_names.contains(&c) {
                    child_names.push(c);
                }
            }
        }
        for child in referenced_children(&texts[p], &child_names) {
            let mut cp = p.clone();
            cp.push(child);
            if ctx.nodes.contains(&cp) {
                if cp != *p {
                    d.insert(cp);
                }
            } else {
                for n in &ctx.nodes {
                    if n.len() > cp.len() && n[..cp.len()] == cp[..] {
                        d.insert(n.clone());
                    }
                }
            }
        }
        let mut dep_list: Vec<String> = d.iter().map(|x| x.join("::")).collect();
        dep_list.sort();
        deps_cache.insert(deps_key, dep_list);
        deps_cache_dirty = true;
        deps.insert(p.clone(), d);
    }
    // Bound split-deps growth (resident + disk): pure
    // cache, deterministic eviction by key order.
    if deps_cache.len() > 8192 {
        let mut keys: Vec<String> = deps_cache.keys().cloned().collect();
        keys.sort();
        for k in keys.into_iter().skip(8192) {
            deps_cache.remove(&k);
        }
        deps_cache_dirty = true;
    }
    if deps_cache_dirty {
        if let Ok(json) = serde_json::to_string(&deps_cache) {
            let _ = write_if_changed(&deps_cache_path, &json);
        }
    }
    if crate::resident::enabled() {
        DEPS_MEMO.with(|m| {
            *m.borrow_mut() = Some((deps_cache_path.clone(), deps_cache));
        });
    }
    if timing {
        eprintln!("timing stub split deps: {:.3}s", t_deps.elapsed().as_secs_f64());
    }
    // Tarjan (graph is small: one node per module).
    let mut idx_of: FastMap<Vec<String>, usize> = FastMap::default();
    let mut low: FastMap<Vec<String>, usize> = FastMap::default();
    let mut on_stack: FastSet<Vec<String>> = FastSet::default();
    let mut stack: Vec<Vec<String>> = Vec::new();
    let mut groups: Vec<Vec<Vec<String>>> = Vec::new();
    fn strong(
        v: &[String],
        deps: &FastMap<Vec<String>, FastSet<Vec<String>>>,
        idx_of: &mut FastMap<Vec<String>, usize>,
        low: &mut FastMap<Vec<String>, usize>,
        on_stack: &mut FastSet<Vec<String>>,
        stack: &mut Vec<Vec<String>>,
        groups: &mut Vec<Vec<Vec<String>>>,
        counter: &mut usize,
    ) {
        idx_of.insert(v.to_vec(), *counter);
        low.insert(v.to_vec(), *counter);
        *counter += 1;
        stack.push(v.to_vec());
        on_stack.insert(v.to_vec());
        let mut nbrs: Vec<Vec<String>> = deps
            .get(v)
            .map(|d| d.iter().cloned().collect())
            .unwrap_or_default();
        nbrs.sort();
        for w in &nbrs {
            if !idx_of.contains_key(w) {
                strong(w, deps, idx_of, low, on_stack, stack, groups, counter);
                let lw = low[w];
                let lv = low[v];
                low.insert(v.to_vec(), lv.min(lw));
            } else if on_stack.contains(w) {
                let iw = idx_of[w];
                let lv = low[v];
                low.insert(v.to_vec(), lv.min(iw));
            }
        }
        if low[v] == idx_of[v] {
            let mut scc = Vec::new();
            loop {
                let w = stack.pop().unwrap();
                on_stack.remove(&w);
                let done = w == v;
                scc.push(w);
                if done {
                    break;
                }
            }
            scc.sort();
            groups.push(scc);
        }
    }
    let mut counter = 0usize;
    for v in &all_nodes {
        if !idx_of.contains_key(v) {
            strong(
                v,
                &deps,
                &mut idx_of,
                &mut low,
                &mut on_stack,
                &mut stack,
                &mut groups,
                &mut counter,
            );
        }
    }
    groups.sort();
    for (gi, g) in groups.iter().enumerate() {
        for p in g {
            ctx.group_of.insert(p.clone(), gi);
        }
        ctx.group_crates.push(group_crate_name(g));
    }
    if timing {
        eprintln!(
            "timing stub split: {} nodes, {} groups, largest {}",
            all_nodes.len(),
            groups.len(),
            groups.iter().map(|g| g.len()).max().unwrap_or(0)
        );
    }
    let header = stub_header(has_plain_methods(model));
    let header_hash = crate::hash::fast_hash(header.as_bytes());
    let mapping_hash = {
        let mut h = crate::hash::FastHasher::new();
        for c in &ctx.group_crates {
            h.write_str(c);
        }
        h.write_u64(nodes_hash);
        h.write_u64(decl_plan.mapping_hash);
        h.finish()
    };
    let t_groups = Instant::now();
    let mut crates: Vec<SplitCrate> = Vec::new();
    // iface core: Layouts type only, so decl/fault edits do
    // not invalidate every crate that names Layouts.
    let iface_key = split_hash(&[header_hash, layouts.fields.len() as u64]);
    if let Some((text, deps)) = split_crate_cache_read(cache_dir, IFACE_CRATE, iface_key) {
        crates.push(SplitCrate { name: IFACE_CRATE.to_string(), text, deps });
    } else {
        let mut iface_text = header.clone();
        iface_text.push_str(&layout_struct_source(layouts));
        iface_text.push_str("extern \"C\" {\n    pub static __CL_LAYOUTS: Layouts;\n}\n\n");
        iface_text.push_str("pub const fn __cl_align_up(n: usize, a: usize) -> usize {\n    if a <= 1 { n } else { (n + a - 1) & !(a - 1) }\n}\n");
        iface_text.push_str("pub const fn __cl_max(a: usize, b: usize) -> usize {\n    if a > b { a } else { b }\n}\n\n");
        split_crate_cache_write(cache_dir, IFACE_CRATE, iface_key, &iface_text, &Default::default());
        crates.push(SplitCrate {
            name: IFACE_CRATE.to_string(),
            text: iface_text,
            deps: Default::default(),
        });
    }
    // extern decls, chunked by owner (see decl_chunk_plan):
    // a decl change recompiles only its chunk plus the
    // crates referencing that chunk's decls.
    for (name, lines) in &decl_plan.chunks {
        let body = format!("extern \"C\" {{\n{}}}\n\n", lines.concat());
        let decl_key = split_hash(&[
            header_hash,
            crate::hash::fast_hash(body.as_bytes()),
        ]);
        if let Some((text, deps)) = split_crate_cache_read(cache_dir, name, decl_key) {
            crates.push(SplitCrate { name: name.clone(), text, deps });
        } else {
            let mut decl_text = header.clone();
            decl_text.push_str(&format!("use {IFACE_CRATE}::Layouts;\n\n"));
            decl_text.push_str(&body);
            let deps: std::collections::BTreeSet<String> =
                [IFACE_CRATE.to_string()].into_iter().collect();
            split_crate_cache_write(cache_dir, name, decl_key, &decl_text, &deps);
            crates.push(SplitCrate {
                name: name.clone(),
                text: decl_text,
                deps,
            });
        }
    }
    // fault messages
    let fault_src = fault_message_source(&cg.faults);
    let fault_key = split_hash(&[
        header_hash,
        crate::hash::fast_hash(fault_src.as_bytes()),
    ]);
    if let Some((text, deps)) = split_crate_cache_read(cache_dir, FAULT_CRATE, fault_key) {
        crates.push(SplitCrate { name: FAULT_CRATE.to_string(), text, deps });
    } else {
        let fault_text = format!("{header}{fault_src}");
        split_crate_cache_write(cache_dir, FAULT_CRATE, fault_key, &fault_text, &Default::default());
        crates.push(SplitCrate {
            name: FAULT_CRATE.to_string(),
            text: fault_text,
            deps: Default::default(),
        });
    }
    // module groups
    for (gi, g) in groups.iter().enumerate() {
        let group_key = {
            let mut parts = vec![mapping_hash, header_hash];
            for p in g {
                parts.push(crate::hash::fast_hash_str(&p.join("::")));
                parts.push(text_hashes[p]);
            }
            split_hash(&parts)
        };
        if let Some((text, deps)) =
            split_crate_cache_read(cache_dir, &ctx.group_crates[gi], group_key)
        {
            crates.push(SplitCrate {
                name: ctx.group_crates[gi].clone(),
                text,
                deps,
            });
            continue;
        }
        let mut cdeps: std::collections::BTreeSet<String> = Default::default();
        cdeps.insert(IFACE_CRATE.to_string());
        for p in g {
            for d in &deps[p] {
                let dg = ctx.group_of[d];
                if dg != gi {
                    cdeps.insert(ctx.group_crates[dg].clone());
                }
            }
        }
        // Nested tree of this group's paths.
        fn emit_tree(
            ctx: &SplitCtx,
            texts: &FastMap<Vec<String>, String>,
            group: &[Vec<String>],
            gi: usize,
            prefix: &[String],
            cdeps: &mut std::collections::BTreeSet<String>,
        ) -> Result<String, String> {
            let mut out = String::new();
            if group.contains(&prefix.to_vec()) {
                let raw = &texts[prefix];
                out.push_str(&format!("use {IFACE_CRATE}::Layouts;\n"));
                out.push_str(&rewrite_refs(ctx, prefix, Some(gi), raw)?);
                // Child-module shims for bare child references.
                let mut child_names: Vec<String> = Vec::new();
                for n in &ctx.nodes {
                    if n.len() > prefix.len() && n[..prefix.len()] == prefix[..] {
                        let c = n[prefix.len()].clone();
                        if !child_names.contains(&c) {
                            child_names.push(c);
                        }
                    }
                }
                for child in referenced_children(raw, &child_names) {
                    let mut cp = prefix.to_vec();
                    cp.push(child.clone());
                    if ctx.nodes.contains(&cp) && ctx.group_of[&cp] != gi {
                        out.push_str(&format!(
                            "pub use {}::{} as {};\n",
                            ctx.group_crates[ctx.group_of[&cp]],
                            cp.join("::"),
                            child
                        ));
                        cdeps.insert(ctx.group_crates[ctx.group_of[&cp]].clone());
                    } else if !ctx.nodes.contains(&cp) {
                        // Intermediate child: nested shim mods
                        // re-exporting descendant nodes in other
                        // groups (gen::phased::pure style paths).
                        fn shim_tree(
                            ctx: &SplitCtx,
                            prefix: &[String],
                            gi: usize,
                            cdeps: &mut std::collections::BTreeSet<String>,
                        ) -> String {
                            let mut out = String::new();
                            if ctx.nodes.contains(prefix)
                                && ctx.group_of[prefix] != gi
                            {
                                out.push_str(&format!(
                                    "pub use {}::{}::*;\n",
                                    ctx.group_crates[ctx.group_of[prefix]],
                                    prefix.join("::")
                                ));
                                cdeps.insert(
                                    ctx.group_crates[ctx.group_of[prefix]].clone(),
                                );
                            }
                            let mut child_segs: Vec<String> = Vec::new();
                            for n in &ctx.nodes {
                                if n.len() > prefix.len()
                                    && n[..prefix.len()] == prefix[..]
                                {
                                    let c = n[prefix.len()].clone();
                                    if !child_segs.contains(&c) {
                                        child_segs.push(c);
                                    }
                                }
                            }
                            child_segs.sort();
                            for seg in child_segs {
                                let mut cp = prefix.to_vec();
                                cp.push(seg.clone());
                                let inner = shim_tree(ctx, &cp, gi, cdeps);
                                if !inner.is_empty() {
                                    out.push_str(&format!(
                                        "pub mod {seg} {{\n{inner}}}\n"
                                    ));
                                }
                            }
                            out
                        }
                        let inner = shim_tree(ctx, &cp, gi, cdeps);
                        if !inner.is_empty() {
                            out.push_str(&format!("pub mod {child} {{\n{inner}}}\n"));
                        }
                    }
                }
            }
            // Children in this group, nested.
            let mut child_segs: Vec<String> = Vec::new();
            for p in group {
                if p.len() > prefix.len() && p[..prefix.len()] == prefix[..] {
                    let c = p[prefix.len()].clone();
                    if !child_segs.contains(&c) {
                        child_segs.push(c);
                    }
                }
            }
            child_segs.sort();
            for seg in child_segs {
                let mut cp = prefix.to_vec();
                cp.push(seg.clone());
                let inner = emit_tree(ctx, texts, group, gi, &cp, cdeps)?;
                out.push_str(&format!("pub mod {seg} {{\n{inner}}}\n\n"));
            }
            Ok(out)
        }
        let body = emit_tree(&ctx, &texts, g, gi, &[], &mut cdeps)?;
        add_decl_fault_deps(&body, &mut cdeps);
        let text = format!("{header}{body}");
        split_crate_cache_write(cache_dir, &ctx.group_crates[gi], group_key, &text, &cdeps);
        crates.push(SplitCrate {
            name: ctx.group_crates[gi].clone(),
            text,
            deps: cdeps,
        });
    }
    if timing {
        eprintln!("timing stub split groups: {:.3}s", t_groups.elapsed().as_secs_f64());
    }
    // Layouts: contiguous field chunks + tiny assembly
    // crate. Each chunk depends only on the module crates
    // its exprs reference, so a shim edit recompiles the
    // chunk(s) naming the edited module plus the assembly
    // (const loop, no type refs), in parallel.
    let t_layouts = Instant::now();
    let root_crate = if has_root {
        Some(ctx.group_crates[ctx.group_of[&Vec::new()]].clone())
    } else {
        None
    };
    let layout_total: usize = layouts.fields.iter().map(|f| f.expr.len() + 6).sum();
    if layout_total < SPLIT_CHUNK_TARGET * 2 {
        let layouts_raw = layout_static_source(layouts);
        let key = split_hash(&[
            crate::hash::fast_hash(layouts_raw.as_bytes()),
            mapping_hash,
            header_hash,
        ]);
        if let Some((text, deps)) = split_crate_cache_read(cache_dir, LAYOUTS_CRATE, key) {
            crates.push(SplitCrate { name: LAYOUTS_CRATE.to_string(), text, deps });
        } else {
            let (lay_deps_nodes, _) =
                node_deps(&ctx, &["__layouts__".to_string()], &layouts_raw)?;
            let mut lay_deps: std::collections::BTreeSet<String> = Default::default();
            lay_deps.insert(IFACE_CRATE.to_string());
            for d in &lay_deps_nodes {
                lay_deps.insert(ctx.group_crates[ctx.group_of[d]].clone());
            }
            let lay_root_use = match &root_crate {
                Some(rc) => {
                    lay_deps.insert(rc.clone());
                    format!("use {rc}::*;\n")
                }
                None => String::new(),
            };
            let text = format!(
                "{header}use {IFACE_CRATE}::Layouts;\n{lay_root_use}{}",
                rewrite_refs(&ctx, &["__layouts__".to_string()], None, &layouts_raw)?
            );
            add_decl_fault_deps(&text, &mut lay_deps);
            split_crate_cache_write(cache_dir, LAYOUTS_CRATE, key, &text, &lay_deps);
            crates.push(SplitCrate {
                name: LAYOUTS_CRATE.to_string(),
                text,
                deps: lay_deps,
            });
        }
    } else {
        // Group fields by dependency signature, then chunk
        // signature groups by expr bytes. Chunk values are
        // in grouped order; an index array maps each value
        // back to its layout slot in the assembly crate.
        let mut by_sig: std::collections::BTreeMap<String, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (i, f) in layouts.fields.iter().enumerate() {
            by_sig.entry(ref_signature(&ctx, &f.expr)).or_default().push(i);
        }
        let ranges = pack_signature_groups(
            by_sig,
            |&i| layouts.fields[i].expr.len() + 16,
            LAYOUTS_CHUNK_SMALL_TARGET,
        );
        let mut assembly_deps: std::collections::BTreeSet<String> = Default::default();
        assembly_deps.insert(IFACE_CRATE.to_string());
        let mut assembly = format!("{header}use {IFACE_CRATE}::Layouts;\n");
        for (ci, idxs) in ranges.iter().enumerate() {
            let name = format!("{LAYOUTS_CRATE}_{ci}");
            assembly_deps.insert(name.clone());
            assembly.push_str(&format!(
                "use {name}::{{__CL_LAYOUTS_CHUNK_{ci}, __CL_LAYOUTS_IDX_{ci}}};\n"
            ));
            let mut raw = format!(
                "pub const __CL_LAYOUTS_CHUNK_{ci}: [u64; {}] = [\n",
                idxs.len()
            );
            for &i in idxs {
                raw.push_str(&format!("    ({}) as u64,\n", layouts.fields[i].expr));
            }
            raw.push_str("];\n");
            raw.push_str(&format!(
                "pub const __CL_LAYOUTS_IDX_{ci}: [usize; {}] = [",
                idxs.len()
            ));
            for &i in idxs {
                raw.push_str(&format!("{i},"));
            }
            raw.push_str("];\n\n");
            let key = split_hash(&[
                crate::hash::fast_hash(raw.as_bytes()),
                mapping_hash,
                header_hash,
            ]);
            if let Some((text, deps)) = split_crate_cache_read(cache_dir, &name, key) {
                crates.push(SplitCrate { name, text, deps });
                continue;
            }
            let (dep_nodes, _) = node_deps(&ctx, &["__layouts__".to_string()], &raw)?;
            let mut deps: std::collections::BTreeSet<String> = Default::default();
            deps.insert(IFACE_CRATE.to_string());
            for d in &dep_nodes {
                deps.insert(ctx.group_crates[ctx.group_of[d]].clone());
            }
            let root_use = match &root_crate {
                Some(rc) => {
                    deps.insert(rc.clone());
                    format!("use {rc}::*;\n")
                }
                None => String::new(),
            };
            let text = format!(
                "{header}use {IFACE_CRATE}::Layouts;\n{root_use}{}",
                rewrite_refs(&ctx, &["__layouts__".to_string()], None, &raw)?
            );
            add_decl_fault_deps(&text, &mut deps);
            split_crate_cache_write(cache_dir, &name, key, &text, &deps);
            crates.push(SplitCrate { name, text, deps });
        }
        assembly.push_str(&format!(
            "const fn __cl_build_layouts() -> [u64; {}] {{\n    let mut out = [0u64; {}];\n",
            layouts.fields.len(),
            layouts.fields.len()
        ));
        for (ci, idxs) in ranges.iter().enumerate() {
            assembly.push_str(&format!(
                "    {{ let mut i = 0; while i < {} {{ out[__CL_LAYOUTS_IDX_{ci}[i]] = __CL_LAYOUTS_CHUNK_{ci}[i]; i += 1; }} }}\n",
                idxs.len()
            ));
        }
        assembly.push_str("    out\n}\n");
        assembly.push_str(
            "#[no_mangle]\npub static __CL_LAYOUTS: Layouts = Layouts(__cl_build_layouts());\n",
        );
        crates.push(SplitCrate {
            name: LAYOUTS_CRATE.to_string(),
            text: assembly,
            deps: assembly_deps,
        });
    }
    if timing {
        eprintln!("timing stub split layouts: {:.3}s", t_layouts.elapsed().as_secs_f64());
    }
    // Wrappers: contiguous item chunks (see layouts). Non-fn
    // items (types/impls/consts other wrappers may name
    // bare) go to a base chunk every fn chunk glob-imports.
    let t_wrap = Instant::now();
    let mut wrap_raw = String::new();
    wrap_raw.push_str(&wrappers_source(layouts, model, cg));
    wrap_raw.push_str(&helper_wrappers_source(model, cg));
    wrap_raw.push_str(&plain_method_wrappers_source(model, cg));
    wrap_raw.push_str(&cl_new_wrappers_source(model, cg));
    wrap_raw.push_str(&sim_facade_source(layouts, model, cg));
    wrap_raw.push_str(&plain_call_shims_source(model, cg));
    wrap_raw.push_str(&std_shims_source(layouts, model, cg));
    wrap_raw.push_str(&format_shims_source(cg, model));
    wrap_raw.push_str(&struct_binop_wrappers_source(model, cg));
    let mut wrap_crate_names: Vec<String> = Vec::new();
    if wrap_raw.len() < SPLIT_CHUNK_TARGET * 2 {
        wrap_crate_names.push(WRAP_CRATE.to_string());
        let key = split_hash(&[
            crate::hash::fast_hash(wrap_raw.as_bytes()),
            mapping_hash,
            header_hash,
        ]);
        if let Some((text, deps)) = split_crate_cache_read(cache_dir, WRAP_CRATE, key) {
            crates.push(SplitCrate { name: WRAP_CRATE.to_string(), text, deps });
        } else {
            let (dep_nodes, _) = node_deps(&ctx, &["__wrap__".to_string()], &wrap_raw)?;
            let mut deps: std::collections::BTreeSet<String> = Default::default();
            deps.insert(IFACE_CRATE.to_string());
            for d in &dep_nodes {
                deps.insert(ctx.group_crates[ctx.group_of[d]].clone());
            }
            let root_use = match &root_crate {
                Some(rc) => {
                    deps.insert(rc.clone());
                    format!("use {rc}::*;\n")
                }
                None => String::new(),
            };
            let text = format!(
                "{header}use {IFACE_CRATE}::Layouts;\n{root_use}{}",
                rewrite_refs(&ctx, &["__wrap__".to_string()], None, &wrap_raw)?
            );
            add_decl_fault_deps(&text, &mut deps);
            split_crate_cache_write(cache_dir, WRAP_CRATE, key, &text, &deps);
            crates.push(SplitCrate {
                name: WRAP_CRATE.to_string(),
                text,
                deps,
            });
        }
    } else {
        let items = split_top_level_items(&wrap_raw);
        let is_fn_item = |it: &str| {
            let mut t = it.trim_start();
            while t.starts_with('#') {
                match t.find('\n') {
                    Some(n) => t = t[n + 1..].trim_start(),
                    None => break,
                }
            }
            t.starts_with("pub extern \"C\" fn ")
                || t.starts_with("pub fn ")
                || t.starts_with("fn ")
                || t.starts_with("pub unsafe fn ")
                || t.starts_with("unsafe fn ")
        };
        let base_items: Vec<String> = items.iter().filter(|it| !is_fn_item(it)).cloned().collect();
        let fn_items: Vec<String> = items.into_iter().filter(|it| is_fn_item(it)).collect();
        let has_base = !base_items.is_empty();
        let base_name = format!("{WRAP_CRATE}_base");
        let mut chunks: Vec<(String, String, bool)> = Vec::new();
        if has_base {
            chunks.push((base_name.clone(), base_items.concat(), false));
        }
        // Group fn items by dependency signature, then chunk
        // signature groups by bytes (see layouts).
        let mut by_sig: std::collections::BTreeMap<String, Vec<String>> =
            std::collections::BTreeMap::new();
        for it in fn_items {
            by_sig.entry(ref_signature(&ctx, &it)).or_default().push(it);
        }
        for (ci, items) in pack_signature_groups(
            by_sig,
            |it| {
                // Expensive only when this item itself
                // monomorphizes the generic shim/constructor;
                // a concrete wrapper in the defining module
                // crate pins the instantiation upstream and
                // this item is a cheap extern bridge.
                let expensive = ["__cl_plaincall_", "__cl_cl_new_"].iter().any(|pat| {
                    it.match_indices(pat).any(|(pos, _)| {
                        let name: String = it[pos..]
                            .chars()
                            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                            .collect();
                        !concrete_covered.contains(&name)
                    })
                });
                it.len()
                    + if expensive {
                        WRAP_EXPENSIVE_ITEM_WEIGHT
                    } else {
                        0
                    }
            },
            SPLIT_CHUNK_SMALL_TARGET,
        )
        .into_iter()
        .enumerate()
        {
            chunks.push((format!("{WRAP_CRATE}_{ci}"), items.concat(), has_base));
        }
        for (name, raw, use_base) in chunks {
            wrap_crate_names.push(name.clone());
            let key = split_hash(&[
                crate::hash::fast_hash(raw.as_bytes()),
                mapping_hash,
                header_hash,
                use_base as u64,
            ]);
            if let Some((text, deps)) = split_crate_cache_read(cache_dir, &name, key) {
                crates.push(SplitCrate { name, text, deps });
                continue;
            }
            let (dep_nodes, _) = node_deps(&ctx, &["__wrap__".to_string()], &raw)?;
            let mut deps: std::collections::BTreeSet<String> = Default::default();
            deps.insert(IFACE_CRATE.to_string());
            for d in &dep_nodes {
                deps.insert(ctx.group_crates[ctx.group_of[d]].clone());
            }
            let mut root_use = match &root_crate {
                Some(rc) => {
                    deps.insert(rc.clone());
                    format!("use {rc}::*;\n")
                }
                None => String::new(),
            };
            if use_base {
                deps.insert(base_name.clone());
                root_use.push_str(&format!("use {base_name}::*;\n"));
            }
            let text = format!(
                "{header}use {IFACE_CRATE}::Layouts;\n{root_use}{}",
                rewrite_refs(&ctx, &["__wrap__".to_string()], None, &raw)?
            );
            add_decl_fault_deps(&text, &mut deps);
            split_crate_cache_write(cache_dir, &name, key, &text, &deps);
            crates.push(SplitCrate { name, text, deps });
        }
    }
    if timing {
        eprintln!("timing stub split wrap: {:.3}s", t_wrap.elapsed().as_secs_f64());
    }
    // main crate: re-export tree preserving monolithic paths
    let mut main = header.clone();
    main.push_str(&format!("pub use {IFACE_CRATE}::Layouts;\n"));
    main.push_str(&format!("pub use {FAULT_CRATE}::__cl_fault_message;\n"));
    main.push_str(&format!("pub use {LAYOUTS_CRATE}::__CL_LAYOUTS;\n"));
    for name in &wrap_crate_names {
        main.push_str(&format!("pub use {name}::*;\n"));
    }
    if has_root {
        let rg = ctx.group_of[&Vec::new()];
        main.push_str(&format!("pub use {}::*;\n", ctx.group_crates[rg]));
    }
    fn main_tree(
        ctx: &SplitCtx,
        prefix: &[String],
    ) -> String {
        let mut out = String::new();
        let mut child_segs: Vec<String> = Vec::new();
        for n in &ctx.nodes {
            if n.len() > prefix.len() && n[..prefix.len()] == prefix[..] {
                let c = n[prefix.len()].clone();
                if !child_segs.contains(&c) {
                    child_segs.push(c);
                }
            }
        }
        child_segs.sort();
        for seg in child_segs {
            let mut cp = prefix.to_vec();
            cp.push(seg.clone());
            let inner = main_tree(ctx, &cp);
            if ctx.nodes.contains(&cp) {
                let gc = &ctx.group_crates[ctx.group_of[&cp]];
                if inner.is_empty() {
                    out.push_str(&format!("pub use {gc}::{} as {seg};\n", cp.join("::")));
                } else {
                    out.push_str(&format!(
                        "pub mod {seg} {{\npub use {gc}::{}::*;\n{inner}}}\n",
                        cp.join("::")
                    ));
                }
            } else {
                out.push_str(&format!("pub mod {seg} {{\n{inner}}}\n"));
            }
        }
        out
    }
    main.push_str(&main_tree(&ctx, &[]));
    if timing {
        eprintln!(
            "timing stub split render: {:.3}s ({} crates)",
            t.elapsed().as_secs_f64(),
            crates.len() + 1
        );
        eprintln!("timing expand cache: {} hits, {} misses", ec.hits, ec.misses);
    }
    ec.save();
    ec.resident_stash();
    Ok((crates, main))
}

/// Resident warm-up emit: bypass the manifest fast path
/// and the stub signature skip so parse fragments, header
/// items, the model, layouts, dep-ctx, and the
/// module/split/expand memos are filled before the first
/// edit. Output is byte-identical (write_if_changed keeps
/// unchanged files and mtimes); only latency moves from
/// the first edit to session start.
pub fn warm_crate(
    model_paths: &[&Path],
    out_dir: &Path,
    tree: bool,
    tb_mode: bool,
) -> Result<(), String> {
    emit_crate_with(model_paths, out_dir, tree, tb_mode, true)
}

fn emit_crate_with(
    model_paths: &[&Path],
    out_dir: &Path,
    tree: bool,
    tb_mode: bool,
    force_render: bool,
) -> Result<(), String> {
    // Canonical typed layout in the stub (batch 4c).
    ratchet_derive::set_canonical_layout(true);
    let timing = std::env::var_os("RATCHET_FRONTEND_TIMING").is_some();
    let t0 = Instant::now();
    let path_strings: Vec<String> = model_paths.iter().map(|p| canonical_string(p)).collect();
    let no_stub = std::env::var_os("RATCHET_FRONTEND_NO_STUB").is_some();
    let want_c_host =
        no_stub || std::env::var_os("RATCHET_FRONTEND_C_HOST").is_some();
    if !force_render
        && !(want_c_host && !out_dir.join("descriptors.c").exists())
        && manifest_fast_path(out_dir, tree, tb_mode, &path_strings)
    {
        crate::resident::note_manifest_hit();
        if timing {
            eprintln!("timing manifest: {:.3}s (hit)", t0.elapsed().as_secs_f64());
        }
        return Ok(());
    }
    let cache_dir_early = out_dir.join(".ratchet-cache");
    let _ = std::fs::create_dir_all(&cache_dir_early);
    let model = crate::model::parse_model_cached(model_paths, tree, tb_mode, &cache_dir_early)?;
    let model = if model.body_lookup_failed {
        if timing {
            eprintln!("timing parse cache: ambiguous body lookup, full reparse");
        }
        crate::model::parse_model_full_cached(model_paths, tree, tb_mode, &cache_dir_early)?
    } else {
        model
    };
    if timing {
        eprintln!("timing parse: {:.3}s", t0.elapsed().as_secs_f64());
    }
    let t1 = Instant::now();
    let layouts = crate::layouts::build_memo(&model);
    if timing {
        eprintln!("timing layouts: {:.3}s", t1.elapsed().as_secs_f64());
    }
    if !no_stub {
        std::fs::create_dir_all(out_dir.join("src"))
            .map_err(|e| format!("mkdir src: {e}"))?;
        std::fs::create_dir_all(out_dir.join("tests"))
            .map_err(|e| format!("mkdir tests: {e}"))?;
    }
    let t2 = Instant::now();
    let source = codegen::ModelSource {
        paths: model_paths.iter().map(|p| p.to_path_buf()).collect(),
        tree,
        tb: tb_mode,
    };
    let (cg, objects_changed) = codegen::emit_object(&model, &layouts, out_dir, Some(&source))?;
    if timing {
        eprintln!("timing codegen: {:.3}s", t2.elapsed().as_secs_f64());
    }
    if want_c_host {
        // Batch 13b: descriptor tables as C data next to
        // the objects, for the C host driver
        // (frontend/host/ratchet-host.h). Same runtime
        // block as the wasm sidecar (batch 12a).
        let runtime = runtime_abi_sidecar(&model, &layouts, &cg);
        let text = crate::chost::descriptors_c(&runtime, &cg.faults);
        write_if_changed(&out_dir.join("descriptors.c"), &text)?;
        if no_stub {
            // Batch 13e: objects + descriptors.c only;
            // no stub crate render, no Cargo.toml /
            // build.rs / tests. Link with cc/ld against
            // frontend/host/*.c. Manifest records the
            // C-host generated set so the fast path and
            // mode switches stay exact.
            let cache_dir = out_dir.join(".ratchet-cache");
            std::fs::create_dir_all(&cache_dir)
                .map_err(|e| format!("mkdir cache: {e}"))?;
            let mut object_names: Vec<String> = Vec::new();
            let mut objects: Vec<(String, u64)> = Vec::new();
            if let Ok(rd) = std::fs::read_dir(out_dir) {
                for e in rd.flatten() {
                    let name = e.file_name().to_string_lossy().to_string();
                    if name.starts_with("model_") && name.ends_with(".o") {
                        if let Ok(md) = e.metadata() {
                            objects.push((name.clone(), md.len()));
                        }
                        object_names.push(name);
                    }
                }
            }
            object_names.sort();
            objects.sort();
            let out_abs = out_dir
                .canonicalize()
                .unwrap_or_else(|_| out_dir.to_path_buf());
            let rsp: String = object_names
                .iter()
                .map(|name| rsp_quote(&out_abs.join(name)))
                .collect::<Vec<_>>()
                .join("\n")
                + if object_names.is_empty() { "" } else { "\n" };
            write_if_changed(&out_dir.join("objects.rsp"), &rsp)?;
            let manifest = SourceManifest {
                version: MANIFEST_VERSION,
                tree,
                tb: tb_mode,
                paths: path_strings,
                files: model.source_files.clone(),
                generated: vec![
                    (
                        "descriptors.c".to_string(),
                        crate::hash::fast_hash(text.as_bytes()),
                    ),
                    (
                        "objects.rsp".to_string(),
                        crate::hash::fast_hash(rsp.as_bytes()),
                    ),
                ],
                objects,
                frontend_version: frontend_version(),
            };
            let manifest_json = serde_json::to_string(&manifest)
                .map_err(|e| format!("serialize source manifest: {e}"))?;
            write_if_changed(&cache_dir.join("source_manifest.json"), &manifest_json)?;
            crate::model::stash_resident_model(model);
            return Ok(());
        }
    }
    let t3 = Instant::now();
    let cache_dir = out_dir.join(".ratchet-cache");
    std::fs::create_dir_all(&cache_dir).map_err(|e| format!("mkdir cache: {e}"))?;
    let cg_json = serde_json::to_string(&cg).map_err(|e| format!("serialize codegen output: {e}"))?;
    // Signature skip: if everything the stub depends on is
    // unchanged (body-only edit to compiled code), the
    // existing src/lib.rs is already exact; skip the render
    // and the write. The record's stub hash/length are
    // trusted at the same level as the meta index's object
    // sizes; a same-length tampered lib.rs is not detected
    // until the signature changes.
    let record_path = cache_dir.join("stub_record.json");
    let record: Option<StubRecord> = std::fs::read_to_string(&record_path)
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok());
    let (sig, sig_prefix, sig_files) =
        stub_signature(&model, &layouts, &cg, &cg_json, record.as_ref());
    let lib_rs = out_dir.join("src/lib.rs");
    let want_split = tree && std::env::var_os("RATCHET_FRONTEND_NO_SPLIT").is_none();
    let sig_hit = !force_render && record.as_ref().map(|r| {
        r.sig == sig
            && std::fs::metadata(&lib_rs)
                .map(|md| md.len() == r.stub_len)
                .unwrap_or(false)
            && r.generated
                .iter()
                .all(|(rel, h)| file_hash(&out_dir.join(rel)) == Some(*h))
    }).unwrap_or(false);
    // (main lib hash, stdlib dep needed, generated stub files,
    // split crates with deps; empty crates = monolithic)
    let (_stub_hash, stub_stdlib, stub_generated, split_crates): (
        u64,
        bool,
        Vec<(String, u64)>,
        Vec<(String, Vec<String>)>,
    ) = if sig_hit {
        let r = record.as_ref().unwrap();
        let generated = if r.generated.is_empty() {
            vec![("src/lib.rs".to_string(), r.stub_hash)]
        } else {
            r.generated.clone()
        };
        (r.stub_hash, r.stdlib, generated, r.crates.clone())
    } else {
        // Header-only model: stub rendering materializes
        // bodies per module on module-cache miss (module
        // keys/idents are body-hash based), so the first
        // model renders directly. Full re-parse only when
        // a blank body cannot be materialized
        // unambiguously, or when disabled for comparison.
        let full_model;
        let lazy_render = model.lazy_bodies
            && std::env::var_os("RATCHET_FRONTEND_NO_LAZY_RENDER").is_none()
            && model.bodies_fillable();
        if timing && model.lazy_bodies {
            eprintln!("timing stub lazy render: {lazy_render}");
        }
        let render_model = if model.lazy_bodies && !lazy_render {
            full_model =
                crate::model::parse_model_full_cached(model_paths, tree, tb_mode, &cache_dir)?;
            &full_model
        } else {
            &model
        };
        let split_attempt = if want_split {
            match emit_split_crates(render_model, &layouts, &cg, &cache_dir, sig_prefix) {
                Ok(v) => Some(v),
                Err(e) => {
                    if timing {
                        eprintln!("timing stub split fallback: {e}");
                    }
                    None
                }
            }
        } else {
            None
        };
        if let Some((crates, main_text)) = split_attempt {
            let ratchet_path = ratchet_crate_path();
            let stdlib_path = ratchet_path
                .parent()
                .map(|p| p.join("ratchet-stdlib"))
                .unwrap_or_else(|| ratchet_path.clone());
            let abi_path = ratchet_path
                .parent()
                .map(|p| p.join("ratchet-abi"))
                .unwrap_or_else(|| ratchet_path.clone());
            let plain = has_plain_methods(render_model);
            let mut generated: Vec<(String, u64)> = Vec::new();
            let mut crate_deps: Vec<(String, Vec<String>)> = Vec::new();
            let mut stdlib = main_text.contains("ratchet_stdlib");
            // Remove stale crate dirs from a previous layout.
            let crates_dir = out_dir.join("crates");
            if let Ok(rd) = std::fs::read_dir(&crates_dir) {
                for e in rd.flatten() {
                    let name = e.file_name().to_string_lossy().to_string();
                    if !crates.iter().any(|c| c.name == name) {
                        let _ = std::fs::remove_dir_all(e.path());
                    }
                }
            }
            for c in &crates {
                let dir = crates_dir.join(&c.name);
                std::fs::create_dir_all(dir.join("src"))
                    .map_err(|e| format!("mkdir {}: {e}", dir.display()))?;
                // write_if_changed: unchanged module crates
                // keep their mtime, so cargo leaves them (and
                // their dependents' fingerprints) alone.
                write_if_changed(&dir.join("src/lib.rs"), &c.text)?;
                generated.push((
                    format!("crates/{}/src/lib.rs", c.name),
                    crate::hash::fast_hash(c.text.as_bytes()),
                ));
                let mut toml = format!(
                    "[package]\nname = \"{0}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\nname = \"{0}\"\npath = \"src/lib.rs\"\n\n[dependencies]\nratchet = {{ path = \"{1}\" }}\n",
                    c.name,
                    ratchet_path.display()
                );
                if plain {
                    toml.push_str(&format!(
                        "ratchet-abi = {{ path = \"{}\" }}\n",
                        abi_path.display()
                    ));
                }
                if c.text.contains("ratchet_stdlib") {
                    stdlib = true;
                    toml.push_str(&format!(
                        "ratchet-stdlib = {{ path = \"{}\" }}\n",
                        stdlib_path.display()
                    ));
                }
                for dep in &c.deps {
                    toml.push_str(&format!("{dep} = {{ path = \"../{dep}\" }}\n"));
                }
                write_if_changed(&dir.join("Cargo.toml"), &toml)?;
                generated.push((
                    format!("crates/{}/Cargo.toml", c.name),
                    crate::hash::fast_hash(toml.as_bytes()),
                ));
                crate_deps.push((c.name.clone(), c.deps.iter().cloned().collect()));
            }
            write_if_changed(&lib_rs, &main_text)?;
            let stub_hash = crate::hash::fast_hash(main_text.as_bytes());
            generated.push(("src/lib.rs".to_string(), stub_hash));
            let rec = StubRecord {
                sig,
                stub_hash,
                stub_len: main_text.len() as u64,
                stdlib,
                prefix: sig_prefix,
                files: sig_files,
                split: true,
                generated: generated.clone(),
                crates: crate_deps.clone(),
            };
            if let Ok(json) = serde_json::to_string(&rec) {
                let _ = write_if_changed(&record_path, &json);
            }
            (stub_hash, stdlib, generated, crate_deps)
        } else {
            // Monolithic stub. Remove any split layout left
            // by a previous emit so stale crates cannot be
            // picked up by the oracle/manifest.
            let _ = std::fs::remove_dir_all(out_dir.join("crates"));
            // Key includes the stub signature (header,
            // shape, layouts, cg): a header/wrapper change
            // must not serve a stale cached stub.
            let stub_key = format!(
                "stub_{sig:016x}_{:016x}_{:016x}.rs",
                model.source_hash,
                crate::hash::fast_hash_str(&cg_json)
            );
            let stub_cache = cache_dir.join(&stub_key);
            let stub = if stub_cache.exists() {
                std::fs::read_to_string(&stub_cache)
                    .map_err(|e| format!("read stub cache {}: {e}", stub_cache.display()))?
            } else {
                let stub = emit_stub(render_model, &layouts, &cg, &cache_dir)?;
                std::fs::write(&stub_cache, &stub)
                    .map_err(|e| format!("write stub cache {}: {e}", stub_cache.display()))?;
                stub
            };
            if let Ok(rd) = std::fs::read_dir(&cache_dir) {
                for e in rd.flatten() {
                    let name = e.file_name().to_string_lossy().to_string();
                    if name.starts_with("stub_") && name.ends_with(".rs") && name != stub_key {
                        let _ = std::fs::remove_file(e.path());
                    }
                }
            }
            let stub_hash = crate::hash::fast_hash(stub.as_bytes());
            write_if_changed(&lib_rs, &stub)?;
            let stdlib = stub.contains("ratchet_stdlib");
            let generated = vec![("src/lib.rs".to_string(), stub_hash)];
            let rec = StubRecord {
                sig,
                stub_hash,
                stub_len: stub.len() as u64,
                stdlib,
                prefix: sig_prefix,
                files: sig_files,
                split: false,
                generated: generated.clone(),
                crates: Vec::new(),
            };
            if let Ok(json) = serde_json::to_string(&rec) {
                let _ = write_if_changed(&record_path, &json);
            }
            (stub_hash, stdlib, generated, Vec::new())
        }
    };
    if timing {
        eprintln!("timing stub: {:.3}s (signature {})", t3.elapsed().as_secs_f64(), sig_hit);
    }

    let ratchet_path = ratchet_crate_path();
    let stdlib_path = ratchet_path
        .parent()
        .map(|p| p.join("ratchet-stdlib"))
        .unwrap_or_else(|| ratchet_path.clone());
    let stdlib_dep = if stub_stdlib {
        format!("ratchet-stdlib = {{ path = \"{}\" }}\n", stdlib_path.display())
    } else {
        String::new()
    };
    let abi_path = ratchet_path
        .parent()
        .map(|p| p.join("ratchet-abi"))
        .unwrap_or_else(|| ratchet_path.clone());
    let abi_dep = if has_plain_methods(&model) {
        format!("ratchet-abi = {{ path = \"{}\" }}\n", abi_path.display())
    } else {
        String::new()
    };
    let cargo_toml = if split_crates.is_empty() {
        format!(
            r#"[package]
name = "retire_m0"
version = "0.1.0"
edition = "2021"

[lib]
name = "retire_m0"
path = "src/lib.rs"

# Generated stub: no DWARF in the fast path (token-soup
# line info is useless and debuginfo dominates stub
# build/link time). Override with CARGO_PROFILE_DEV_DEBUG.
[profile.dev]
debug = false

[dependencies]
ratchet = {{ path = "{}" }}
{}{}[workspace]
"#,
            ratchet_path.display(),
            stdlib_dep,
            abi_dep
        )
    } else {
        let members: Vec<String> = split_crates
            .iter()
            .map(|(n, _)| format!("\"crates/{n}\""))
            .collect();
        let mut deps = String::new();
        for (n, _) in &split_crates {
            deps.push_str(&format!("{n} = {{ path = \"crates/{n}\" }}\n"));
        }
        // Per-package incremental overrides: writing
        // incremental artifacts for ~250 generated crates
        // costs ~20% of a clean build (Nova 90s -> 73s with
        // incremental off everywhere), but incremental reuse
        // is what makes a shim edit cheap (the plaincall
        // crate's generic instantiation is ~30s cold, ~4s
        // incremental). Keep incremental only where reuse
        // pays: wrap crates holding plaincall/cl_new generic
        // instantiations, and large module crates whose own
        // recompile is expensive. Everything else (decl,
        // layouts, small modules, cheap wraps) builds
        // without incremental artifacts.
        let mut overrides = String::new();
        if std::env::var_os("RATCHET_FRONTEND_NO_PROFILE_OVERRIDES").is_none() {
            for (n, _) in &split_crates {
                let lib = out_dir.join("crates").join(n).join("src/lib.rs");
                let keep = if n.contains("_wrap") {
                    std::fs::read_to_string(&lib)
                        .map(|t| {
                            t.contains("__cl_plaincall_") || t.contains("__cl_cl_new_")
                        })
                        .unwrap_or(true)
                } else {
                    std::fs::metadata(&lib)
                        .map(|md| md.len() > 256 * 1024)
                        .unwrap_or(true)
                };
                if !keep {
                    overrides.push_str(&format!(
                        "\n[profile.dev.package.{n}]\nincremental = false\n"
                    ));
                }
            }
        }
        format!(
            r#"[package]
name = "retire_m0"
version = "0.1.0"
edition = "2021"

[lib]
name = "retire_m0"
path = "src/lib.rs"

# Generated stub workspace: one crate per module so cargo
# compiles modules in parallel and a shim-body edit only
# recompiles its module crate plus dependents. No DWARF in
# the fast path; override with CARGO_PROFILE_DEV_DEBUG.
# Per-package incremental=false overrides below keep clean
# builds fast while wrap/large crates retain incremental
# reuse for shim edits.
[workspace]
members = [{}]
resolver = "2"

[profile.dev]
debug = false
{}
[dependencies]
ratchet = {{ path = "{}" }}
{}{}{}"#,
            members.join(", "),
            overrides,
            ratchet_path.display(),
            stdlib_dep,
            abi_dep,
            deps
        )
    };
    write_if_changed(&out_dir.join("Cargo.toml"), &cargo_toml)?;

    // Response-file linking: build.rs emits one stable link
    // arg and never reruns on object changes, so a body-only
    // edit (stub byte-identical, one .o changed) relinks the
    // test binary instead of recompiling the stub crate.
    // objects.rsp is rewritten only when the object list
    // changes; emit touches test sources when object contents
    // change (see touch_relink_sources).
    let mut object_names: Vec<String> = Vec::new();
    if let Ok(rd) = std::fs::read_dir(out_dir) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.starts_with("model_") && name.ends_with(".o") {
                object_names.push(name);
            }
        }
    }
    object_names.sort();
    let out_abs = out_dir
        .canonicalize()
        .unwrap_or_else(|_| out_dir.to_path_buf());
    let rsp: String = object_names
        .iter()
        .map(|name| rsp_quote(&out_abs.join(name)))
        .collect::<Vec<_>>()
        .join("\n")
        + if object_names.is_empty() { "" } else { "\n" };
    write_if_changed(&out_dir.join("objects.rsp"), &rsp)?;
    let build_rs = r#"fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let rsp = std::path::Path::new(&manifest_dir).join("objects.rsp");
    println!("cargo:rustc-link-arg=-Wl,@{}", rsp.display());
}
"#;
    write_if_changed(&out_dir.join("build.rs"), build_rs)?;
    if objects_changed {
        touch_relink_sources(out_dir);
    }

    let tb = tests_source(&model);
    write_if_changed(&out_dir.join("tests/m0.rs"), &tb)?;
    let mut objects: Vec<(String, u64)> = Vec::new();
    if let Ok(rd) = std::fs::read_dir(out_dir) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.starts_with("model_") && name.ends_with(".o") {
                if let Ok(md) = e.metadata() {
                    objects.push((name, md.len()));
                }
            }
        }
    }
    objects.sort();
    let manifest = SourceManifest {
        version: MANIFEST_VERSION,
        tree,
        tb: tb_mode,
        paths: path_strings,
        files: model.source_files.clone(),
        generated: {
            let mut g = stub_generated.clone();
            g.push(("Cargo.toml".to_string(), crate::hash::fast_hash(cargo_toml.as_bytes())));
            g.push(("build.rs".to_string(), crate::hash::fast_hash(build_rs.as_bytes())));
            g.push(("objects.rsp".to_string(), crate::hash::fast_hash(rsp.as_bytes())));
            g.push(("tests/m0.rs".to_string(), crate::hash::fast_hash(tb.as_bytes())));
            g
        },
        objects,
        frontend_version: frontend_version(),
    };
    let manifest_json = serde_json::to_string(&manifest)
        .map_err(|e| format!("serialize source manifest: {e}"))?;
    write_if_changed(&cache_dir.join("source_manifest.json"), &manifest_json)?;
    // Resident session: keep the model for body-only-edit
    // reuse on the next emit (exactness checked there).
    crate::model::stash_resident_model(model);
    Ok(())
}

fn tests_source(model: &Model) -> String {
    let has = |n: &str| model.components.contains_key(n);
    let mut s = String::new();
    s.push_str("#[allow(unused_imports)]\nuse ratchet::{bind, Caller, Sim};\n");
    s.push_str("#[allow(unused_imports)]\nuse retire_m0::*;\n");
    if let Some(comp) = model.components.get("RetireSinkCL") {
        if !comp.module_path.is_empty() {
            s.push_str(&format!(
                "#[allow(unused_imports)]\nuse retire_m0::{}::*;\n",
                comp.module_path.join("::")
            ));
        }
    }
    s.push_str("\n");
    if has("RetireSinkCL") {
        s.push_str(
            r#"#[test]
fn retire_sink_m0() {
    let mut sim = Sim::new();
    let sink = sim.add(RetireSinkCL::construct());
    let mut recv = Caller::<RetirePkt, ()>::unbound();
    bind(&mut recv, &sink, RetireSinkCL::recv_ref());
    sim.declare_external(&recv);
    sim.elaborate().expect("elaborate");

    sim.tick_with(|| {
        assert!(recv.try_call(RetirePkt { pc: 0, result: 6, halt: false }).is_some());
    });
    sim.tick_with(|| {
        assert!(recv.try_call(RetirePkt { pc: 1, result: 3, halt: true }).is_some());
    });
    sim.tick_with(|| {});

    assert_eq!(sink.borrow().trace(), vec![(0, 6), (1, 3)]);
    assert!(sink.borrow().halted);
    assert_eq!(sink.borrow().count, 2);
    assert_eq!(sink.borrow().retired_count(), 2);
}

#[test]
#[should_panic(expected = "CL hard error: set() on a valid unconsumed Pending slot (request would be silently overwritten)")]
fn retire_sink_m0_set_on_valid_unconsumed_faults() {
    let mut sink = RetireSinkCL::construct();
    sink.recv(RetirePkt { pc: 0, result: 6, halt: false });
    sink.recv(RetirePkt { pc: 1, result: 3, halt: false });
}
"#,
        );
    }
    if has("FetchCL") && has("SinkFetchCL") {
        s.push_str(
            r#"#[test]
fn fetch_cl_issues_and_redirects() {
    let mut sim = Sim::new();
    let fetch = sim.add(FetchCL::construct(demo_program()));
    let sink = sim.add(SinkFetchCL::construct());
    bind(&mut fetch.borrow_mut().send, &sink, SinkFetchCL::recv_ref());
    let mut redirect = Caller::<u32, ()>::unbound();
    bind(&mut redirect, &fetch, FetchCL::redirect_ref());
    sim.declare_external(&redirect);
    sim.elaborate().expect("elaborate");

    sim.tick();
    assert_eq!(fetch.borrow().pc, 0);
    assert!(fetch.borrow().pc_next.valid());
    assert_eq!(fetch.borrow().pc_next.peek(), 1);
    assert!(sink.borrow().got.valid());
    assert_eq!(sink.borrow().got.peek().pc, 0);
    assert_eq!(sink.borrow().count, 0);

    sim.tick();
    assert_eq!(fetch.borrow().pc, 1);
    assert_eq!(fetch.borrow().issued, 1);
    assert_eq!(sink.borrow().count, 1);
    assert_eq!(sink.borrow().got.peek().pc, 1);

    assert!(redirect.try_call(12).is_some());
    sim.tick();
    assert_eq!(fetch.borrow().pc, 2);
    assert_eq!(sink.borrow().count, 2);
    assert_eq!(fetch.borrow().pc_next.peek(), 12);
    assert!(fetch.borrow().need_fresh_next.valid());
    assert!(fetch.borrow().need_fresh_next.peek());

    sim.tick();
    assert_eq!(fetch.borrow().pc, 12);
    assert!(fetch.borrow().need_fresh);
    assert_eq!(sink.borrow().got.peek().pc, 12);
    assert!(sink.borrow().got.peek().fresh);
    assert!(!fetch.borrow().need_fresh_next.peek());
}

#[test]
fn fetch_cl_halt() {
    let mut imem = [Instr { op: Op::Addi, rd: 0, rs1: 0, rs2: 0, imm: 0, target: 0 }; PROG_LEN];
    imem[0] = Instr { op: Op::Halt, rd: 0, rs1: 1, rs2: 0, imm: 0, target: 0 };
    let mut sim = Sim::new();
    let fetch = sim.add(FetchCL::construct(imem));
    let sink = sim.add(SinkFetchCL::construct());
    bind(&mut fetch.borrow_mut().send, &sink, SinkFetchCL::recv_ref());
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert!(!fetch.borrow().halted);
    assert!(fetch.borrow().halted_next.valid());
    assert!(fetch.borrow().halted_next.peek());
    sim.tick();
    assert!(fetch.borrow().halted);
    assert_eq!(sink.borrow().count, 1);
    assert_eq!(fetch.borrow().pc, 1);
    sim.tick();
    assert_eq!(sink.borrow().count, 1);
    assert_eq!(fetch.borrow().pc, 1);
}
"#,
        );
    }
    if has("FetchCL") && has("LimitedSinkFetchCL") {
        s.push_str(
            r#"#[test]
fn fetch_cl_stall() {
    let mut sim = Sim::new();
    let fetch = sim.add(FetchCL::construct(demo_program()));
    let sink = sim.add(LimitedSinkFetchCL::construct());
    bind(&mut fetch.borrow_mut().send, &sink, LimitedSinkFetchCL::recv_ref());
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert!(sink.borrow().got.valid());
    sim.tick();
    assert_eq!(sink.borrow().count, 1);
    assert_eq!(fetch.borrow().stall_cycles, 0);
    assert!(fetch.borrow().stall_cycles_next.valid());
    assert_eq!(fetch.borrow().stall_cycles_next.peek(), 1);
    sim.tick();
    assert_eq!(fetch.borrow().stall_cycles, 1);
    assert_eq!(fetch.borrow().pc, 1);
    assert_eq!(fetch.borrow().stall_cycles_next.peek(), 2);
}
"#,
        );
    }
    if has("DecodeCL") && has("SourceFetchCL") && has("SinkDecCL") {
        s.push_str(
            r#"#[test]
fn decode_cl_forwards_and_holds() {
    let mut sim = Sim::new();
    let decode = sim.add(DecodeCL::construct());
    let source = sim.add(SourceFetchCL::construct());
    let sink = sim.add(SinkDecCL::construct());
    bind(&mut decode.borrow_mut().deq_in, &source, SourceFetchCL::deq_ref());
    bind(&mut decode.borrow_mut().send, &sink, SinkDecCL::recv_ref());
    sim.elaborate().expect("elaborate");

    sim.tick();
    assert_eq!(source.borrow().pc, 0);
    assert_eq!(decode.borrow().forwarded, 0);
    assert!(decode.borrow().forwarded_next.valid());
    assert_eq!(decode.borrow().forwarded_next.peek(), 1);
    assert!(sink.borrow().got.valid());
    assert_eq!(sink.borrow().got.peek().pc, 0);
    assert_eq!(sink.borrow().got.peek().latency, 1);

    source.borrow_mut().pc = 1;
    sim.tick();
    assert_eq!(decode.borrow().forwarded, 1);
    assert_eq!(sink.borrow().count, 1);
    assert_eq!(sink.borrow().got.peek().pc, 1);

    decode.borrow_mut().held.set(DecPkt {
        pc: 99,
        instr: Instr { op: Op::Addi, rd: 1, rs1: 0, rs2: 0, imm: 6, target: 0 },
        fresh: true,
        latency: 1,
    });
    sim.tick();
    assert_eq!(decode.borrow().forwarded, 2);
    assert_eq!(sink.borrow().count, 2);
    assert_eq!(sink.borrow().got.peek().pc, 99);
    assert!(decode.borrow().held.valid());
    assert!(decode.borrow().held.consumed());
    source.borrow_mut().pc = 2;
    sim.tick();
    assert_eq!(decode.borrow().forwarded, 3);
    assert_eq!(sink.borrow().count, 3);
    assert!(!decode.borrow().held.valid());
    assert_eq!(sink.borrow().got.peek().pc, 2);
}
"#,
        );
    }
    if has("DecodeCL") && has("SourceDivCL") && has("SinkDecCL") {
        s.push_str(
            r#"#[test]
fn decode_cl_div_latency() {
    let mut sim = Sim::new();
    let decode = sim.add(DecodeCL::construct());
    let source = sim.add(SourceDivCL::construct());
    let sink = sim.add(SinkDecCL::construct());
    bind(&mut decode.borrow_mut().deq_in, &source, SourceDivCL::deq_ref());
    bind(&mut decode.borrow_mut().send, &sink, SinkDecCL::recv_ref());
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert!(sink.borrow().got.valid());
    assert_eq!(sink.borrow().got.peek().latency, DIV_LATENCY);
    assert_eq!(sink.borrow().got.peek().instr.op, Op::Div);
}
"#,
        );
    }
    if has("DecodeCL") && has("SourceFetchCL") && has("LimitedSinkDecCL") {
        s.push_str(
            r#"#[test]
fn decode_cl_stall_and_hold() {
    let mut sim = Sim::new();
    let decode = sim.add(DecodeCL::construct());
    let source = sim.add(SourceFetchCL::construct());
    let sink = sim.add(LimitedSinkDecCL::construct());
    bind(&mut decode.borrow_mut().deq_in, &source, SourceFetchCL::deq_ref());
    bind(&mut decode.borrow_mut().send, &sink, LimitedSinkDecCL::recv_ref());
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert!(sink.borrow().got.valid());
    source.borrow_mut().pc = 1;
    sim.tick();
    assert_eq!(sink.borrow().count, 1);
    assert!(decode.borrow().held.valid());
    assert_eq!(decode.borrow().held.peek().pc, 1);
    assert_eq!(decode.borrow().stall_cycles, 0);
    assert!(decode.borrow().stall_cycles_next.valid());
    assert_eq!(decode.borrow().stall_cycles_next.peek(), 1);
    sim.tick();
    assert_eq!(decode.borrow().stall_cycles, 1);
    assert_eq!(decode.borrow().stall_cycles_next.peek(), 2);
    assert!(decode.borrow().held.valid());
    assert_eq!(decode.borrow().held.peek().pc, 1);
}
"#,
        );
    }
    if has("PoisonGhostCL") {
        s.push_str(
            r#"#[test]
fn poison_and_ghost() {
    let mut sim = Sim::new();
    let comp = sim.add(PoisonGhostCL::construct());
    let mut put = Caller::<u32, ()>::unbound();
    bind(&mut put, &comp, PoisonGhostCL::put_ref());
    let mut get = Caller::<(), u32>::unbound();
    bind(&mut get, &comp, PoisonGhostCL::get_ref());
    sim.declare_external(&put);
    sim.declare_external(&get);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(put.try_call(42).is_some());
    });
    sim.tick();
    assert_eq!(comp.borrow().cell.get(), 42);
    assert_eq!(comp.borrow().reads, 1);
    assert_eq!(comp.borrow().hist, 1);
    assert_eq!(get.try_call(()), Some(42));
}

#[test]
#[should_panic(expected = "CL hard error: read of uninit state before any write (poison)")]
fn poison_uninit_faults() {
    let c = PoisonGhostCL::construct();
    let _ = c.get();
}
"#,
        );
    }
    if has("DecodeCL") && has("SourceFetchCL") && has("SinkDecCL") {
        s.push_str(
            r#"#[test]
#[should_panic(expected = "attempt to add with overflow")]
fn decode_cl_forwarded_overflow_faults() {
    let mut sim = Sim::new();
    let decode = sim.add(DecodeCL::construct());
    let source = sim.add(SourceFetchCL::construct());
    let sink = sim.add(SinkDecCL::construct());
    bind(&mut decode.borrow_mut().deq_in, &source, SourceFetchCL::deq_ref());
    bind(&mut decode.borrow_mut().send, &sink, SinkDecCL::recv_ref());
    sim.elaborate().expect("elaborate");
    decode.borrow_mut().forwarded = u64::MAX;
    sim.tick();
}
"#,
        );
    }
    if has("ExecuteCL") && has("SourceDecCL") && has("RetireSinkCL") && has("RedirectSinkCL") {
        s.push_str(
            r#"#[test]
fn execute_cl_retires_and_writes_back() {
    let mut sim = Sim::new();
    let execute = sim.add(ExecuteCL::construct());
    let source = sim.add(SourceDecCL::construct());
    let sink = sim.add(RetireSinkCL::construct());
    let redirect = sim.add(RedirectSinkCL::construct());
    bind(&mut execute.borrow_mut().deq_in, &source, SourceDecCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &redirect, RedirectSinkCL::recv_ref());
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert_eq!(execute.borrow().completed, 0);
    assert!(execute.borrow().regs_next.valid());
    assert_eq!(execute.borrow().regs_next.peek()[3], 0);
    assert!(sink.borrow().req.valid());
    assert_eq!(sink.borrow().req.peek().pc, 0);
    assert_eq!(sink.borrow().req.peek().result, 0);
    assert!(!sink.borrow().req.peek().halt);
    source.borrow_mut().pc = 1;
    sim.tick();
    assert_eq!(execute.borrow().completed, 1);
    assert_eq!(sink.borrow().count, 1);
    assert_eq!(sink.borrow().trace(), vec![(0, 0)]);
    assert_eq!(sink.borrow().req.peek().pc, 1);
    source.borrow_mut().pc = 2;
    sim.tick();
    assert_eq!(execute.borrow().completed, 2);
    assert_eq!(sink.borrow().trace(), vec![(0, 0), (1, 0)]);
}

#[test]
fn execute_cl_div_multicycle() {
    let mut sim = Sim::new();
    let execute = sim.add(ExecuteCL::construct());
    let source = sim.add(SourceDivDecCL::construct());
    let sink = sim.add(RetireSinkCL::construct());
    let redirect = sim.add(RedirectSinkCL::construct());
    bind(&mut execute.borrow_mut().deq_in, &source, SourceDivDecCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &redirect, RedirectSinkCL::recv_ref());
    execute.borrow_mut().regs[1] = 9;
    execute.borrow_mut().regs[2] = 3;
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert!(execute.borrow().cur.valid());
    assert_eq!(execute.borrow().cur.peek().pc, 0);
    assert_eq!(execute.borrow().div_rem, 0);
    assert!(execute.borrow().div_rem_next.valid());
    assert_eq!(execute.borrow().div_rem_next.peek(), 5);
    assert!(!sink.borrow().req.valid());
    for expected in [5u32, 4, 3, 2] {
        sim.tick();
        assert_eq!(execute.borrow().div_rem, expected);
        assert!(!sink.borrow().req.valid());
    }
    sim.tick();
    assert_eq!(execute.borrow().div_rem, 1);
    assert!(execute.borrow().cur.valid());
    assert!(execute.borrow().cur.consumed());
    assert!(execute.borrow().regs_next.valid());
    assert_eq!(execute.borrow().regs_next.peek()[4], 3);
    assert!(sink.borrow().req.valid());
    assert_eq!(sink.borrow().req.peek().pc, 0);
    assert_eq!(sink.borrow().req.peek().result, 3);
    source.borrow_mut().pc = 1;
    sim.tick();
    assert_eq!(execute.borrow().regs[4], 3);
    assert_eq!(sink.borrow().trace(), vec![(0, 3)]);
    assert_eq!(execute.borrow().completed, 1);
    assert!(execute.borrow().cur.valid());
    assert_eq!(execute.borrow().cur.peek().pc, 1);
}

#[test]
fn execute_cl_branch_redirects_and_flushes() {
    let mut sim = Sim::new();
    let execute = sim.add(ExecuteCL::construct());
    let source = sim.add(SourceBranchDecCL::construct());
    let sink = sim.add(RetireSinkCL::construct());
    let redirect = sim.add(RedirectSinkCL::construct());
    bind(&mut execute.borrow_mut().deq_in, &source, SourceBranchDecCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &redirect, RedirectSinkCL::recv_ref());
    execute.borrow_mut().regs[1] = 5;
    execute.borrow_mut().regs[2] = 5;
    sim.elaborate().expect("elaborate");
    sim.tick();
    assert!(!execute.borrow().flushing);
    assert!(execute.borrow().flushing_next.valid());
    assert!(execute.borrow().flushing_next.peek());
    assert!(redirect.borrow().got.valid());
    assert_eq!(redirect.borrow().got.peek(), 12);
    assert!(sink.borrow().req.valid());
    assert_eq!(sink.borrow().req.peek().pc, 0);
    assert_eq!(sink.borrow().req.peek().result, 1);
    assert!(!sink.borrow().req.peek().halt);
    source.borrow_mut().sent = 1;
    sim.tick();
    assert!(execute.borrow().flushing);
    assert_eq!(redirect.borrow().last, 12);
    assert_eq!(redirect.borrow().count, 1);
    assert_eq!(sink.borrow().trace(), vec![(0, 1)]);
    assert_eq!(execute.borrow().dropped, 0);
    assert!(execute.borrow().dropped_next.valid());
    assert_eq!(execute.borrow().dropped_next.peek(), 1);
    sim.tick();
    assert_eq!(execute.borrow().dropped, 1);
    assert_eq!(execute.borrow().dropped_next.peek(), 2);
}

#[test]
#[should_panic(expected = "retire sink must always accept (its slot is consumed in COMMIT)")]
fn execute_cl_assert_fault() {
    let mut sim = Sim::new();
    let execute = sim.add(ExecuteCL::construct());
    let source = sim.add(SourceDecCL::construct());
    let sink = sim.add(RetireSinkCL::construct());
    let redirect = sim.add(RedirectSinkCL::construct());
    bind(&mut execute.borrow_mut().deq_in, &source, SourceDecCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &redirect, RedirectSinkCL::recv_ref());
    sim.elaborate().expect("elaborate");
    execute.borrow_mut().up_exec();
    execute.borrow_mut().cur.set(DecPkt {
        pc: 1,
        instr: Instr { op: Op::Add, rd: 3, rs1: 1, rs2: 2, imm: 0, target: 0 },
        fresh: true,
        latency: 1,
    });
    execute.borrow_mut().up_exec();
}

#[test]
#[should_panic(expected = "attempt to divide by zero")]
fn execute_cl_div_zero_faults() {
    let mut sim = Sim::new();
    let execute = sim.add(ExecuteCL::construct());
    let source = sim.add(SourceDecCL::construct());
    let sink = sim.add(RetireSinkCL::construct());
    let redirect = sim.add(RedirectSinkCL::construct());
    bind(&mut execute.borrow_mut().deq_in, &source, SourceDecCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &redirect, RedirectSinkCL::recv_ref());
    sim.elaborate().expect("elaborate");
    execute.borrow_mut().regs[1] = 9;
    execute.borrow_mut().regs[2] = 0;
    execute.borrow_mut().div_rem = 1;
    execute.borrow_mut().cur.set(DecPkt {
        pc: 0,
        instr: Instr { op: Op::Div, rd: 4, rs1: 1, rs2: 2, imm: 0, target: 0 },
        fresh: true,
        latency: 6,
    });
    execute.borrow_mut().up_exec();
}

#[test]
#[should_panic(expected = "index out of bounds: the len is 8")]
fn execute_cl_oob_faults() {
    let mut sim = Sim::new();
    let execute = sim.add(ExecuteCL::construct());
    let source = sim.add(SourceDecCL::construct());
    let sink = sim.add(RetireSinkCL::construct());
    let redirect = sim.add(RedirectSinkCL::construct());
    bind(&mut execute.borrow_mut().deq_in, &source, SourceDecCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &redirect, RedirectSinkCL::recv_ref());
    sim.elaborate().expect("elaborate");
    execute.borrow_mut().cur.set(DecPkt {
        pc: 0,
        instr: Instr { op: Op::Add, rd: 3, rs1: 99, rs2: 2, imm: 0, target: 0 },
        fresh: true,
        latency: 1,
    });
    execute.borrow_mut().up_exec();
}
"#,
        );
    }
    if has("LfsrTopCL") && has("PrimLfsrCL") {
        s.push_str(
            r#"#[test]
fn lfsr_generic_payload_and_pure_helper() {
    let mut sim = Sim::new();
    let top = LfsrTopCL::construct(&mut sim);
    let step = top.borrow().step.clone();
    let state_out = top.borrow().state_out.clone();
    sim.declare_external(&step);
    sim.declare_external(&state_out);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(step
            .try_call(LfsrInputs {
                seed_en: false,
                seed: ratchet::Bits::<8>::from_u64(0),
                en: true,
                entropy: ratchet::Bits::<8>::from_u64(0),
            })
            .is_some());
    });
    sim.tick();
    let mut got = None;
    sim.tick_with(|| {
        got = state_out.try_call(());
    });
    assert!(got.is_some());
    assert_ne!(got.unwrap().to_u64(), 0);
}
"#,
        );
    }
    if has("ParamTopCL") && has("ParamRegFileCL") {
        s.push_str(
            r#"#[test]
fn param_regfile_bits_tuple_mod() {
    let mut sim = Sim::new();
    let top = ParamTopCL::construct(&mut sim);
    let write8 = top.borrow().write8.clone();
    let read8 = top.borrow().read8.clone();
    sim.declare_external(&write8);
    sim.declare_external(&read8);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(write8.try_call((2, ratchet::Bits::<8>::from_u64(0xab))).is_some());
    });
    sim.tick();
    let mut got = None;
    sim.tick_with(|| {
        got = read8.try_call(2);
    });
    assert_eq!(got.map(|b| b.to_u64()), Some(0xab));
}
"#,
        );
    }
    if has("BitsFifoTopCL") && has("PrimFifoSyncCL") {
        s.push_str(
            r#"#[test]
fn bits_fifo_bits_and_batch() {
    let mut sim = Sim::new();
    let top = BitsFifoTopCL::construct(&mut sim);
    let enq = top.borrow().enq.clone();
    let deq = top.borrow().deq.clone();
    let rvalid = top.borrow().rvalid.clone();
    let rdata = top.borrow().rdata.clone();
    let depth = top.borrow().depth.clone();
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&rvalid);
    sim.declare_external(&rdata);
    sim.declare_external(&depth);
    sim.elaborate().expect("elaborate");
    sim.tick();
    sim.tick_with(|| {
        assert!(enq.try_call(ratchet::Bits::<8>::from_u64(0xab)).is_some());
    });
    sim.tick();
    let mut valid = None;
    let mut data = None;
    let mut d = None;
    sim.tick_with(|| {
        valid = rvalid.try_call(());
        data = rdata.try_call(());
        d = depth.try_call(());
    });
    assert_eq!(valid, Some(true));
    assert_eq!(data.map(|b| b.to_u64()), Some(0xab));
    assert_eq!(d, Some(1));
    let mut popped = None;
    sim.tick_with(|| {
        popped = deq.try_call(());
    });
    assert_eq!(popped.map(|b| b.to_u64()), Some(0xab));
}
"#,
        );
    }
    if has("FifoTopCL") && has("CcFifoCL") {
        s.push_str(
            r#"#[test]
fn fifo_batch_poison_drain() {
    let mut sim = Sim::new();
    let top = FifoTopCL::construct(&mut sim);
    let enq = top.borrow().enq.clone();
    let deq = top.borrow().deq.clone();
    let peek = top.borrow().peek.clone();
    let usage = top.borrow().usage.clone();
    let empty = top.borrow().empty.clone();
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&peek);
    sim.declare_external(&usage);
    sim.declare_external(&empty);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(enq.try_call(11).is_some());
    });
    sim.tick();
    let mut got = None;
    sim.tick_with(|| {
        got = peek.try_call(());
    });
    assert_eq!(got, Some(11));
    let mut popped = None;
    sim.tick_with(|| {
        popped = deq.try_call(());
    });
    assert_eq!(popped, Some(11));
    sim.tick();
    let mut u = None;
    let mut e = None;
    sim.tick_with(|| {
        u = usage.try_call(());
        e = empty.try_call(());
    });
    assert_eq!(u, Some(0));
    assert_eq!(e, Some(true));
}
"#,
        );
    }
    if has("ArbTopCL") && has("ArbiterCL") && has("SinkCL") {
        s.push_str(
            r#"#[test]
fn arbiter_vec_while_match() {
    let mut sim = Sim::new();
    let top = ArbTopCL::construct(&mut sim);
    let recv0 = top.borrow().recv0.clone();
    let sink = top.borrow().sink.clone();
    sim.declare_external(&recv0);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(recv0.try_call(42).is_some());
    });
    sim.tick();
    assert_eq!(sink.borrow().received(), vec![42]);
}
"#,
        );
    }
    if has("DelayTopCL") && has("DelayPipeDeqCL") {
        s.push_str(
            r#"#[test]
fn delay_pipe_vec_and_while() {
    let mut sim = Sim::new();
    let top = DelayTopCL::construct(&mut sim);
    let enq = top.borrow().enq.clone();
    let deq = top.borrow().deq.clone();
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(enq.try_call(7).is_some());
    });
    for _ in 0..3 {
        sim.tick();
    }
    let mut got = None;
    sim.tick_with(|| {
        got = deq.try_call(());
    });
    assert_eq!(got, Some(7));
}
"#,
        );
    }
    if has("TopCL") && has("BypassQueueCL") && has("IncrStage") && has("SourceCL") {
        s.push_str(
            r#"#[test]
fn hierarchy_top_ticked_from_testbench_closure() {
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 40, 3);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    sim.elaborate().expect("elaborate");
    let mut received = Vec::new();
    for _ in 0..20 {
        sim.tick_with(|| {
            if let Some(v) = send.try_call(()) {
                received.push(v);
            }
        });
        if received.len() == 3 {
            break;
        }
    }
    assert_eq!(received, vec![41, 42, 43]);
}
"#,
        );
    }
    if has("TopPipelineCL") && has("RetireSinkCL") && has("FetchCL") && has("ExecuteCL") {
        s.push_str(
            r#"#[test]
fn pipeline_end_to_end_exact_trace_and_cycles() {
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    let sink = top.borrow().sink.clone();
    let fetch = top.borrow().fetch.clone();
    let execute = top.borrow().execute.clone();
    let mut cycles = 0u64;
    loop {
        cycles += 1;
        assert!(
            cycles <= 200,
            "program did not retire fully within 200 cycles; trace so far: {:?}",
            sink.borrow().trace()
        );
        sim.tick_with(|| {
            let _ = status.try_call(());
        });
        if sink.borrow().halted {
            break;
        }
    }
    assert_eq!(
        sink.borrow().trace(),
        vec![
            (0, 6), (1, 3), (2, 9), (3, 3), (4, 7), (5, 14), (6, 0), (7, 15),
            (8, 12), (9, 1), (12, 20), (13, 23), (14, 9), (15, 9),
        ]
    );
    assert_eq!(cycles, 23, "exact cycle count");
    assert_eq!(fetch.borrow().stall_cycles, 3);
    assert_eq!(execute.borrow().regs, [0, 20, 23, 9, 3, 7, 14, 12]);
    assert_eq!(execute.borrow().dropped, 2);
}
"#,
        );
    }
    if has("FaultCL") {
        s.push_str(
            r#"#[test]
fn fault_messages_exact_alpha() {
    let mut c = FaultCL::construct();
    assert_eq!(c.alpha(3), 3);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| c.alpha(0)));
    let e = r.unwrap_err();
    let msg = e.downcast_ref::<String>().cloned()
        .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
    assert_eq!(msg.as_deref(), Some("fault alpha"));
}

#[test]
fn fault_messages_exact_beta() {
    let mut c = FaultCL::construct();
    assert_eq!(c.beta(3), 3);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| c.beta(0)));
    let e = r.unwrap_err();
    let msg = e.downcast_ref::<String>().cloned()
        .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
    assert_eq!(msg.as_deref(), Some("fault beta"));
}

#[test]
fn fault_messages_exact_gamma() {
    let mut c = FaultCL::construct();
    assert_eq!(c.gamma(3), 3);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| c.gamma(0)));
    let e = r.unwrap_err();
    let msg = e.downcast_ref::<String>().cloned()
        .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
    assert_eq!(msg.as_deref(), Some("fault gamma"));
}
"#,
        );
    }
    if has("ConstPatCL") {
        // Lowercase const patterns match the const value, not
        // bind: a binding arm would match every scrutinee and
        // return its arm value for all inputs below.
        s.push_str(
            r#"#[test]
fn lowercase_const_patterns_match_value_not_binding() {
    let mut c = ConstPatCL::construct();
    // Guard + or-pattern (body sees the const, not scrutinee)
    // + pure-submodule const.
    assert_eq!(c.classify(7), 100);
    assert_eq!(c.classify(9), 7);
    assert_eq!(c.classify(1), 7);
    assert_eq!(c.classify(11), 110);
    assert_eq!(c.classify(0), 1);
    assert_eq!(c.classify(3), 1);
    // Imported, duplicate-name qualified, commit action.
    c.recv(7); c.up(); assert_eq!(c.result, 100);
    c.recv(9); c.up(); assert_eq!(c.result, 90);
    c.recv(1); c.up(); assert_eq!(c.result, 10);
    c.recv(2); c.up(); assert_eq!(c.result, 20);
    c.recv(0); c.up(); assert_eq!(c.result, 1);
    // Nested tuple, range bounds, block const, if-let,
    // associated const, shadow-module binding.
    assert_eq!(c.classify2(7), 101);
    assert_eq!(c.classify2(20), 50);
    assert_eq!(c.classify2(29), 50);
    assert_eq!(c.classify2(30), 31);
    assert_eq!(c.classify2(33), 60);
    assert_eq!(c.classify2(44), 70);
    assert_eq!(c.classify2(5), 6);
    assert_eq!(c.classify2(0), 1);
    // Bool const, negative range bound, let-else.
    assert_eq!(c.classify3(7, true, -5), 111);
    assert_eq!(c.classify3(0, false, 1), 0);
    assert_eq!(c.classify3(7, false, 0), 110);
    assert_eq!(c.classify3(3, true, -1), 11);
}
"#,
        );
    }
    if has("NestedPatCL") {
        // Nested testing subpatterns must be guarded by the
        // outer variant test: field extraction returns null
        // for a non-matching variant, so evaluating e.g.
        // `Vm { op: LsOp::Load, .. }` against an `Alu`
        // scrutinee dereferenced null (Nova snapshot_word).
        s.push_str(
            r#"#[test]
fn nested_variant_patterns_guarded_by_outer_variant() {
    let mut c = NestedPatCL::construct();
    assert_eq!(c.classify(0), 6);
    assert_eq!(c.classify(1), 108);
    assert_eq!(c.classify(2), 202);
    assert_eq!(c.classify(3), 303);
    assert_eq!(c.classify(4), 403);
    assert_eq!(c.classify(5), 510);
    assert_eq!(c.classify(6), 609);
    assert_eq!(c.classify(9), 612);
    c.recv(2); c.up(); assert_eq!(c.result, 202);
    c.recv(6); c.up(); assert_eq!(c.result, 609);
}
"#,
        );
    }
    s
}


/// Batch 5b differential: frontend-derived action
/// summaries/guards (model ActionDef) vs the derive
/// expansion's registration tokens, for every supported
/// cl_impl in the model. Latency registrations build their
/// summary in a variable (derived + synthetic state field),
/// so they are counted but not token-compared here; the
/// synthetic-field rule is unit-checked in ratchet-derive.
pub fn summary_differential(
    paths: &[&Path],
    tree: bool,
    tb: bool,
) -> Result<String, String> {
    let cache_dir = std::env::temp_dir().join("ratchet-frontend-wasm-cache");
    let _ = std::fs::create_dir_all(&cache_dir);
    let model = crate::model::parse_model_cached(paths, tree, tb, &cache_dir)?;
    let model = if model.body_lookup_failed {
        crate::model::parse_model_full_cached(paths, tree, tb, &cache_dir)?
    } else {
        model
    };
    use syn::visit::Visit;
    struct RegCalls {
        // (method, name, summary_tokens, guard_tokens, vis_tokens, family)
        calls: Vec<(String, String, String, Option<String>, Option<String>, Option<bool>)>,
        guards: std::collections::BTreeMap<String, String>,
    }
    impl<'ast> Visit<'ast> for RegCalls {
        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            let method = node.method.to_string();
            if (method == "action" || method == "method")
                && matches!(&*node.receiver, syn::Expr::Path(p) if p.path.is_ident("reg"))
            {
                let args: Vec<&syn::Expr> = node.args.iter().collect();
                let name = match args.get(1) {
                    Some(syn::Expr::Lit(l)) => match &l.lit {
                        syn::Lit::Str(s) => Some(s.value()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(name) = name {
                    let tok = |e: Option<&&syn::Expr>| {
                        e.map(|e| e.to_token_stream().to_string())
                    };
                    if method == "action" {
                        self.calls.push((
                            method,
                            name,
                            tok(args.get(3)).unwrap_or_default(),
                            None,
                            None,
                            None,
                        ));
                    } else {
                        let family = match args.get(5) {
                            Some(syn::Expr::Lit(l)) => match &l.lit {
                                syn::Lit::Bool(b) => Some(b.value),
                                _ => None,
                            },
                            _ => None,
                        };
                        self.calls.push((
                            method,
                            name,
                            tok(args.get(2)).unwrap_or_default(),
                            tok(args.get(3)),
                            tok(args.get(4)),
                            family,
                        ));
                    }
                }
            }
            syn::visit::visit_expr_method_call(self, node);
        }
        fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
            let name = node.sig.ident.to_string();
            if let Some(action) = name.strip_prefix("__cl_guard_") {
                // Body: descriptor/check ref stmts, then the
                // guard expression as the tail.
                // Guard fn body is `{ refs; guard }` (refs =
                // descriptor/check `let _ = ...;` stmts), or
                // the bare guard/`true`. A block guard stays
                // a block: unwrap only the refs wrapper.
                let stmts = &node.block.stmts;
                let tail = match stmts.last() {
                    Some(syn::Stmt::Expr(syn::Expr::Block(b), _))
                        if stmts.len() == 1 =>
                    {
                        b.block.stmts.last().map(|s| match s {
                            syn::Stmt::Expr(e, _) => {
                                e.to_token_stream().to_string()
                            }
                            other => other.to_token_stream().to_string(),
                        })
                    }
                    Some(syn::Stmt::Expr(e, _)) => {
                        Some(e.to_token_stream().to_string())
                    }
                    Some(other) => Some(other.to_token_stream().to_string()),
                    None => None,
                };
                if let Some(tail) = tail {
                    self.guards.insert(action.to_string(), tail);
                }
            }
            syn::visit::visit_impl_item_fn(self, node);
        }
    }
    let mut compared = 0usize;
    let mut latency_skipped = 0usize;
    let mut mismatches: Vec<String> = Vec::new();
    for imp in &model.cl_impls {
        let comp_name = match &*imp.self_ty {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => continue,
        };
        let Some(comp) = model.components.get(&comp_name) else {
            continue;
        };
        // Materialize bodies for the derive expansion.
        let mut imp2 = imp.clone();
        imp2.attrs.retain(|a| {
            !a.path()
                .segments
                .last()
                .map(|s| s.ident == "cl_impl")
                .unwrap_or(false)
        });
        for ii in &mut imp2.items {
            let syn::ImplItem::Fn(f) = ii else { continue };
            if !f.block.stmts.is_empty() {
                continue;
            }
            let pos = f.sig.ident.span().start();
            let key = (f.sig.ident.to_string(), pos.line, pos.column);
            if let Some(entries) = model.bodies.get(&key) {
                let entry = entries
                    .iter()
                    .find(|e| e.container == comp_name)
                    .or_else(|| entries.first());
                if let Some(entry) = entry {
                    if let Ok(block) = entry.info.materialize() {
                        f.block = block;
                    }
                }
            }
        }
        let expanded = match ratchet_derive::expand_impl(&imp2) {
            Ok(ts) => ts,
            Err(e) => {
                // Agreement if the frontend recorded the
                // same derivation failure.
                if comp.actions.iter().all(|a| a.summary_error.is_some()) {
                    continue;
                }
                mismatches.push(format!("{comp_name}: derive expansion failed: {e}"));
                continue;
            }
        };
        let file: syn::File = syn::parse2(expanded)
            .map_err(|e| format!("{comp_name}: parse expanded impl: {e}"))?;
        let mut reg = RegCalls { calls: Vec::new(), guards: Default::default() };
        reg.visit_file(&file);
        for (method, name, summary_tok, guard_tok, vis_tok, family) in &reg.calls {
            let Some(action) = comp.actions.iter().find(|a| &a.name == name) else {
                mismatches.push(format!("{comp_name}::{name}: no frontend action"));
                continue;
            };
            if action.kind == crate::model::ActionKind::Latency {
                latency_skipped += 1;
                continue;
            }
            compared += 1;
            if let Some(e) = &action.summary_error {
                mismatches.push(format!("{comp_name}::{name}: frontend summary_error: {e}"));
                continue;
            }
            let want = action.summary.summary_tokens().to_string();
            if &want != summary_tok {
                mismatches.push(format!(
                    "{comp_name}::{name}: summary mismatch\n  frontend: {want}\n  derive:   {summary_tok}"
                ));
            }
            if method == "method" {
                // No guard: derive registers Summary::new()
                // directly instead of the block form.
                let want_guard = if action.guard.is_none() {
                    ":: ratchet :: Summary :: new ()".to_string()
                } else {
                    action.guard_summary.summary_tokens().to_string()
                };
                if guard_tok.as_deref() != Some(want_guard.as_str()) {
                    mismatches.push(format!(
                        "{comp_name}::{name}: guard summary mismatch\n  frontend: {want_guard}\n  derive:   {}",
                        guard_tok.as_deref().unwrap_or("<none>")
                    ));
                }
                let want_vis = match &action.callee_vis {
                    Some(v) if v == "bypass" => {
                        ":: std :: option :: Option :: Some (:: ratchet :: Vis :: Bypass)"
                            .to_string()
                    }
                    Some(_) => {
                        ":: std :: option :: Option :: Some (:: ratchet :: Vis :: Pipe)"
                            .to_string()
                    }
                    None => ":: std :: option :: Option :: None".to_string(),
                };
                if vis_tok.as_deref() != Some(want_vis.as_str()) {
                    mismatches.push(format!(
                        "{comp_name}::{name}: vis mismatch frontend={want_vis} derive={}",
                        vis_tok.as_deref().unwrap_or("<none>")
                    ));
                }
                if *family != Some(action.family) {
                    mismatches.push(format!(
                        "{comp_name}::{name}: family mismatch frontend={} derive={family:?}",
                        action.family
                    ));
                }
                // Guard expression vs __cl_guard_<name> tail.
                let want_guard_expr = match &action.guard {
                    Some(g) => g.to_token_stream().to_string(),
                    None => "true".to_string(),
                };
                match reg.guards.get(name) {
                    Some(got) if got == &want_guard_expr => {}
                    Some(got) => mismatches.push(format!(
                        "{comp_name}::{name}: guard expr mismatch\n  frontend: {want_guard_expr}\n  derive:   {got}"
                    )),
                    None => mismatches.push(format!(
                        "{comp_name}::{name}: no derive guard fn"
                    )),
                }
            }
        }
    }
    let mut out = format!(
        "summary-differential: {compared} actions compared, {latency_skipped} latency skipped, {} mismatches",
        mismatches.len()
    );
    for m in mismatches.iter().take(20) {
        out.push_str(&format!("\n{m}"));
    }
    if mismatches.is_empty() {
        Ok(out)
    } else {
        Err(out)
    }
}

/// Batch 5b/5c differential: frontend structured
/// registration metadata (ratchet-derive
/// `derive_component_registration` /
/// `derive_interface_contracts`, attached to ComponentDef
/// and exported in the sidecar) vs the derive expansion's
/// registration tokens — `reg.comp` name/synth, the
/// `FieldInfo` table, `reg.caller_field` / `reg.probe` /
/// `reg.interfaces` calls, reset/auto-commit/clear hook
/// bodies rendered from the structured hook ops,
/// `reg.latency` contracts, and interface
/// `ContractInfo::new` bounds.
pub fn registration_differential(
    paths: &[&Path],
    tree: bool,
    tb: bool,
) -> Result<String, String> {
    let cache_dir = std::env::temp_dir().join("ratchet-frontend-wasm-cache");
    let _ = std::fs::create_dir_all(&cache_dir);
    let model = crate::model::parse_model_cached(paths, tree, tb, &cache_dir)?;
    let model = if model.body_lookup_failed {
        crate::model::parse_model_full_cached(paths, tree, tb, &cache_dir)?
    } else {
        model
    };
    use syn::visit::Visit;
    fn lit_str(e: &syn::Expr) -> Option<String> {
        match e {
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Str(s) => Some(s.value()),
                _ => None,
            },
            syn::Expr::MethodCall(m) if m.method == "to_string" => lit_str(&m.receiver),
            _ => None,
        }
    }
    fn path_last(e: &syn::Expr) -> Option<String> {
        match e {
            syn::Expr::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
            syn::Expr::Call(c) => path_last(&c.func),
            _ => None,
        }
    }
    fn opt_str(e: &syn::Expr) -> Option<Option<String>> {
        match path_last(e).as_deref() {
            Some("None") => Some(None),
            Some("Some") => match e {
                syn::Expr::Call(c) => c
                    .args
                    .first()
                    .and_then(|a| lit_str(a).or_else(|| path_last(a)))
                    .map(Some),
                _ => None,
            },
            _ => None,
        }
    }
    #[derive(Default)]
    struct RegTokens {
        comp: Option<(String, String)>,
        fields: Vec<std::collections::BTreeMap<String, String>>,
        caller_fields: Vec<String>,
        probes: Vec<(String, String, Option<String>, bool, bool)>,
        interfaces: usize,
        latencies: Vec<(String, String)>,
        hooks: std::collections::BTreeMap<String, String>,
        contracts: Vec<(String, String, Vec<(String, String)>)>,
    }
    impl<'ast> Visit<'ast> for RegTokens {
        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            let method = node.method.to_string();
            if matches!(&*node.receiver, syn::Expr::Path(p) if p.path.is_ident("reg")) {
                let args: Vec<&syn::Expr> = node.args.iter().collect();
                match method.as_str() {
                    "comp" => {
                        if let (Some(n), Some(s)) = (
                            args.first().and_then(|a| lit_str(a)),
                            args.get(1).and_then(|a| path_last(a)),
                        ) {
                            self.comp = Some((n, s.to_lowercase()));
                        }
                    }
                    "caller_field" => {
                        if let Some(n) = args.get(1).and_then(|a| lit_str(a)) {
                            self.caller_fields.push(n);
                        }
                    }
                    "probe" => {
                        let name = args.get(1).and_then(|a| lit_str(a));
                        let layer = args.get(2).and_then(|a| lit_str(a));
                        let target = args.get(7).and_then(|a| opt_str(a));
                        let bool_arg = |i: usize| match args.get(i) {
                            Some(syn::Expr::Lit(l)) => match &l.lit {
                                syn::Lit::Bool(b) => Some(b.value),
                                _ => None,
                            },
                            _ => None,
                        };
                        let at_end = bool_arg(9);
                        // Stateful-probe identity (arg 13).
                        let state = bool_arg(13);
                        if let (Some(n), Some(l), Some(t), Some(e), Some(st)) =
                            (name, layer, target, at_end, state)
                        {
                            self.probes.push((n, l, t, e, st));
                        }
                    }
                    "interfaces" => self.interfaces += 1,
                    "latency" | "latency_raw" => {
                        if let Some(n) = args.get(1).and_then(|a| lit_str(a)) {
                            let info = args
                                .get(2)
                                .map(|a| a.to_token_stream().to_string())
                                .unwrap_or_default();
                            self.latencies.push((n, info));
                        }
                    }
                    _ => {}
                }
            }
            syn::visit::visit_expr_method_call(self, node);
        }
        fn visit_expr_struct(&mut self, node: &'ast syn::ExprStruct) {
            if node
                .path
                .segments
                .last()
                .map(|s| s.ident == "FieldInfo")
                .unwrap_or(false)
            {
                let mut m: std::collections::BTreeMap<String, String> = Default::default();
                for f in &node.fields {
                    let key = match &f.member {
                        syn::Member::Named(id) => id.to_string(),
                        _ => continue,
                    };
                    let val = match key.as_str() {
                        "name" => lit_str(&f.expr).unwrap_or_default(),
                        "class" => path_last(&f.expr)
                            .unwrap_or_default()
                            .to_lowercase(),
                        "vis" => opt_str(&f.expr)
                            .map(|o| o.map(|v| v.to_lowercase()).unwrap_or_default())
                            .unwrap_or_else(|| "?".to_string()),
                        "shape" => path_last(&f.expr)
                            .unwrap_or_default()
                            .to_lowercase(),
                        "paired_state" | "probe_layer" | "probe_target" => {
                            opt_str(&f.expr)
                                .map(|o| o.unwrap_or_default())
                                .unwrap_or_else(|| "?".to_string())
                        }
                        "batch" => f.expr.to_token_stream().to_string(),
                        _ => continue,
                    };
                    m.insert(key, val);
                }
                self.fields.push(m);
            }
            syn::visit::visit_expr_struct(self, node);
        }
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            // ::ratchet::ContractInfo::new("I", "m", MethodBound{..})
            let is_contract = match &*node.func {
                syn::Expr::Path(p) => {
                    let segs: Vec<String> =
                        p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                    segs.len() >= 2
                        && segs[segs.len() - 2] == "ContractInfo"
                        && segs[segs.len() - 1] == "new"
                }
                _ => false,
            };
            if is_contract {
                let args: Vec<&syn::Expr> = node.args.iter().collect();
                if let (Some(i), Some(m)) = (
                    args.first().and_then(|a| lit_str(a)),
                    args.get(1).and_then(|a| lit_str(a)),
                ) {
                    let mut bound: Vec<(String, String)> = Vec::new();
                    if let Some(syn::Expr::Struct(st)) = args.get(2) {
                        for f in &st.fields {
                            let key = match &f.member {
                                syn::Member::Named(id) => id.to_string(),
                                _ => continue,
                            };
                            let (k, v) = if key == "vis" {
                                (
                                    "vis".to_string(),
                                    opt_str(&f.expr)
                                        .and_then(|o| o)
                                        .unwrap_or_default()
                                        .to_lowercase(),
                                )
                            } else {
                                let k = match key.as_str() {
                                    "max_sets" => "sets",
                                    "max_consumes" => "consumes",
                                    "max_payload_writes" => "payload",
                                    "max_valid_tests" => "valid",
                                    "max_peeks" => "peeks",
                                    "max_consumed_tests" => "consumed",
                                    "max_control_tests" => "control",
                                    "max_batch_pushes" => "pushes",
                                    "max_gets" => "gets",
                                    "max_takes" => "takes",
                                    "max_field_reads" => "field_reads",
                                    "max_field_writes" => "field_writes",
                                    "max_calls" => "calls",
                                    "max_reads" => "reads",
                                    "max_writes" => "writes",
                                    other => other,
                                }
                                .to_string();
                                let v = match &f.expr {
                                    syn::Expr::Call(c) => c
                                        .args
                                        .first()
                                        .map(|a| a.to_token_stream().to_string())
                                        .unwrap_or_default(),
                                    e => e.to_token_stream().to_string(),
                                };
                                (k, v)
                            };
                            bound.push((k, v));
                        }
                    }
                    self.contracts.push((i, m, bound));
                }
            }
            syn::visit::visit_expr_call(self, node);
        }
        fn visit_expr_macro(&mut self, node: &'ast syn::ExprMacro) {
            // Registration tables are vec![...] literals:
            // parse the macro contents as expressions so the
            // FieldInfo / ContractInfo literals are visited.
            if node.mac.path.is_ident("vec") {
                if let Ok(exprs) = node.mac.parse_body_with(
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
                ) {
                    for e in &exprs {
                        self.visit_expr(e);
                    }
                }
            }
            syn::visit::visit_expr_macro(self, node);
        }
        fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
            let name = node.sig.ident.to_string();
            if matches!(name.as_str(), "__cl_reset" | "__cl_auto_commit" | "__cl_clear") {
                let toks: Vec<String> = node
                    .block
                    .stmts
                    .iter()
                    .map(|s| s.to_token_stream().to_string())
                    .collect();
                self.hooks.insert(name, toks.join(" "));
            }
            syn::visit::visit_impl_item_fn(self, node);
        }
    }
    fn render_hooks(
        reg: &ratchet_derive::ComponentRegistration,
    ) -> std::collections::BTreeMap<String, String> {
        let mut out: std::collections::BTreeMap<String, String> = Default::default();
        let mut reset: Vec<String> = reg
            .plain_fields
            .iter()
            .map(|n| {
                let id = syn::Ident::new(n, proc_macro2::Span::call_site());
                quote::quote!(#[allow(unused_variables)] let #id = &self.#id;)
                    .to_string()
            })
            .collect();
        for h in &reg.reset {
            let f = syn::Ident::new(&h.field, proc_macro2::Span::call_site());
            let stmt = match h.op.as_str() {
                "reset_default" | "ghost_default" => {
                    let d = h.default.as_ref().unwrap();
                    quote::quote!(self.#f = #d;)
                }
                "probe_state_default" => {
                    let d = h.default.as_ref().unwrap();
                    quote::quote!(self.#f.__cl_reset_to(#d);)
                }
                "reset_uninit_clear" if h.shape == "single" => {
                    quote::quote!(self.#f.__cl_clear();)
                }
                "reset_uninit_clear" => {
                    quote::quote!(for e in self.#f.iter_mut() { e.__cl_clear(); })
                }
                "invalidate" if h.shape == "single" => {
                    quote::quote!(self.#f.__cl_invalidate();)
                }
                _ => quote::quote!(for e in self.#f.iter_mut() { e.__cl_invalidate(); }),
            };
            reset.push(stmt.to_string());
        }
        out.insert("__cl_reset".to_string(), reset.join(" "));
        let mut auto: Vec<String> = Vec::new();
        for h in &reg.auto_commit {
            let f = syn::Ident::new(&h.field, proc_macro2::Span::call_site());
            let base = syn::Ident::new(
                h.paired.as_deref().unwrap_or_default(),
                proc_macro2::Span::call_site(),
            );
            let stmt = if h.shape == "single" {
                quote::quote!(if self.#f.valid() { self.#base = self.#f.peek(); })
            } else {
                quote::quote!(
                    for (dst, src) in self.#base.iter_mut().zip(self.#f.iter()) {
                        if src.valid() { *dst = src.peek(); }
                    }
                )
            };
            auto.push(stmt.to_string());
        }
        out.insert("__cl_auto_commit".to_string(), auto.join(" "));
        let mut clear: Vec<String> = Vec::new();
        for h in &reg.clear {
            let f = syn::Ident::new(&h.field, proc_macro2::Span::call_site());
            let stmt = match (h.op.as_str(), h.shape.as_str()) {
                ("clear_consumed", "single") => {
                    quote::quote!(self.#f.__cl_clear_consumed();)
                }
                ("clear_consumed", _) => {
                    quote::quote!(for e in self.#f.iter_mut() { e.__cl_clear_consumed(); })
                }
                (_, "single") => quote::quote!(self.#f.__cl_clear();),
                _ => quote::quote!(for e in self.#f.iter_mut() { e.__cl_clear(); }),
            };
            clear.push(stmt.to_string());
        }
        out.insert("__cl_clear".to_string(), clear.join(" "));
        out
    }

    let mut mismatches: Vec<String> = Vec::new();
    let (mut n_comp, mut n_fields, mut n_callers, mut n_probes, mut n_hooks) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    for item in &model.component_struct_items {
        let attr = item
            .attrs
            .iter()
            .find(|a| {
                a.path()
                    .segments
                    .last()
                    .map(|s| s.ident == "cl_component")
                    .unwrap_or(false)
            })
            .map(|a| match &a.meta {
                syn::Meta::List(l) => l.tokens.clone(),
                _ => proc_macro2::TokenStream::new(),
            })
            .unwrap_or_default();
        let reg = match ratchet_derive::derive_component_registration(
            attr.clone(),
            item.to_token_stream(),
        ) {
            Ok(r) => r,
            Err(e) => {
                mismatches.push(format!("{}: registration derivation failed: {e}", item.ident));
                continue;
            }
        };
        let mut bare = item.clone();
        bare.attrs.retain(|a| {
            !a.path()
                .segments
                .last()
                .map(|s| s.ident == "cl_component")
                .unwrap_or(false)
        });
        let expanded = match ratchet_derive::expand_component_item(
            attr,
            bare.to_token_stream(),
        ) {
            Ok(ts) => ts,
            Err(e) => {
                mismatches.push(format!("{}: derive expansion failed: {e}", reg.name));
                continue;
            }
        };
        let file: syn::File = match syn::parse2(expanded) {
            Ok(f) => f,
            Err(e) => {
                mismatches.push(format!("{}: parse expanded component: {e}", reg.name));
                continue;
            }
        };
        let mut tok = RegTokens::default();
        tok.visit_file(&file);
        n_comp += 1;
        if tok.comp.as_ref() != Some(&(reg.name.clone(), reg.synth.clone())) {
            mismatches.push(format!(
                "{}: reg.comp mismatch structured=({}, {}) derive={:?}",
                reg.name, reg.name, reg.synth, tok.comp
            ));
        }
        if tok.fields.len() != reg.fields.len() {
            mismatches.push(format!(
                "{}: field table len structured={} derive={}",
                reg.name,
                reg.fields.len(),
                tok.fields.len()
            ));
        }
        for (rf, tf) in reg.fields.iter().zip(tok.fields.iter()) {
            n_fields += 1;
            let want: Vec<(&str, String)> = vec![
                ("name", rf.name.clone()),
                ("class", rf.class.clone()),
                ("vis", rf.vis.clone().unwrap_or_default()),
                ("shape", rf.shape.clone()),
                ("paired_state", rf.paired_state.clone().unwrap_or_default()),
                ("batch", rf.batch.to_string()),
                ("probe_layer", rf.probe_layer.clone().unwrap_or_default()),
                ("probe_target", rf.probe_target.clone().unwrap_or_default()),
            ];
            for (k, v) in want {
                if tf.get(k) != Some(&v) {
                    mismatches.push(format!(
                        "{}::{}: field {k} structured={v:?} derive={:?}",
                        reg.name,
                        rf.name,
                        tf.get(k)
                    ));
                }
            }
        }
        n_callers += reg.caller_fields.len();
        if tok.caller_fields != reg.caller_fields {
            mismatches.push(format!(
                "{}: caller fields structured={:?} derive={:?}",
                reg.name, reg.caller_fields, tok.caller_fields
            ));
        }
        n_probes += reg.probes.len();
        let want_probes: Vec<(String, String, Option<String>, bool, bool)> = reg
            .probes
            .iter()
            .map(|p| {
                (
                    p.name.clone(),
                    p.layer.clone(),
                    p.target.clone(),
                    p.apply_at_end,
                    p.state,
                )
            })
            .collect();
        if tok.probes != want_probes {
            mismatches.push(format!(
                "{}: probes structured={want_probes:?} derive={:?}",
                reg.name, tok.probes
            ));
        }
        if tok.interfaces != reg.implements.len() {
            mismatches.push(format!(
                "{}: interfaces structured={} derive={}",
                reg.name,
                reg.implements.len(),
                tok.interfaces
            ));
        }
        let want_hooks = render_hooks(&reg);
        for (hook, want) in &want_hooks {
            n_hooks += 1;
            if tok.hooks.get(hook) != Some(want) {
                mismatches.push(format!(
                    "{}: {hook} body mismatch\n  structured: {want}\n  derive:     {}",
                    reg.name,
                    tok.hooks.get(hook).map(|s| s.as_str()).unwrap_or("<none>")
                ));
            }
        }
    }
    // Latency registrations + impl-side interfaces.
    let mut n_lat = 0usize;
    for imp in &model.cl_impls {
        let comp_name = match &*imp.self_ty {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => continue,
        };
        let Some(comp) = model.components.get(&comp_name) else {
            continue;
        };
        let want_lat: Vec<&crate::model::ActionDef> = comp
            .actions
            .iter()
            .filter(|a| a.kind == crate::model::ActionKind::Latency)
            .collect();
        if want_lat.is_empty() {
            continue;
        }
        let mut imp2 = imp.clone();
        imp2.attrs.retain(|a| {
            !a.path()
                .segments
                .last()
                .map(|s| s.ident == "cl_impl")
                .unwrap_or(false)
        });
        for ii in &mut imp2.items {
            let syn::ImplItem::Fn(f) = ii else { continue };
            if !f.block.stmts.is_empty() {
                continue;
            }
            let pos = f.sig.ident.span().start();
            let key = (f.sig.ident.to_string(), pos.line, pos.column);
            if let Some(entries) = model.bodies.get(&key) {
                let entry = entries
                    .iter()
                    .find(|e| e.container == comp_name)
                    .or_else(|| entries.first());
                if let Some(entry) = entry {
                    if let Ok(block) = entry.info.materialize() {
                        f.block = block;
                    }
                }
            }
        }
        let expanded = match ratchet_derive::expand_impl(&imp2) {
            Ok(ts) => ts,
            Err(e) => {
                mismatches.push(format!("{comp_name}: derive impl expansion failed: {e}"));
                continue;
            }
        };
        let file: syn::File = match syn::parse2(expanded) {
            Ok(f) => f,
            Err(e) => {
                mismatches.push(format!("{comp_name}: parse expanded impl: {e}"));
                continue;
            }
        };
        let mut tok = RegTokens::default();
        tok.visit_file(&file);
        // reg.latency info arg is the __info variable; the
        // cycles/kind literals live in its initializer, so
        // compare names here and cycles/variant against the
        // expanded text.
        let text = file.to_token_stream().to_string();
        for a in &want_lat {
            n_lat += 1;
            if !tok.latencies.iter().any(|(n, _)| n == &a.name) {
                mismatches.push(format!(
                    "{comp_name}::{}: no reg.latency in derive expansion",
                    a.name
                ));
                continue;
            }
            let (cycles, variant) = a.latency.clone().unwrap_or_default();
            let kind = if variant == "pipelined" {
                "Pipelined"
            } else {
                "Multicycle"
            };
            // Integer literal may carry a suffix (10u32).
            let want_cycles = format!("cycles : {cycles}");
            let want_kind = format!("LatencyKind :: {kind}");
            if !text.contains(&want_cycles) || !text.contains(&want_kind) {
                mismatches.push(format!(
                    "{comp_name}::{}: latency info structured=({cycles}, {variant}) not in derive expansion",
                    a.name
                ));
            }
        }
        if tok.latencies.len() != want_lat.len() {
            mismatches.push(format!(
                "{comp_name}: reg.latency count structured={} derive={}",
                want_lat.len(),
                tok.latencies.len()
            ));
        }
    }
    // Interface contracts.
    let mut n_contracts = 0usize;
    for tr in &model.interface_traits {
        let structured = match ratchet_derive::derive_interface_contracts(tr) {
            Ok(cs) => cs,
            Err(e) => {
                mismatches.push(format!("{}: contract derivation failed: {e}", tr.ident));
                continue;
            }
        };
        n_contracts += structured.len();
        let mut bare = tr.clone();
        bare.attrs.retain(|a| {
            !a.path()
                .segments
                .last()
                .map(|s| s.ident == "cl_interface")
                .unwrap_or(false)
        });
        let expanded =
            match ratchet_derive::expand_interface_item(bare.to_token_stream()) {
                Ok(ts) => ts,
                Err(e) => {
                    mismatches.push(format!("{}: interface expansion failed: {e}", tr.ident));
                    continue;
                }
            };
        let file: syn::File = match syn::parse2(expanded) {
            Ok(f) => f,
            Err(e) => {
                mismatches.push(format!("{}: parse expanded interface: {e}", tr.ident));
                continue;
            }
        };
        let mut tok = RegTokens::default();
        tok.visit_file(&file);
        let want: Vec<(String, String, Vec<(String, String)>)> = structured
            .iter()
            .map(|c| (c.interface.clone(), c.method.clone(), c.bound.clone()))
            .collect();
        if tok.contracts != want {
            mismatches.push(format!(
                "{}: contracts structured={want:?} derive={:?}",
                tr.ident, tok.contracts
            ));
        }
    }
    let mut out = format!(
        "registration-differential: {n_comp} components, {n_fields} fields, {n_callers} caller fields, {n_probes} probes, {n_hooks} hooks, {n_lat} latencies, {n_contracts} contracts compared, {} mismatches",
        mismatches.len()
    );
    for m in mismatches.iter().take(20) {
        out.push_str(&format!("\n{m}"));
    }
    if mismatches.is_empty() {
        Ok(out)
    } else {
        Err(out)
    }
}

#[cfg(test)]
mod runtime_abi_tests {
    use super::{classify_import, layout_field_kind, layout_known_value};

    #[test]
    fn classify_import_classes() {
        let cases = [
            ("__cl_helper_cl_foo_pure_bar_2", "pure", "helper_forward"),
            ("__cl_pure_cl_foo_pure_bar_2", "driver", "pure_fallback"),
            ("__cl_bits_400_shl", "pure", "shl"),
            ("__cl_u128_div", "pure", "div"),
            ("__cl_copy", "pure", "copy"),
            ("__cl_enum_e_Foo_make_Bar", "layout", "make"),
            ("__cl_enum_e_Foo_field_Bar_0", "layout", "field"),
            ("__cl_enum_e_Foo_from_tag", "layout", "from_tag"),
            ("__cl_opt_is_some_o_u64", "layout", "is_some"),
            ("__cl_res_payload_err_res_u64_e_Fault", "layout", "payload_err"),
            ("__cl_op_eq_e_Regidx", "layout", "eq"),
            ("__cl_pending_p_u64_try_consume", "runtime", "try_consume"),
            ("__cl_batch_b_u64_8_drain", "runtime", "drain"),
            ("__cl_caller_c_u64_unit_try_call", "runtime", "try_call"),
            ("__cl_caller_unbound_c_u64_unit", "runtime", "unbound"),
            ("__cl_bind_c_u64_unit_Foo_req_ref", "runtime", "bind"),
            ("__cl_sim_add_named_Foo", "runtime", "add_named"),
            ("ratchet_sim_tick_with_ctx", "runtime", "sim_tick_with_ctx"),
            ("__cl_const_FOO_EMPTY", "construction", "const"),
            ("__cl_cl_new_Foo", "construction", "cl_new"),
            ("__cl_plaincall_O3Core_build", "driver", "plaincall"),
            ("__cl_vec_v_u8_len", "alloc", "len"),
            ("__cl_vec_new_v_u8", "alloc", "new"),
            ("__cl_vecdeque_pop_front_vd_u64", "alloc", "pop_front"),
            ("__cl_hashmap_entry_or_insert_with_hm_u64_u8", "alloc", "entry_or_insert_with"),
            ("__cl_format_0123456789abcdef", "alloc", "format"),
            ("__cl_string_from_str_string", "alloc", "from_str"),
            ("__cl_box_new_box_u8", "alloc", "box_new"),
            ("__cl_alloc", "host", "alloc"),
            ("__cl_realloc", "host", "realloc"),
            ("__cl_clone_s_Foo", "alloc", "clone"),
        ];
        for (name, class, op) in cases {
            assert_eq!(classify_import(name), (class, op.to_string()), "{name}");
        }
    }

    #[test]
    fn layout_field_kinds_and_known_values() {
        assert_eq!(layout_field_kind("ty.s_Foo.size"), "size");
        assert_eq!(layout_field_kind("ty.s_Foo.f.bar.off"), "field_off");
        assert_eq!(layout_field_kind("ty.e_Foo.v.Bar.tag"), "variant_tag");
        assert_eq!(layout_field_kind("ty.t_u64_bool.f1.off"), "tuple_field_off");
        assert_eq!(layout_field_kind("ty.a_u8_16.elem_size"), "elem_size");
        assert_eq!(layout_known_value("16usize"), Some(16));
        assert_eq!(layout_known_value("0usize"), Some(0));
        assert_eq!(layout_known_value("std::mem::size_of::<Foo>()"), None);
        assert_eq!(layout_known_value("N"), None);
    }
}
