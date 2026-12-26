//! Syn-parsing trust differential: syn's parse of the
//! corpus sources vs rustc's own AST (`-Zunpretty=ast-tree`,
//! nightly). Item inventory (top-level + inline-module
//! items, struct fields, enum variants, impl methods,
//! module fns) and expression-kind counts must agree
//! exactly per file; a precedence fixture compares preorder
//! expression-kind sequences. Tool-absent (no nightly
//! rustc) = skip-with-lines, failure under
//! `RATCHET_FORMAL_REQUIRE_TOOLS=1`.

use ratchet_formal::syn_parse::{syn_expr_kinds, syn_expr_preorder, syn_inventory};
use std::collections::BTreeMap;
use std::process::Command;

const FILES: &[&str] = &[
    "lib",
    "elastic",
    "counters",
    "crc_ecc",
    "fifo_flagship",
    "gearbox",
    "lfsr",
    "arbiters",
    "packet",
    "pipeline",
    "replacement",
    "sync_fifo",
    "m_unit",
    "fp_divsqrt",
    "helpers",
];

fn source(name: &str) -> String {
    let path = format!(
        "{}/../ratchet-stdlib/src/{name}.rs",
        env!("CARGO_MANIFEST_DIR")
    );
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

/// Nightly rustc invocation prefix, or None (skip-with-lines).
fn nightly() -> Option<Vec<String>> {
    if let Ok(v) = std::env::var("RATCHET_RUSTC_NIGHTLY") {
        if !v.is_empty() {
            return Some(vec![v]);
        }
    }
    let out = Command::new("rustc")
        .args(["+nightly", "--version"])
        .output()
        .ok()?;
    if out.status.success() && String::from_utf8_lossy(&out.stdout).contains("nightly") {
        Some(vec!["rustc".into(), "+nightly".into()])
    } else {
        None
    }
}

fn require_tools() -> bool {
    std::env::var("RATCHET_FORMAL_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

fn ast_tree(rustc: &[String], path: &std::path::Path) -> String {
    let out = Command::new(&rustc[0])
        .args(&rustc[1..])
        .args(["-Zunpretty=ast-tree", "--edition", "2021"])
        .arg(path)
        .output()
        .expect("run rustc ast-tree");
    assert!(
        out.status.success(),
        "rustc ast-tree {} failed: {}",
        path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("ast-tree utf8")
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// `kind: Word` value at exactly `ind` spaces, searching
/// forward from `from` until a line dedents below `ind`.
fn kind_at(lines: &[&str], from: usize, ind: usize) -> Option<(String, usize)> {
    for (j, line) in lines.iter().enumerate().skip(from) {
        if indent(line) < ind && !line.trim().is_empty() {
            return None;
        }
        if indent(line) == ind {
            if let Some(rest) = line.trim().strip_prefix("kind: ") {
                let word: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                return Some((word, j));
            }
        }
    }
    None
}

/// First `ident: name#0` / bare `name#0,` at indent >= ind
/// within the next `window` lines.
fn name_near(lines: &[&str], from: usize, window: usize) -> String {
    for line in lines.iter().skip(from).take(window) {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("ident: ") {
            if let Some(name) = rest.strip_suffix("#0,") {
                return name.to_string();
            }
        }
        if let Some(name) = t.strip_suffix("#0,") {
            if name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !name.is_empty() {
                return name.to_string();
            }
        }
    }
    String::new()
}

/// Block of lines for the item starting at line `start`
/// (indent `ind`): until its closing `},` at `ind`.
fn item_block<'a>(lines: &'a [&'a str], start: usize, ind: usize) -> &'a [&'a str] {
    let mut end = lines.len();
    for (j, line) in lines.iter().enumerate().skip(start + 1) {
        if indent(line) == ind && line.trim() == "}," {
            end = j + 1;
            break;
        }
    }
    &lines[start..end]
}

/// Last path segment ident in a `self_ty:`/`of_trait:` field
/// of an impl block: PathSegment idents at the shallowest
/// segment indent belong to the outer path.
fn impl_path_last(block: &[&str], field: &str) -> String {
    let mut seg_indent = usize::MAX;
    let mut last = String::new();
    let mut in_field = false;
    for line in block {
        let t = line.trim();
        if t.starts_with(field) {
            if t.ends_with("None,") {
                return "-".into();
            }
            in_field = true;
            continue;
        }
        if in_field {
            if t == "items: [" {
                break;
            }
            if t == "PathSegment {" {
                seg_indent = seg_indent.min(indent(line));
            }
            if seg_indent != usize::MAX && indent(line) == seg_indent + 4 {
                if let Some(rest) = t.strip_prefix("ident: ") {
                    if let Some(name) = rest.strip_suffix("#0,") {
                        last = name.to_string();
                    }
                }
            }
        }
    }
    last
}

/// Detail entry (struct fields / enum variants / impl
/// methods) for an item block at indent `ind`, if any.
fn detail_entry(block: &[&str], kind: &str, name: &str, ind: usize) -> Option<String> {
    match kind {
        "Struct" => {
            let mut fields = Vec::new();
            let mut tuple = 0usize;
            for (j, line) in block.iter().enumerate() {
                if line.trim() == "FieldDef {" {
                    let mut named = None;
                    for (k, l2) in block.iter().enumerate().skip(j).take(300) {
                        if indent(l2) != indent(line) + 4 {
                            continue;
                        }
                        let t = l2.trim();
                        if t == "ident: None," {
                            break;
                        }
                        if t.starts_with("ident: Some(") {
                            named = Some(name_near(block, k, 4));
                            break;
                        }
                    }
                    match named {
                        Some(n) => fields.push(n),
                        None => {
                            fields.push(format!("_{tuple}"));
                            tuple += 1;
                        }
                    }
                }
            }
            Some(format!("struct:{name}:{}", fields.join(",")))
        }
        "Enum" => {
            let mut variants = Vec::new();
            for (j, line) in block.iter().enumerate() {
                if line.trim() == "Variant {" {
                    let mut found = String::new();
                    for l2 in block.iter().skip(j + 1).take(80) {
                        if indent(l2) == indent(line) + 4 {
                            if let Some(rest) = l2.trim().strip_prefix("ident: ") {
                                if let Some(n) = rest.strip_suffix("#0,") {
                                    found = n.to_string();
                                    break;
                                }
                            }
                        }
                    }
                    variants.push(found);
                }
            }
            Some(format!("enum:{name}:{}", variants.join(",")))
        }
        "Impl" => {
            let self_name = impl_path_last(block, "self_ty:");
            let trait_name = impl_path_last(block, "of_trait:");
            let mut methods = Vec::new();
            let mut consts = Vec::new();
            for (j, line) in block.iter().enumerate() {
                if indent(line) == ind + 16 && line.trim() == "Item {" {
                    if let Some((k, kl)) = kind_at(block, j + 1, ind + 20) {
                        match k.as_str() {
                            "Fn" => methods.push(name_near(block, kl + 1, 40)),
                            "Const" => consts.push(name_near(block, kl + 1, 40)),
                            _ => {}
                        }
                    }
                }
            }
            Some(format!(
                "impl:{self_name}:{trait_name}:{}:{}",
                methods.join(","),
                consts.join(",")
            ))
        }
        _ => None,
    }
}

fn rustc_inventory(ast: &str) -> Vec<String> {
    let lines: Vec<&str> = ast.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if indent(lines[i]) == 8 && lines[i].trim() == "Item {" {
            let block = item_block(&lines, i, 8);
            let (kind, kind_line) = kind_at(&lines, i + 1, 12).expect("item kind");
            let name = match kind.as_str() {
                "Struct" | "Enum" | "Union" | "TyAlias" | "Mod" => {
                    name_near(&lines, kind_line + 1, 4)
                }
                "Trait" => name_near(&lines, kind_line + 1, 16),
                "Fn" | "Const" | "Static" => name_near(&lines, kind_line + 1, 40),
                _ => String::new(),
            };
            out.push(format!("item:{kind}:{name}"));
            if let Some(d) = detail_entry(block, &kind, &name, 8) {
                out.push(d);
            }
            match kind.as_str() {
                "Mod" if block.iter().any(|l| l.trim().starts_with("Loaded(")) => {
                    let mut fns = Vec::new();
                    let mut nested = Vec::new();
                    for (j, line) in block.iter().enumerate() {
                        if indent(line) == 24 && line.trim() == "Item {" {
                            if let Some((k, kl)) = kind_at(block, j + 1, 28) {
                                let n = match k.as_str() {
                                    "Struct" | "Enum" | "Union" | "Trait" | "TyAlias" | "Mod" => {
                                        name_near(block, kl + 1, 4)
                                    }
                                    "Fn" | "Const" | "Static" => name_near(block, kl + 1, 40),
                                    _ => String::new(),
                                };
                                if k == "Fn" {
                                    fns.push(n.clone());
                                }
                                nested.push(format!("item:{k}:{n}"));
                                let nblock = item_block(block, j, 24);
                                if let Some(d) = detail_entry(nblock, &k, &n, 24) {
                                    nested.push(d);
                                }
                            }
                        }
                    }
                    out.push(format!("modfns:{name}:{}", fns.join(",")));
                    out.extend(nested);
                }
                _ => {}
            }
            i += block.len();
        } else {
            i += 1;
        }
    }
    out
}

fn rustc_expr_kinds(ast: &str) -> (BTreeMap<String, usize>, Vec<String>) {
    let lines: Vec<&str> = ast.lines().collect();
    let mut counts = BTreeMap::new();
    let mut preorder = Vec::new();
    let mut total = 0usize;
    for (i, line) in lines.iter().enumerate() {
        if line.trim() == "Expr {" || line.trim().ends_with(": Expr {") {
            total += 1;
            let ind = indent(line);
            let (kind, _) = kind_at(&lines, i + 1, ind + 4)
                .unwrap_or_else(|| panic!("Expr kind at line {}", i + 1));
            *counts.entry(kind.clone()).or_insert(0usize) += 1;
            preorder.push(kind);
        }
    }
    assert_eq!(preorder.len(), total, "every Expr node classified");
    (counts, preorder)
}

#[test]
fn tier3_syn_parse_corpus_differential() {
    let Some(rustc) = nightly() else {
        println!("SKIP tier3_syn_parse: nightly rustc not found");
        println!("SKIP tier3_syn_parse: set RATCHET_RUSTC_NIGHTLY to run");
        assert!(!require_tools(), "nightly rustc required but absent");
        return;
    };
    let mut items = 0usize;
    let mut exprs = 0usize;
    for name in FILES {
        let src = source(name);
        let path = format!(
            "{}/../ratchet-stdlib/src/{name}.rs",
            env!("CARGO_MANIFEST_DIR")
        );
        let ast = ast_tree(&rustc, std::path::Path::new(&path));
        let syn_inv = syn_inventory(&src).unwrap();
        let rustc_inv = rustc_inventory(&ast);
        if syn_inv != rustc_inv {
            let at = syn_inv
                .iter()
                .zip(&rustc_inv)
                .position(|(a, b)| a != b)
                .unwrap_or_else(|| syn_inv.len().min(rustc_inv.len()));
            panic!(
                "{name}: inventory diverges at {at}: syn={:?} rustc={:?} (lens {} vs {})",
                syn_inv.get(at),
                rustc_inv.get(at),
                syn_inv.len(),
                rustc_inv.len()
            );
        }
        let syn_kinds = syn_expr_kinds(&src).unwrap();
        let (rustc_kinds, _) = rustc_expr_kinds(&ast);
        if syn_kinds != rustc_kinds {
            let mut diff = Vec::new();
            for k in syn_kinds.keys().chain(rustc_kinds.keys()) {
                let a = syn_kinds.get(k).copied().unwrap_or(0);
                let b = rustc_kinds.get(k).copied().unwrap_or(0);
                if a != b {
                    diff.push(format!("{k}: syn={a} rustc={b}"));
                }
            }
            diff.sort();
            diff.dedup();
            panic!("{name}: expr-kind counts diverge: {}", diff.join(", "));
        }
        items += syn_inv.len();
        exprs += syn_kinds.values().sum::<usize>();
        println!(
            "syn-parse {name}: {} inventory entries, {} exprs, exact",
            syn_inv.len(),
            syn_kinds.values().sum::<usize>()
        );
    }
    println!(
        "syn-parse corpus: {} files, {items} inventory entries, {exprs} exprs, 0 divergences",
        FILES.len()
    );
}

#[test]
fn tier3_syn_parse_precedence_and_mutation() {
    let Some(rustc) = nightly() else {
        println!("SKIP tier3_syn_parse precedence: nightly rustc not found");
        assert!(!require_tools(), "nightly rustc required but absent");
        return;
    };
    let src = "\
pub struct S { pub a: u32, pub b: [u32; 4] }
impl S {
    pub fn f(&self, x: u32) -> u32 {
        let y = x + 2 * 3 - 4 / 2;
        let z = !x == 0 && x < 10 || x > 20;
        let w = self.b[1].count_ones() + -x as u32;
        let mut acc = 0;
        for i in 0..4 { acc += self.b[i as usize]; }
        while acc > 100 { acc -= 7; }
        if acc == y { acc += 1; } else { acc += 2; }
        match acc { 0 => acc += 3, _ => acc += 4 }
        let t = (acc, [1, 2, 3], [0; 2]);
        let r = &acc;
        acc + t.0 + *r + z as u32 + w
    }
}
";
    let dir = std::env::temp_dir().join("ratchet_syn_parse_fixture");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("fixture.rs");
    std::fs::write(&path, src).unwrap();
    let ast = ast_tree(&rustc, &path);
    assert_eq!(syn_inventory(src).unwrap(), rustc_inventory(&ast));
    let (_, rustc_pre) = rustc_expr_kinds(&ast);
    assert_eq!(
        syn_expr_preorder(src).unwrap(),
        rustc_pre,
        "preorder expression kinds diverge"
    );
    // Mutation controls: the differential must detect a
    // renamed field, a dropped method, and a precedence
    // change (parenthesized sum) in either inventory.
    let renamed = src.replace("pub a: u32", "pub c: u32");
    assert_ne!(syn_inventory(&renamed).unwrap(), rustc_inventory(&ast));
    let dropped = src.replace("pub fn f", "pub fn g");
    assert_ne!(syn_inventory(&dropped).unwrap(), rustc_inventory(&ast));
    let paren = src.replace("x + 2 * 3", "(x + 2) * 3");
    assert_ne!(syn_expr_preorder(&paren).unwrap(), rustc_pre);
    println!("syn-parse precedence fixture exact; mutation controls detected");
}


/// Syn shape transcription differential: the encoder raw /
/// derivation transcription detail of every expression, type,
/// and pattern node in the corpus sources, against an
/// independent re-derivation coded directly from syn nodes
/// in syn_parse. A transcription variant/name/operator/
/// literal/macro-outcome change on either side diverges by
/// node. Mutation control: a single altered detail entry is
/// detected.
#[test]
fn tier3_syn_transcription_differential() {
    use ratchet_formal::syn_parse::expected_transcription_details;
    use ratchet_formal::transcription_details;
    let mut total = 0usize;
    for name in FILES {
        let src = source(name);
        let got = transcription_details(&src).unwrap();
        let want = expected_transcription_details(&src).unwrap();
        assert_eq!(got.len(), want.len(), "{name}: node count");
        for (i, (g, w)) in got.iter().zip(&want).enumerate() {
            assert_eq!(g, w, "{name}: transcription node {i}");
        }
        total += got.len();
    }
    println!(
        "syn transcription: {total} expr/type/pat nodes over \
         {} files, 0 divergences",
        FILES.len()
    );
    // Mutation control.
    let src = "fn f(x: u8) -> u8 { let Some(y) = Some(x + 1) \
               else { return 0 }; y }";
    let got = transcription_details(src).unwrap();
    let mut want = expected_transcription_details(src).unwrap();
    assert_eq!(got, want);
    want[0] = "expr:Mutated".into();
    assert_ne!(got, want, "mutation must be detected");
}
