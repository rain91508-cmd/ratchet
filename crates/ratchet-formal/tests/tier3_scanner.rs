//! Tier 3 scanner re-derivation gate: generated Lean corpus
//! modules byte-compared against regeneration (the Lean
//! `decide` theorems in those modules recompute summaries,
//! slot vis, DAG edges, and order from census + ASTs and
//! compare against the actual Rust scanner outputs), plus
//! corpus reconciliation and macro / bare-`None` mutation
//! controls on the actual scanner derivation.

use ratchet_formal::corpus::*;
use ratchet_formal::lean_scanner::generate_scanner_files;
use ratchet_formal::{encode, EncodeConfig, ScanExprAst};

#[test]
fn tier3_scanner_generate_lean() {
    let files = generate_scanner_files().expect("generate scanner Lean");
    assert_eq!(
        files.len(),
        STDLIB_CORPUS.len() + 1,
        "one module per corpus component plus registry"
    );
    let base = format!("{}/../../formal-lean", env!("CARGO_MANIFEST_DIR"));
    let mut total = 0usize;
    for (rel, content) in &files {
        total += content.len();
        let path = format!("{base}/{rel}");
        if std::env::var("RATCHET_REGEN_SCANNER").is_ok() {
            std::fs::create_dir_all(
                std::path::Path::new(&path).parent().unwrap(),
            )
            .unwrap();
            std::fs::write(&path, content).expect("write generated Lean");
        } else {
            let existing = std::fs::read_to_string(&path).unwrap_or_else(|_| {
                panic!("read {path} (regen with RATCHET_REGEN_SCANNER=1)")
            });
            assert_eq!(&existing, content, "{rel} stale vs generator");
        }
    }
    println!(
        "scanner Lean: {} files, {total} bytes, byte-identical to regeneration",
        files.len()
    );
}

#[test]
fn tier3_scanner_corpus_reconciles() {
    let mut encoded = 0usize;
    let mut actions = 0usize;
    let mut edges = 0usize;
    let mut touches = 0usize;
    for entry in STDLIB_CORPUS {
        let enc = encode_corpus_entry(entry)
            .unwrap_or_else(|e| panic!("{}: encode refused: {e}", entry.name));
        let d = &enc.scanner;
        // Census/actions/DAG in the derivation are the actual
        // scanner outputs the encoding executed.
        assert_eq!(d.actions.len(), enc.schedule_dag.actions.len(), "{}", entry.name);
        assert_eq!(d.edges, enc.schedule_dag.edges, "{}", entry.name);
        assert_eq!(d.order, enc.schedule_dag.order, "{}", entry.name);
        for (a, dag_a) in d.actions.iter().zip(&enc.schedule_dag.actions) {
            assert_eq!(a.display, dag_a.display, "{}", entry.name);
            assert_eq!(a.family_idx, dag_a.family_idx, "{}", entry.name);
            assert_eq!(a.site, dag_a.site, "{}", entry.name);
            // Every summary touch names a census field.
            for t in &a.summary.touches {
                assert!(
                    d.fields.iter().any(|f| f.name == t.field),
                    "{}: touch on non-census field {}",
                    entry.name,
                    t.field
                );
            }
        }
        // Slot vis entries name census pending/batch fields.
        for (f, _) in &d.slot_vis {
            assert!(
                d.fields
                    .iter()
                    .any(|c| &c.name == f && (c.kind == "pending" || c.kind == "batch")),
                "{}: slot vis on non-slot field {f}",
                entry.name
            );
        }
        encoded += 1;
        actions += d.actions.len();
        edges += d.edges.len();
        touches += d.actions.iter().map(|a| a.summary.touches.len()).sum::<usize>();
    }
    assert_eq!(encoded, STDLIB_CORPUS.len());
    println!(
        "scanner corpus: {encoded} components, {actions} actions, \
         {edges} edges, {touches} summary touches reconciled"
    );
}

fn synthetic(body: &str) -> ratchet_formal::Encoded {
    let src = format!(
        "use ratchet::{{cl_component, cl_impl, Pending}};\n\
         #[cl_component(synth)]\n{body}"
    );
    encode(&[&src], &EncodeConfig::new("PlantCL")).expect("encode synthetic")
}

/// Macro mutation control: a touch inside `assert!(...)`
/// must reach the summary and the DAG. Dropping macro
/// tokens (the historical gap) loses the valid-test touch
/// and the bypass vis edge setter -> checker.
#[test]
fn tier3_scanner_macro_touch_mutation_control() {
    let enc = synthetic(
        "pub struct PlantCL { #[pending(vis = bypass)] pub slot: Pending<u8> }
         #[cl_impl] impl PlantCL {
             #[callee] pub fn set_slot(&mut self, v: u8) { self.slot.set(v); }
             #[once] pub fn check(&mut self) { assert!(!self.slot.valid()); }
         }",
    );
    let d = &enc.scanner;
    let check = d
        .actions
        .iter()
        .find(|a| a.method == "check")
        .expect("check action");
    assert!(
        check
            .summary
            .touches
            .iter()
            .any(|t| t.field == "slot" && t.op == "valid-test"),
        "macro touch missing from summary: {:?}",
        check.summary.touches
    );
    let setter = d
        .actions
        .iter()
        .position(|a| a.method == "set_slot")
        .unwrap();
    assert!(
        d.edges.contains(&(setter, check.index)),
        "bypass vis edge setter->check missing: {:?}",
        d.edges
    );
}

/// Bare-`None` mutation control: match arms after a bare
/// `None` pattern are scanned (pattern class recorded in
/// the AST), so the later arm set touch reaches the summary.
#[test]
fn tier3_scanner_bare_none_mutation_control() {
    let enc = synthetic(
        "pub struct PlantCL {
             #[state] pub o: Option<u8>,
             #[pending(vis = bypass)] pub slot: Pending<u8>,
         }
         #[cl_impl] impl PlantCL {
             #[callee] pub fn go(&mut self) {
                 match self.o {
                     None => {}
                     Some(v) => self.slot.set(v),
                 }
             }
         }",
    );
    let d = &enc.scanner;
    let go = d.actions.iter().find(|a| a.method == "go").expect("go action");
    assert!(
        go.summary
            .touches
            .iter()
            .any(|t| t.field == "slot" && t.op == "set"),
        "later-arm set touch missing: {:?}",
        go.summary.touches
    );
    // The abstract AST records the bare-ident pattern class.
    fn has_bare_none(e: &ScanExprAst) -> bool {
        match e {
            ScanExprAst::Match { arms, .. } => {
                arms.iter().any(|(p, _, _)| p == "bare-ident:None")
            }
            ScanExprAst::Block(stmts) => stmts.iter().any(|s| match s {
                ratchet_formal::ScanStmtAst::Expr(e) => has_bare_none(e),
                _ => false,
            }),
            _ => false,
        }
    }
    let method = d.methods.iter().find(|m| m.name == "go").unwrap();
    assert!(
        method.block.iter().any(|s| match s {
            ratchet_formal::ScanStmtAst::Expr(e) => has_bare_none(e),
            _ => false,
        }),
        "bare-ident:None pattern class not recorded"
    );
}
