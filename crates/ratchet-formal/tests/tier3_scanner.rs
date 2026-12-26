//! Tier 3 scanner re-derivation gate: generated Lean corpus
//! modules byte-compared against regeneration (the Lean
//! `decide` theorems in those modules recompute summaries,
//! slot vis, DAG edges, and order from census + ASTs and
//! compare against the actual Rust scanner outputs), plus
//! corpus reconciliation and macro / bare-`None` mutation
//! controls on the actual scanner derivation. The raw
//! census/AST layer is gated the same way: generated
//! `checkRaw` theorems recompute classification and
//! abstraction from raw shapes, with synthetic mutation
//! controls below.

use ratchet_formal::corpus::*;
use ratchet_formal::lean_scanner::generate_scanner_files;
use ratchet_formal::{
    encode, EncodeConfig, RawExpr, RawType, ScanExprAst, TyRes,
};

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
    let (mut renames, mut body_sites, mut helper_sites,
         mut raw_sigs, mut deriv_inputs) = (0, 0, 0, 0, 0);
    let (mut prov_refs, mut local_events, mut snapshot_entries,
         mut max_prov) = (0, 0, 0, 0);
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
        // Local-snapshot provenance: every site reference
        // resolves in the shared table, no recorded fallback
        // origin anywhere in the corpus.
        for ev in &d.local_events {
            assert!(
                !matches!(ev.origin,
                    ratchet_formal::LocalOrigin::Recorded),
                "{}: recorded local origin for {}",
                entry.name, ev.name
            );
        }
        local_events += d.local_events.len();
        for site in &d.body_sites {
            prov_refs += site.locals_provenance.len();
            snapshot_entries += site.locals.len();
            max_prov = max_prov.max(site.locals_provenance.len());
            for seq in &site.locals_provenance {
                assert!(d.local_events.iter().any(|e| e.seq == *seq),
                    "{}: dangling provenance seq {seq}", entry.name);
            }
        }
        for site in &d.helper_sites {
            prov_refs += site.locals_provenance.len();
            snapshot_entries += site.locals.len();
            max_prov = max_prov.max(site.locals_provenance.len());
            for seq in &site.locals_provenance {
                assert!(d.local_events.iter().any(|e| e.seq == *seq),
                    "{}: dangling provenance seq {seq}", entry.name);
            }
        }
        renames += d.renames.len();
        body_sites += d.body_sites.len();
        helper_sites += d.helper_sites.len();
        raw_sigs += d.raw_helper_sigs.len();
        for site in &d.body_sites {
            if let Some(ratchet_formal::BodyInfer::Struct {
                fields, rest, ..
            }) = &site.infer
            {
                deriv_inputs += fields.len()
                    + usize::from(rest.is_some());
            }
        }
        for site in &d.helper_sites {
            deriv_inputs += site
                .args
                .iter()
                .filter(|a| matches!(
                    a, ratchet_formal::HelperArg::Val(..)))
                .count();
        }
        encoded += 1;
        actions += d.actions.len();
        edges += d.edges.len();
        touches += d.actions.iter().map(|a| a.summary.touches.len()).sum::<usize>();
    }
    assert_eq!(encoded, STDLIB_CORPUS.len());
    println!(
        "trust inputs: {renames} renames, {body_sites} body \
         sites, {helper_sites} helper sites, {raw_sigs} raw \
         helper sigs, {deriv_inputs} value derivations"
    );
    println!(
        "local snapshots: {prov_refs} provenance refs, \
         {local_events} unique binding events, \
         {snapshot_entries} snapshot entries, max {max_prov} \
         events per site, 0 recorded origins"
    );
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

/// Census mutation control: batch capacity through a
/// world const, frozen Vec family length from config, and
/// last-attribute-wins must reach the census exactly as
/// the raw declarations state them (the Lean `classifyField`
/// fixtures assert the same shapes in the mirror).
#[test]
fn tier3_scanner_census_mutation_control() {
    let src = "use ratchet::{cl_component, cl_impl, Pending, PendingBatch};\n\
        const CAP2: usize = 2 + 3;\n\
        #[cl_component(synth)]\n\
        pub struct PlantCL {\n\
            #[pending(vis = pipe)] pub b: PendingBatch<u8, CAP2>,\n\
            #[pending(vis = bypass)] pub slots: Vec<Pending<u8>>,\n\
            #[state] #[pending(vis = bypass)] pub slot: Pending<u8>,\n\
        }\n\
        #[cl_impl] impl PlantCL {\n\
            #[once] pub fn go(&mut self) { self.slot.set(1); }\n\
        }";
    let enc = encode(
        &[src],
        &EncodeConfig::new("PlantCL").field_len("slots", 3),
    )
    .expect("encode synthetic census");
    let d = &enc.scanner;
    let field = |n: &str| d.fields.iter().find(|f| f.name == n).unwrap();
    assert_eq!(field("b").kind, "batch");
    assert_eq!(field("b").vis.as_deref(), Some("pipe"));
    assert_eq!(field("b").cap, Some(5));
    assert_eq!(field("slots").kind, "pending");
    assert_eq!(field("slots").family, Some(3));
    // Last class attribute wins over the earlier #[state].
    assert_eq!(field("slot").kind, "pending");
    // Raw declarations carry the deciding shapes.
    let raw = |n: &str| d.raw_fields.iter().find(|f| f.name == n).unwrap();
    assert_eq!(raw("slots").field_len, Some(3));
    assert!(matches!(
        &raw("b").ty,
        RawType::Path { segments, .. } if segments == &["PendingBatch"]
    ));
    assert_eq!(raw("slot").attrs.len(), 2);
    assert!(d
        .world_consts
        .iter()
        .any(|(n, e)| n == "CAP2"
            && matches!(e, RawExpr::Binary { op, .. } if op == "Add")));
}

/// AST mutation control: compound assignment, radix
/// literal, and multi-segment path shapes must reach the
/// raw transcription distinctly (the Lean `abstractRaw`
/// fixture asserts the abstraction decisions).
#[test]
fn tier3_scanner_raw_ast_mutation_control() {
    let enc = synthetic(
        "pub struct PlantCL {\n\
             #[state] pub cnt: u64,\n\
             #[pending(vis = bypass)] pub slot: Pending<u8>,\n\
         }\n\
         #[cl_impl] impl PlantCL {\n\
             #[once] pub fn go(&mut self) {\n\
                 self.cnt += 0xB;\n\
                 self.slot.set(1);\n\
             }\n\
         }",
    );
    let d = &enc.scanner;
    fn has_compound_hex(e: &RawExpr) -> bool {
        match e {
            RawExpr::Binary { op, right, .. } => {
                op == "AddAssign"
                    && matches!(
                        &**right,
                        RawExpr::Lit { kind, text }
                            if kind == "int" && text == "0xB"
                    )
            }
            RawExpr::StmtExpr(e) => has_compound_hex(e),
            _ => false,
        }
    }
    let go = d.raw_methods.iter().find(|m| m.name == "go").unwrap();
    assert!(
        go.block.iter().any(has_compound_hex),
        "compound-assign hex shape missing from raw body: {:?}",
        go.block
    );
    // And the abstract AST carries the compound flag + value.
    fn has_abstract(e: &ScanExprAst) -> bool {
        match e {
            ScanExprAst::Binary {
                compound_assign,
                right,
                ..
            } => {
                *compound_assign
                    && matches!(&**right, ScanExprAst::LitInt(11))
            }
            _ => false,
        }
    }
    let method = d.methods.iter().find(|m| m.name == "go").unwrap();
    assert!(method.block.iter().any(|s| match s {
        ratchet_formal::ScanStmtAst::Expr(e) => has_abstract(e),
        _ => false,
    }));
}

/// Type-resolution mutation control: generic struct payload
/// expansion (first definition wins over a duplicate),
/// config type parameter payload, and a plain method whose
/// signature does not resolve must reach the derivation
/// exactly as the Lean `resolveTy` fixtures assert them.
#[test]
fn tier3_scanner_tyres_mutation_control() {
    let src = "use ratchet::{cl_component, cl_impl, Bits, Pending};\n\
        pub struct Wrap<T, const W: usize> {\n\
            pub v: Bits<W>,\n\
            pub x: T,\n\
        }\n\
        pub struct Wrap { pub y: bool }\n\
        #[cl_component(synth)]\n\
        pub struct PlantCL {\n\
            #[pending] pub slot: Pending<T>,\n\
            #[state] pub w: Wrap<u16, 8>,\n\
        }\n\
        #[cl_impl] impl PlantCL {\n\
            #[callee] pub fn set_slot(&mut self, v: T) {\n\
                self.slot.set(v);\n\
            }\n\
            pub fn make(&mut self, x: Mystery) -> Mystery { x }\n\
        }";
    let enc = encode(
        &[src],
        &EncodeConfig::new("PlantCL").type_param("T", "u64"),
    )
    .expect("encode synthetic tyres");
    let d = &enc.scanner;
    let payload = |n: &str| {
        let i = d.fields.iter().position(|f| f.name == n).unwrap();
        &d.field_payloads[i]
    };
    assert_eq!(
        payload("slot"),
        &vec![TyRes::Int { width: 64, signed: false, bits: false }]
    );
    assert_eq!(
        payload("w"),
        &vec![TyRes::Struct(
            "Wrap".into(),
            Box::new(TyRes::Cons(
                Box::new(TyRes::Field(
                    "v".into(),
                    Box::new(TyRes::Int {
                        width: 8,
                        signed: false,
                        bits: true,
                    }),
                )),
                Box::new(TyRes::Cons(
                    Box::new(TyRes::Field(
                        "x".into(),
                        Box::new(TyRes::Int {
                            width: 16,
                            signed: false,
                            bits: false,
                        }),
                    )),
                    Box::new(TyRes::Nil),
                )),
            )),
        )]
    );
    // Duplicate definition kept in inventory; first wins.
    let wraps: Vec<_> =
        d.world_structs.iter().filter(|w| w.name == "Wrap").collect();
    assert_eq!(wraps.len(), 2);
    assert_eq!(wraps[0].params.len(), 2);
    assert!(d
        .cfg_type_params
        .iter()
        .any(|(n, t)| n == "T" && t.is_some()));
    let make = d.raw_methods.iter().find(|m| m.name == "make").unwrap();
    assert_eq!(make.sig_args, vec![("x".to_string(), Some(false))]);
    assert!(!make.ret_resolve_ok);
    assert_eq!(make.resolved_args, vec![TyRes::Unit]);
    assert_eq!(make.resolved_ret, TyRes::Unit);
    let set = d
        .raw_methods
        .iter()
        .find(|m| m.name == "set_slot")
        .unwrap();
    assert_eq!(set.sig_args, vec![("v".to_string(), Some(true))]);
    assert_eq!(
        set.resolved_args,
        vec![TyRes::Int { width: 64, signed: false, bits: false }]
    );
}

/// Hierarchy bind mutation control: a top caller field no
/// top method touches forwards; one a top method touches
/// binds internally; shape-mismatched and duplicate binds
/// refuse by name. The Lean `deriveBinds` fixture asserts
/// the same classification shapes in the mirror.
#[test]
fn tier3_scanner_hierarchy_bind_mutation_control() {
    let src = "use ratchet::{\n\
            bind, cl_component, cl_impl, Caller, CompHandle,\n\
            Pending, Sim,\n\
        };\n\
        #[cl_component(synth)]\n\
        pub struct LeafCL {\n\
            #[pending] pub req: Pending<u64>,\n\
            #[pending] pub req2: Pending<u64>,\n\
        }\n\
        #[cl_impl] impl LeafCL {\n\
            #[callee] pub fn recv(&mut self, msg: u64) {\n\
                self.req.set(msg);\n\
            }\n\
            #[callee] pub fn recv2(&mut self, msg: u64) {\n\
                self.req2.set(msg);\n\
            }\n\
        }\n\
        impl LeafCL {\n\
            pub fn construct() -> Self { Self::cl_new() }\n\
        }\n\
        #[cl_component(synth)]\n\
        pub struct TopCL {\n\
            #[caller] pub send: Caller<u64, ()>,\n\
            #[caller] pub int_send: Caller<u64, ()>,\n\
            pub leaf: CompHandle<LeafCL>,\n\
        }\n\
        impl TopCL {\n\
            pub fn construct(sim: &mut Sim) -> CompHandle<TopCL> {\n\
                let leaf = sim.add(LeafCL::construct());\n\
                let top = sim.add(TopCL::cl_new(leaf.clone()));\n\
                bind(&mut top.borrow_mut().send, &leaf,\n\
                     LeafCL::recv_ref());\n\
                bind(&mut top.borrow_mut().int_send, &leaf,\n\
                     LeafCL::recv2_ref());\n\
                top\n\
            }\n\
        }\n\
        #[cl_impl] impl TopCL {\n\
            #[once] pub fn forward(&mut self) {\n\
                assert!(self.int_send.rdy());\n\
            }\n\
        }";
    let enc = encode(&[src], &EncodeConfig::new("TopCL"))
        .expect("encode synthetic hierarchy");
    let d = &enc.scanner;
    assert_eq!(
        d.binds,
        vec![("int_send".to_string(), "leaf__recv2".to_string())]
    );
    assert_eq!(
        d.forwarded,
        vec![("send".to_string(), "leaf__recv".to_string())]
    );
    let hier = d.hierarchy.as_ref().expect("hierarchy raw inputs");
    assert_eq!(hier.instances.len(), 1);
    assert_eq!(hier.instances[0].0, "leaf");
    assert_eq!(hier.top_fields.len(), 3);
    assert_eq!(hier.construct.len(), 5);
    // Shape-mismatched bind refuses by name.
    let bad = src.replace(
        "#[caller] pub send: Caller<u64, ()>",
        "#[caller] pub send: Caller<u32, ()>",
    );
    let e = encode(&[&bad], &EncodeConfig::new("TopCL"))
        .err()
        .expect("shape-mismatched bind must refuse");
    assert!(e.contains("shape mismatch"), "{e}");
    // Duplicate bind of one caller field refuses by name.
    let dup = src.replace(
        "bind(&mut top.borrow_mut().int_send, &leaf,",
        "bind(&mut top.borrow_mut().send, &leaf,",
    );
    let e = encode(&[&dup], &EncodeConfig::new("TopCL"))
        .err()
        .expect("duplicate bind must refuse");
    assert!(e.contains("bound twice"), "{e}");
}

/// Body-renaming mutation control: a subcomponent method
/// touching `self.req` inside a macro and a guard must
/// record pre/post token trees differing exactly by the
/// rename (the Lean `renameTokens` fixture asserts the
/// same decision in the mirror).
#[test]
fn tier3_scanner_rename_mutation_control() {
    let src = "use ratchet::{bind, cl_component, cl_impl, Caller, \
        CompHandle, Pending, Sim};\n\
        #[cl_component(synth)]\n\
        pub struct LeafCL { #[pending] pub req: Pending<u64> }\n\
        #[cl_impl] impl LeafCL {\n\
            #[callee] pub fn recv(&mut self, msg: u64) {\n\
                assert!(!self.req.valid());\n\
                self.req.set(msg);\n\
            }\n\
        }\n\
        impl LeafCL { pub fn construct() -> Self { Self::cl_new() } }\n\
        #[cl_component(synth)]\n\
        pub struct TopCL {\n\
            #[caller] pub send: Caller<u64, ()>,\n\
            pub leaf: CompHandle<LeafCL>,\n\
        }\n\
        impl TopCL {\n\
            pub fn construct(sim: &mut Sim) -> CompHandle<TopCL> {\n\
                let leaf = sim.add(LeafCL::construct());\n\
                let top = sim.add(TopCL::cl_new(leaf.clone()));\n\
                bind(&mut top.borrow_mut().send, &leaf,\n\
                     LeafCL::recv_ref());\n\
                top\n\
            }\n\
        }\n\
        #[cl_impl] impl TopCL {}";
    let enc = encode(&[src], &EncodeConfig::new("TopCL"))
        .expect("encode synthetic hierarchy rename");
    let d = &enc.scanner;
    let r = d
        .renames
        .iter()
        .find(|r| r.method == "leaf__recv")
        .expect("leaf__recv rename record");
    assert!(r
        .rename
        .contains(&("req".to_string(), "leaf__req".to_string())));
    fn idents(toks: &[ratchet_formal::RawToken], out: &mut Vec<String>) {
        for t in toks {
            match t {
                ratchet_formal::RawToken::Ident(n) => out.push(n.clone()),
                ratchet_formal::RawToken::Group(_, inner) => {
                    idents(inner, out)
                }
                _ => {}
            }
        }
    }
    let (mut pre, mut post) = (Vec::new(), Vec::new());
    idents(&r.block_pre, &mut pre);
    idents(&r.block_post, &mut post);
    assert!(pre.iter().any(|n| n == "req"), "{pre:?}");
    assert!(!post.iter().any(|n| n == "req"), "{post:?}");
    assert!(post.iter().any(|n| n == "leaf__req"), "{post:?}");
    // Reparse shapes: pre shape names `req`, post shape
    // names only the renamed member (Lean `renameRaw`
    // recomputes the post shape from the pre shape).
    let pre_shape = format!("{:?}", r.block_pre_shape);
    let post_shape = format!("{:?}", r.block_post_shape);
    assert!(pre_shape.contains("\"req\""), "{pre_shape}");
    assert!(!post_shape.contains("\"req\""), "{post_shape}");
    assert!(post_shape.contains("leaf__req"), "{post_shape}");
    // Plain components record no renames.
    let plain = synthetic(
        "pub struct PlantCL { #[state] pub o: u8 }\n\
         #[cl_impl] impl PlantCL {\n\
             #[once] pub fn go(&mut self) { self.o = 1; }\n\
         }",
    );
    assert!(plain.scanner.renames.is_empty());
}

/// Body-local resolution mutation control: cast, struct
/// literal inference, and helper inference sites must be
/// recorded with their resolved types (the Lean
/// `bodySiteOk`/`helperSiteOk` fixtures assert the same
/// decisions in the mirror).
#[test]
fn tier3_scanner_body_site_mutation_control() {
    let src = "use ratchet::{cl_component, cl_impl, Bits};\n\
        pub struct Wrap<T, const W: usize> { pub v: Bits<W>, pub x: T }\n\
        fn widen<const W: usize>(b: Bits<W>) -> Bits<W> { b }\n\
        #[cl_component(synth)]\n\
        pub struct PlantCL { #[state] pub o: u64 }\n\
        #[cl_impl] impl PlantCL {\n\
            #[once] pub fn go(&mut self) {\n\
                let w = Wrap { v: Bits::<8>::from_u64(3), x: 5u16 };\n\
                let b = widen(w.v);\n\
                self.o = (b.to_u64() as u64) + (w.x as u64);\n\
            }\n\
        }";
    let enc = encode(&[src], &EncodeConfig::new("PlantCL"))
        .expect("encode synthetic body sites");
    let d = &enc.scanner;
    let kinds: Vec<&str> =
        d.body_sites.iter().map(|s| s.kind.as_str()).collect();
    assert!(kinds.contains(&"cast"), "{kinds:?}");
    assert!(kinds.contains(&"struct-literal"), "{kinds:?}");
    let lit = d
        .body_sites
        .iter()
        .find(|s| s.kind == "struct-literal")
        .unwrap();
    // Inference binds T=u16, W=8 from the field values.
    assert_eq!(
        lit.resolved,
        Some(TyRes::Struct(
            "Wrap".to_string(),
            Box::new(TyRes::Cons(
                Box::new(TyRes::Field(
                    "v".to_string(),
                    Box::new(TyRes::Int {
                        width: 8,
                        signed: false,
                        bits: true
                    })
                )),
                Box::new(TyRes::Cons(
                    Box::new(TyRes::Field(
                        "x".to_string(),
                        Box::new(TyRes::Int {
                            width: 16,
                            signed: false,
                            bits: false
                        })
                    )),
                    Box::new(TyRes::Nil)
                ))
            ))
        ))
    );
    let helper = d
        .helper_sites
        .iter()
        .find(|s| s.name == "widen")
        .expect("widen helper site");
    assert_eq!(
        helper.ret_resolved,
        Some(TyRes::Int { width: 8, signed: false, bits: true })
    );
    // Trust inputs: field value derivation trees and the
    // helper argument derivation are recorded (Lean
    // `typeOfDeriv` recomputes the recorded types), the
    // locals snapshot carries `w`, and the raw helper
    // signature inventory transcribes `widen`.
    let Some(ratchet_formal::BodyInfer::Struct { fields, .. }) =
        &lit.infer
    else {
        panic!("struct infer");
    };
    let v_deriv = format!("{:?}", fields[0].2);
    assert!(v_deriv.contains("from_u64"), "{v_deriv}");
    assert!(helper.locals.iter().any(|(n, _)| n == "w"));
    let arg_deriv = match &helper.args[0] {
        ratchet_formal::HelperArg::Val(_, d) => format!("{d:?}"),
        other => panic!("helper arg {other:?}"),
    };
    assert!(arg_deriv.contains("\"v\""), "{arg_deriv}");
    let widen = d
        .raw_helper_sigs
        .iter()
        .find(|s| s.name == "widen")
        .expect("widen raw sig");
    assert_eq!(widen.inputs.len(), 1);
    assert_eq!(widen.inputs[0].kind, "typed-ident");
    assert_eq!(widen.inputs[0].name.as_deref(), Some("b"));
    assert!(widen.ret.is_some());
}
