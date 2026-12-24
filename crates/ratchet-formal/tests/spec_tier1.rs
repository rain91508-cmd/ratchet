//! Tier 1 spec reuse gates, re-gated for Tier 2: closed
//! `#[spec]` helpers are named define-fun applications;
//! captured-leaf specs keep Tier 1 expansion. Differential:
//! define-fun form expanded back (`expand_apps`) is
//! byte-identical to the hand-inlined contract, and spec
//! identity is named on the contract. Negatives: recursion,
//! division in spec body, wrong arity/type, capture, unknown
//! spec — all refused by name.

use ratchet_formal::corpus::*;
use ratchet_formal::prop::Prop;
use ratchet_formal::spec::SpecPredicate;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::{encode, EncodeConfig};

fn contracts_debug(enc: &ratchet_formal::Encoded) -> String {
    // Tier 2 re-gate: compare predicates with spec
    // applications expanded back to the Tier 1 form.
    let mut out = String::new();
    for c in &enc.contracts {
        let defs: std::collections::BTreeMap<String, ratchet_formal::FunDef> = c
            .spec_defs
            .iter()
            .map(|d| (d.name.clone(), d.clone()))
            .collect();
        out.push_str(&format!(
            "{}.{} req={:?} ens={:?} arg={:?} ret={:?}\n",
            c.component,
            c.method,
            c.requires.expand_apps(&defs),
            c.ensures.expand_apps(&defs),
            c.arg_shape,
            c.ret_shape
        ));
    }
    out
}

/// Corpus differential: BypassQueue / CcFifo / Arbiter
/// contracts rewritten via specs encode byte-identically to
/// the hand-inlined source text.
#[test]
fn spec_corpus_differential_byte_identical() {
    let cases: Vec<(&str, Vec<(&str, &str)>)> = vec![
        (
            "BypassQueueCL",
            vec![
                (
                    "#[requires(queue_has_room(self.count, N as u32))]",
                    "#[requires(self.count < N as u32)]",
                ),
                (
                    "#[requires(queue_nonempty(self.count))]",
                    "#[requires(self.count > 0)]",
                ),
            ],
        ),
        (
            "CcFifoCL",
            vec![(
                "#[requires(fifo_has_room(self.count, DEPTH as u32) && batch_has_room(self.push_batch.len()))]\n    #[ensures(ok && batch_grew(self.push_batch.len(), post(self.push_batch.len())))]",
                "#[requires(self.count < DEPTH as u32 && self.push_batch.len() < 1)]\n    #[ensures(ok && post(self.push_batch.len()) == self.push_batch.len() + 1)]",
            )],
        ),
        (
            "ArbiterCL",
            vec![(
                "#[requires(index_in_range(idx, N as usize) && slot_free(self.req[idx].valid(), self.req[idx].consumed()))]",
                "#[requires(idx < N as usize && (!self.req[idx].valid() || self.req[idx].consumed()))]",
            )],
        ),
    ];
    for (name, replacements) in cases {
        let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
        let spec_enc = encode_corpus_entry(entry)
            .unwrap_or_else(|e| panic!("encode {name} (spec form): {e}"));
        let sources = stdlib_sources(entry.file);
        for (from, _) in &replacements {
            assert!(
                sources.iter().any(|src| src.contains(from)),
                "{name}: spec form not found: {from}"
            );
        }
        let inlined: Vec<String> = sources
            .iter()
            .map(|src| {
                let mut out = src.to_string();
                for (from, to) in &replacements {
                    out = out.replace(from, to);
                }
                out
            })
            .collect();
        let refs: Vec<&str> = inlined.iter().map(|s| s.as_str()).collect();
        let inline_enc = encode(&refs, &corpus_config(name))
            .unwrap_or_else(|e| panic!("encode {name} (inlined form): {e}"));
        assert_eq!(
            contracts_debug(&spec_enc),
            contracts_debug(&inline_enc),
            "{name}: spec contracts (expanded back) differ from hand-inlined"
        );
        // Spec identity is named on the spec-form contracts.
        assert!(
            spec_enc
                .contracts
                .iter()
                .any(|c| !c.specs_used.is_empty() && !c.spec_defs.is_empty()),
            "{name}: spec identity/defs not recorded"
        );
        assert_eq!(
            format!("{:?}", spec_enc.ts.step),
            format!("{:?}", inline_enc.ts.step),
            "{name}: transition step differs"
        );
        println!("{name}: spec differential (define-fun expanded back) byte-identical");
    }
}

fn plant(spec_src: &str, attr: &str) -> String {
    format!(
        "use ratchet::{{cl_component, cl_impl, spec, Pending}};\n\
         {spec_src}\n\
         #[cl_component(synth)]\n\
         pub struct PlantCL {{ #[state] pub count: u32, #[pending] pub req: Pending<u8> }}\n\
         #[cl_impl] impl PlantCL {{\n\
             #[callee] {attr} pub fn go(&mut self, v: u8) {{ self.req.set(v); }}\n\
         }}"
    )
}

fn encode_err(src: &str) -> String {
    encode(&[src], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("must refuse by name")
}

#[test]
fn spec_negative_controls_refuse_by_name() {
    // Recursive spec (direct).
    let e = encode_err(&plant(
        "#[spec] pub fn loop_spec(x: u32) -> bool { loop_spec(x) }",
        "#[requires(loop_spec(self.count))]",
    ));
    assert!(e.contains("recursive spec `loop_spec`"), "{e}");
    // Mutual recursion.
    let e = encode_err(&plant(
        "#[spec] pub fn a_spec(x: u32) -> bool { b_spec(x) }\n\
         #[spec] pub fn b_spec(x: u32) -> bool { a_spec(x) }",
        "#[requires(a_spec(self.count))]",
    ));
    assert!(e.contains("recursive spec `a_spec`"), "{e}");
    // Tier 2 division in spec body: const divisor admitted;
    // const-zero divisor refuses at use site naming spec.
    encode(
        &[&plant(
            "#[spec] pub fn div_spec(x: u32) -> bool { x / 2 > 0 }",
            "#[requires(div_spec(self.count))]",
        )],
        &EncodeConfig::new("PlantCL"),
    )
    .expect("const-divisor division in spec admitted (Tier 2)");
    let e = encode_err(&plant(
        "#[spec] pub fn div_spec(x: u32) -> bool { x / 0 > 0 }",
        "#[requires(div_spec(self.count))]",
    ));
    assert!(e.contains("in spec `div_spec`") && e.contains("division"), "{e}");
    // Wrong arity.
    let e = encode_err(&plant(
        "#[spec] pub fn room(count: u32, cap: u32) -> bool { count < cap }",
        "#[requires(room(self.count))]",
    ));
    assert!(e.contains("spec `room` takes 2"), "{e}");
    // Wrong type: bool argument for integer parameter.
    let e = encode_err(&plant(
        "#[spec] pub fn room(count: u32, cap: u32) -> bool { count < cap }",
        "#[requires(room(self.req.valid(), 4))]",
    ));
    assert!(e.contains("spec `room` parameter `count`"), "{e}");
    // Wrong type: integer argument for bool parameter.
    let e = encode_err(&plant(
        "#[spec] pub fn free(valid: bool) -> bool { !valid }",
        "#[requires(free(self.count))]",
    ));
    assert!(e.contains("spec `free` parameter `valid`"), "{e}");
    // Unknown spec / non-spec call.
    let e = encode_err(&plant("", "#[requires(nope_spec(self.count))]"));
    assert!(e.contains("nope_spec"), "{e}");
    // Capture: spec body naming the method argument `v`.
    let e = encode_err(&plant(
        "#[spec] pub fn cap_spec(x: u32) -> bool { x > 0 && v > 0 }",
        "#[requires(cap_spec(self.count))]",
    ));
    assert!(e.contains("captures method argument `v`"), "{e}");
    // ok inside spec used from requires: outcome-leaf refusal.
    let e = encode_err(&plant(
        "#[spec] pub fn ok_spec(x: u32) -> bool { ok && x > 0 }",
        "#[requires(ok_spec(self.count))]",
    ));
    assert!(e.contains("ok"), "{e}");
    // Tier 2 value spec definition admitted; a non-scalar
    // return type refuses by name.
    encode(
        &[&plant(
            "#[spec] pub fn val_spec(x: u32) -> u32 { x + 1 }",
            "#[requires(val_spec(self.count) > 0)]",
        )],
        &EncodeConfig::new("PlantCL"),
    )
    .expect("value spec admitted (Tier 2)");
    let e = encode_err(&plant(
        "#[spec] pub fn val_spec(x: u32) -> f32 { x as f32 }",
        "#[requires(self.count > 0)]",
    ));
    assert!(e.contains("val_spec"), "{e}");
    println!("spec negative controls: all refused by name");
}

#[test]
fn spec_hygiene_old_post_ok_bind_at_call_site() {
    // Body free leaves (self/ok/post) bind at the call site;
    // parameters bind to argument expressions. Expanded form
    // must equal the hand-inlined ensures exactly.
    let spec_src = plant(
        "#[spec] pub fn grew(pre: u32) -> bool { ok && post(self.count) == pre + 1 }",
        "#[ensures(grew(self.count))]",
    );
    let inline_src = plant(
        "",
        "#[ensures(ok && post(self.count) == self.count + 1)]",
    );
    let a = encode(&[&spec_src], &EncodeConfig::new("PlantCL")).expect("spec form");
    let b = encode(&[&inline_src], &EncodeConfig::new("PlantCL")).expect("inline form");
    assert_eq!(contracts_debug(&a), contracts_debug(&b));
    // Nested spec call + parameter shadowing a census name:
    // inner parameter `count` binds to the argument, not the
    // state leaf.
    let nested = plant(
        "#[spec] pub fn inner(count: u32) -> bool { count > 0 }\n\
         #[spec] pub fn outer(x: u32) -> bool { inner(x) && x < 10 }",
        "#[requires(outer(self.count))]",
    );
    let nested_inline = plant("", "#[requires(self.count > 0 && self.count < 10)]");
    let a = encode(&[&nested], &EncodeConfig::new("PlantCL")).expect("nested spec");
    let b = encode(&[&nested_inline], &EncodeConfig::new("PlantCL")).expect("nested inline");
    assert_eq!(contracts_debug(&a), contracts_debug(&b));
    println!("spec hygiene: old/post/ok call-site binding identical to inline");
}

#[test]
fn spec_in_invariant_and_property() {
    let src = "use ratchet::{cl_component, cl_impl, invariant, spec, Pending};\n\
        #[spec] pub fn count_pos(c: u32) -> bool { c > 0 }\n\
        #[invariant(count_pos(count))]\n\
        #[cl_component(synth)]\n\
        pub struct PlantCL { #[state] pub count: u32, #[pending] pub req: Pending<u8> }\n\
        #[cl_impl] impl PlantCL {\n\
            #[callee] pub fn go(&mut self, v: u8) { self.req.set(v); }\n\
        }";
    let enc = encode(&[src], &EncodeConfig::new("PlantCL")).expect("invariant spec");
    assert_eq!(enc.invariant, Some(Prop::cmp("count", ">", 0)));
    // Recursive spec in invariant refuses by name.
    let bad = src.replace("c > 0", "count_pos(c)");
    let e = encode(&[&bad], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("recursive invariant spec must refuse");
    assert!(e.contains("recursive spec `count_pos`"), "{e}");
    println!("spec in invariant: expands, recursion refused");
}

#[test]
fn spec_in_sva_macro() {
    let props = ratchet::sva! {
        census(count, valid);
        spec count_pos(c) = c > 0;
        spec ready(c, v) = count_pos(c) && v;
        assert property (@(posedge clk) ready(count, valid));
    };
    assert_eq!(props.len(), 1);
    assert_eq!(
        props[0].prop,
        Prop::And(vec![Prop::cmp("count", ">", 0), Prop::leaf("valid")])
    );
    println!("spec in sva!: in-block declaration expands");
}

#[test]
fn spec_combinator_form() {
    let room = SpecPredicate::new(
        "room",
        vec![
            ("count".into(), Sort::Bv(32), false),
            ("cap".into(), Sort::Bv(32), false),
        ],
        Expr::ult(Expr::bv_var("count", 32), Expr::bv_var("cap", 32)),
    )
    .expect("spec predicate");
    let app = room
        .call(vec![
            Expr::bv_var("pre:count", 32),
            Expr::bv(4, 32),
        ])
        .expect("spec call");
    // Tier 2: call is a named application of the definition.
    assert_eq!(
        app,
        Expr::App(
            room.fun_def().name,
            vec![Expr::bv_var("pre:count", 32), Expr::bv(4, 32)],
            ratchet_formal::smt::Sort::Bool
        )
    );
    let expanded = room
        .expand(vec![
            Expr::bv_var("pre:count", 32),
            Expr::bv(4, 32),
        ])
        .expect("spec expand");
    assert_eq!(
        expanded,
        Expr::ult(Expr::bv_var("pre:count", 32), Expr::bv(4, 32))
    );
    let e = room.call(vec![Expr::bv_var("pre:count", 32)]).unwrap_err();
    assert!(e.contains("spec `room` takes 2"), "{e}");
    let e = room
        .call(vec![Expr::Bool(true), Expr::bv(4, 32)])
        .unwrap_err();
    assert!(e.contains("parameter `count`"), "{e}");
    println!("spec combinator form: named application + expansion + refusals");
}
