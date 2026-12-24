//! Auto-narrow tests (SPEC §13 v0.26): domain unit tests,
//! analysis (assignments, config/const-generic relations,
//! contract carry-over), transformer integration (opt-in,
//! obligation ladder, saturate/formal, keep-wide reasons),
//! wide-vs-narrow equivalence incl. fault matching and the
//! wrap-vs-fault mutation, and the StorageManager
//! measurement.

use ratchet::Bits;
use ratchet_autosynth::{
    analyze_source, bits_for_hi, clog2_i128, run_differential, run_stateful_differential,
    transform_source, width_for_hi, AutoConfig, BoundExpr, BoundFact, BoundSource, Interval,
    NarrowConfig, Rung, StimulusRng, WidthExpr,
};
use std::collections::HashMap;
use std::path::PathBuf;

fn narrow_config() -> NarrowConfig {
    NarrowConfig {
        enabled: true,
        ..NarrowConfig::default()
    }
}

fn analyze(src: &str) -> ratchet_autosynth::NarrowAnalysis {
    analyze_source("test.rs", src, &narrow_config()).expect("analysis")
}

fn transform_narrow(src: &str) -> ratchet_autosynth::transform::TransformOutput {
    let config = AutoConfig {
        narrow: narrow_config(),
        ..AutoConfig::default()
    };
    transform_source("test.rs", src, &config).expect("transform")
}

// ---------- domain ----------

#[test]
fn bound_expr_affine_and_clog2() {
    let depth = BoundExpr::param("DEPTH");
    assert_eq!(format!("{}", depth.add_const(-1)), "DEPTH - 1");
    assert_eq!(
        format!("{}", depth.mul_const(2).add_const(3)),
        "2*DEPTH + 3"
    );
    assert_eq!(
        format!("{}", BoundExpr::clog2_param("DEPTH").add_const(1)),
        "clog2(DEPTH) + 1"
    );
    let mut values = HashMap::new();
    values.insert("DEPTH".to_string(), 64u64);
    assert_eq!(depth.add_const(-1).eval(&values), Some(63));
    assert_eq!(BoundExpr::clog2_param("DEPTH").eval(&values), Some(6));
    assert_eq!(clog2_i128(1), 0);
    assert_eq!(clog2_i128(5), 3);
    assert_eq!(bits_for_hi(0), 1);
    assert_eq!(bits_for_hi(15), 4);
    assert_eq!(bits_for_hi(16), 5);
    // Width spelling: hi = DEPTH - 1 -> clog2(DEPTH).
    let w = width_for_hi(&depth.add_const(-1), &HashMap::new()).unwrap();
    assert_eq!(format!("{w}"), "clog2(DEPTH)");
    // Known parameter value -> literal width.
    let w = width_for_hi(&depth.add_const(-1), &values).unwrap();
    assert_eq!(w, WidthExpr::Literal(6));
    // hi = DEPTH -> clog2(DEPTH + 1).
    let w = width_for_hi(&depth, &HashMap::new()).unwrap();
    assert_eq!(format!("{w}"), "clog2(DEPTH + 1)");
}

#[test]
fn interval_join_widen_known_bits() {
    let a = Interval::range(BoundExpr::constant(0), BoundExpr::constant(3));
    let b = Interval::at_most(BoundExpr::param("DEPTH").add_const(-1));
    let joined = a.join(&b);
    // max(3, DEPTH - 1) <= DEPTH + 3 soundly (join slack
    // at DEPTH = 0).
    assert_eq!(format!("{}", joined.hi.unwrap()), "DEPTH + 3");
    let mut floors = HashMap::new();
    floors.insert("DEPTH".to_string(), 8i128);
    let joined = Interval::exact(0).join_with_lo(&b, &floors);
    assert_eq!(format!("{}", joined.hi.unwrap()), "DEPTH - 1");

    // Widening jumps to the ceiling, then is stable.
    let cur = Interval::at_most(BoundExpr::constant(1));
    let next = Interval::at_most(BoundExpr::constant(2));
    let ceiling = BoundExpr::param("DEPTH");
    let widened = cur.widen(&next, Some(&ceiling));
    assert_eq!(format!("{}", widened.hi.as_ref().unwrap()), "DEPTH");
    let widened2 = widened.widen(&next, Some(&ceiling));
    assert_eq!(widened, widened2);

    // Known-bits: x & 0xF bounds hi even when interval top.
    let mut masked = Interval::top();
    masked.known_zero = !0xFu64;
    assert_eq!(
        masked.effective_hi(),
        Some(BoundExpr::constant(15)),
        "known-zero mask bounds the value"
    );
    // Bottom joins away (diverging branch).
    assert_eq!(Interval::bottom().join(&a), a);
}

// ---------- analysis ----------

const FIFO: &str = r#"
use ratchet::{cl_component, cl_impl};
#[cl_component]
pub struct FifoCL<const DEPTH: usize> {
    #[state(default = 0)]
    head: usize,
    #[state(default = 0)]
    tail: usize,
    #[state(default = [0u64; DEPTH])]
    data: [u64; DEPTH],
}
impl<const DEPTH: usize> FifoCL<DEPTH> {
    pub fn construct() -> Self {
        assert!(DEPTH >= 2, "depth");
        Self::cl_new()
    }
}
#[cl_impl]
impl<const DEPTH: usize> FifoCL<DEPTH> {
    #[callee]
    pub fn push(&mut self, v: u64) {
        self.data[self.tail] = v;
        self.tail = (self.tail + 1) % DEPTH;
    }
    #[callee]
    pub fn pop(&mut self) -> u64 {
        let v = self.data[self.head];
        self.head = (self.head + 1) % DEPTH;
        v
    }
}
"#;

#[test]
fn analysis_fifo_construction_rung() {
    let analysis = analyze(FIFO);
    for name in ["FifoCL.head", "FifoCL.tail"] {
        let site = analysis
            .site(name)
            .unwrap_or_else(|| panic!("missing {name}:\n{}", analysis.render_markdown()));
        assert_eq!(site.rung, Rung::Construction, "{name}: {}", site.reason);
        assert_eq!(format!("{}", site.width.as_ref().unwrap()), "clog2(DEPTH)");
        assert!(site.rewritten, "{name} should rewrite");
    }
    assert!(
        analysis
            .param_facts
            .iter()
            .any(|f| f.contains("DEPTH >= 2")),
        "construct assert harvested: {:?}",
        analysis.param_facts
    );
}

#[test]
fn analysis_contract_and_assert_carryover() {
    let src = r#"
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            head: usize,
            #[state(default = 0)]
            cnt: usize,
        }
        impl<const DEPTH: usize> C<DEPTH> {
            #[requires(idx < DEPTH)]
            #[ensures(ret < DEPTH)]
            pub fn get(&self, idx: usize) -> usize { idx }
            pub fn set(&mut self, v: usize) {
                assert!(v < DEPTH, "bound");
                self.head = v;
            }
            pub fn bump(&mut self) {
                if self.cnt < DEPTH {
                    self.cnt = self.cnt + 1;
                }
            }
        }
    "#;
    let analysis = analyze(src);
    let idx = analysis.site("get.idx").expect("get.idx");
    assert_eq!(idx.rung, Rung::RuntimeAssert);
    assert!(
        idx.provenance.iter().any(|p| p.contains("requires")),
        "{:?}",
        idx.provenance
    );
    let ret = analysis.site("get -> ret").expect("get ret");
    assert_eq!(format!("{}", ret.width.as_ref().unwrap()), "clog2(DEPTH)");
    let summary = analysis
        .summaries
        .iter()
        .find(|s| s.name == "get")
        .expect("get summary");
    assert_eq!(summary.param_preconditions.len(), 1);
    assert_eq!(summary.param_preconditions[0].2, BoundSource::Requires);
    assert!(summary.return_bound.is_some());
    // Assert-harvested bound makes head runtime-assert rung
    // (proven top, obligated DEPTH - 1).
    let head = analysis.site("C.head").expect("head");
    assert_eq!(head.rung, Rung::RuntimeAssert, "{}", head.reason);
    // Branch refinement: cnt < DEPTH arm, cnt + 1 <= DEPTH.
    let cnt = analysis.site("C.cnt").expect("cnt");
    assert_eq!(
        format!("{}", cnt.obligated.hi.clone().unwrap()),
        "DEPTH",
        "branch-refined bound"
    );
}

#[test]
fn analysis_invariant_and_config_fact() {
    let src = r#"
        #[invariant(free_count <= DEPTH)]
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            free_count: usize,
            #[state(default = 0)]
            other: usize,
        }
        impl<const DEPTH: usize> C<DEPTH> {
            pub fn dec(&mut self) { self.free_count -= 1; }
            pub fn inc(&mut self) { self.other += 1; }
        }
    "#;
    let mut config = narrow_config();
    config.bound_facts.push(BoundFact {
        target: "other".into(),
        predicate: "other <= DEPTH".into(),
        source: BoundSource::Config,
        width: None,
    });
    let analysis = analyze_source("test.rs", src, &config).expect("analysis");
    let free = analysis.site("C.free_count").expect("free_count");
    // Proven [0, 0] fits the invariant width: construction
    // rung, invariant still in provenance.
    assert_eq!(free.rung, Rung::Construction, "{}", free.reason);
    assert!(
        free.provenance.iter().any(|p| p.contains("invariant")),
        "{:?}",
        free.provenance
    );
    let other = analysis.site("C.other").expect("other");
    assert_eq!(other.rung, Rung::RuntimeAssert);
    assert_eq!(
        format!("{}", other.width.as_ref().unwrap()),
        "clog2(DEPTH + 1)"
    );
}

#[test]
fn analysis_transfer_mask_shift_min_max_mod() {
    let src = r#"
        pub fn f(x: usize, y: usize) -> usize {
            let a: usize = x & 0xFF;
            let b: usize = y % 16;
            let c: usize = a.min(100);
            let d: usize = b << 2;
            let e: usize = d >> 1;
            let g: usize = c.max(e);
            g
        }
    "#;
    let analysis = analyze(src);
    let width = |name: &str| {
        let site = analysis
            .site(name)
            .unwrap_or_else(|| panic!("{name}:\n{}", analysis.render_markdown()));
        site.width.clone().map(|w| format!("{w}"))
    };
    assert_eq!(width("f.a").as_deref(), Some("8"), "mask");
    assert_eq!(width("f.b").as_deref(), Some("4"), "mod const");
    assert_eq!(width("f.c").as_deref(), Some("7"), "min const 100");
    assert_eq!(width("f.d").as_deref(), Some("6"), "shift left");
    assert_eq!(width("f.e").as_deref(), Some("5"), "shift right");
    assert!(width("f.g").is_some(), "max of bounded");
    for name in ["f.a", "f.b", "f.c"] {
        assert_eq!(analysis.site(name).unwrap().rung, Rung::Construction);
        assert!(
            analysis.site(name).unwrap().rewritten,
            "{name} annotated local"
        );
    }
}

#[test]
fn analysis_counting_loop_and_keep_wide_reasons() {
    let src = r#"
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            free_count: usize,
            #[state(default = 0)]
            signed: isize,
        }
        impl<const DEPTH: usize> C<DEPTH> {
            pub fn walk(&self) -> usize {
                let mut steps = 0;
                let mut cnt = 0;
                while steps < DEPTH {
                    cnt += 1;
                    steps += 1;
                }
                cnt
            }
            pub fn dec(&mut self) { self.free_count -= 1; }
            pub fn inc(&mut self) { self.free_count += 1; }
        }
    "#;
    let analysis = analyze(src);
    let cnt = analysis.site("walk.cnt").expect("cnt");
    assert_eq!(cnt.rung, Rung::Construction, "{}", cnt.reason);
    assert_eq!(
        format!("{}", cnt.width.as_ref().unwrap()),
        "clog2(DEPTH + 1)"
    );
    let ret = analysis.site("walk -> ret").expect("ret");
    assert_eq!(ret.rung, Rung::Construction);
    // Self-referential counter with no invariant: keep wide.
    let free = analysis.site("C.free_count").expect("free_count");
    assert_eq!(free.rung, Rung::KeepWide);
    assert!(free.reason.contains("unbounded"), "{}", free.reason);
    // Signed carrier: keep wide, named.
    let signed = analysis.site("C.signed").expect("signed");
    assert_eq!(signed.rung, Rung::KeepWide);
    assert!(
        signed.reason.contains("signed-carrier"),
        "{}",
        signed.reason
    );
}

#[test]
fn analysis_nested_and_unspellable() {
    let src = r#"
        pub struct Req { idx: usize, tid: usize }
        #[cl_component]
        pub struct C<const DEPTH: usize, const NUM_THREADS: usize> {
            #[state(default = [None; NUM_THREADS])]
            head: [Option<usize>; NUM_THREADS],
            #[state(default = [0u64; DEPTH])]
            data: [u64; DEPTH],
            #[pending]
            req: PendingBatch<Req, 4>,
        }
        impl<const DEPTH: usize, const NUM_THREADS: usize> C<DEPTH, NUM_THREADS> {
            pub fn commit(&mut self) {
                for req in self.req.drain() {
                    self.data[req.idx] = req.tid as u64;
                    self.head[req.tid] = Some(req.idx);
                }
            }
        }
    "#;
    let analysis = analyze(src);
    let head = analysis.site("C.head").expect("head");
    assert_eq!(format!("{}", head.width.as_ref().unwrap()), "clog2(DEPTH)");
    assert!(!head.rewritten);
    assert!(
        head.rewrite_reason
            .as_ref()
            .unwrap()
            .contains("nested-carrier-not-rewritten"),
        "{:?}",
        head.rewrite_reason
    );
    // Request struct has no DEPTH generic: symbolic width
    // not spellable there.
    let idx = analysis.site("Req.idx").expect("Req.idx");
    assert_eq!(format!("{}", idx.width.as_ref().unwrap()), "clog2(DEPTH)");
    assert!(!idx.rewritten);
    assert!(
        idx.rewrite_reason
            .as_ref()
            .unwrap()
            .contains("symbolic-width-not-spellable"),
        "{:?}",
        idx.rewrite_reason
    );
    let tid = analysis.site("Req.tid").expect("Req.tid");
    assert_eq!(
        format!("{}", tid.width.as_ref().unwrap()),
        "clog2(NUM_THREADS)"
    );
}

// ---------- transformer ----------

#[test]
fn transform_default_disabled_unchanged() {
    let out = transform_source("test.rs", FIFO, &AutoConfig::default()).expect("transform");
    assert!(!out.source.contains("Bits"), "{}", out.source);
    assert!(out.report.narrowing.is_empty());
    assert_eq!(out.report.count_kind("narrow-site"), 0);
}

#[test]
fn transform_symbolic_width_generic_and_construct_assert() {
    let out = transform_narrow(FIFO);
    assert!(
        out.source.contains("const W_DEPTH : usize"),
        "{}",
        out.source
    );
    assert!(
        out.source.contains("head : Bits < W_DEPTH >"),
        "{}",
        out.source
    );
    assert!(
        out.source.contains("Bits :: < W_DEPTH > :: ZERO"),
        "state default respelled: {}",
        out.source
    );
    assert!(
        out.source.contains("autosynth width fault: W_DEPTH"),
        "construct capacity assert: {}",
        out.source
    );
    // Reads widen, arithmetic stays wide, no Bits arithmetic.
    assert!(out.source.contains("self.head.to_u64 ()"), "{}", out.source);
    assert!(!out
        .source
        .contains("Bits :: < W_DEPTH > :: from_u64 (__autosynth_narrow_v) +"));
    // Construction rung: no per-write bound assert.
    assert!(
        !out.source.contains("bound-exceed fault: FifoCL.head"),
        "construction rung needs no check: {}",
        out.source
    );
    // Ledger: every site + rung present.
    assert!(!out.report.narrowing.is_empty());
    assert!(out
        .report
        .narrowing
        .iter()
        .any(|s| s.name == "FifoCL.head" && s.rung == Rung::Construction && s.rewritten));
    syn::parse_file(&out.source).expect("output re-parses");
}

#[test]
fn transform_runtime_assert_on_wide_value() {
    // Head bounded only by contract: write crossing checks
    // the wide value before truncation.
    let src = r#"
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            head: usize,
        }
        impl<const DEPTH: usize> C<DEPTH> {
            pub fn construct() -> Self { Self::cl_new() }
            #[requires(v < DEPTH)]
            pub fn set(&mut self, v: usize) { self.head = v; }
            pub fn get(&self) -> usize { self.head }
        }
    "#;
    // Contract is on the param; head inherits via assignment
    // propagation only if head itself is obligated. Give
    // head an invariant so the write crossing is checked.
    let src = src.replace(
        "#[cl_component]",
        "#[invariant(head < DEPTH)]\n        #[cl_component]",
    );
    let out = transform_narrow(&src);
    let head = out
        .report
        .narrowing
        .iter()
        .find(|s| s.name == "C.head")
        .expect("head site");
    assert_eq!(head.rung, Rung::RuntimeAssert, "{}", head.reason);
    assert!(head.rewritten);
    let check_pos = out
        .source
        .find("bound-exceed fault: C.head")
        .expect("pre-narrow check present");
    let trunc_pos = out
        .source
        .find("from_u64 (__autosynth_narrow_v)")
        .expect("truncation present");
    assert!(check_pos < trunc_pos, "check before truncation");
    assert!(
        out.source.contains("let __autosynth_narrow_v = v as u64"),
        "check is on the wide value: {}",
        out.source
    );
    syn::parse_file(&out.source).expect("output re-parses");
}

#[test]
fn transform_literal_width_local_and_field() {
    let src = r#"
        #[cl_component]
        pub struct C {
            #[state(default = 0)]
            head: usize,
        }
        impl C {
            pub fn construct() -> Self { Self::cl_new() }
            pub fn set(&mut self, v: usize) {
                let masked: usize = v & 0xF;
                self.head = masked;
            }
            pub fn get(&self) -> usize { self.head }
        }
    "#;
    let out = transform_narrow(src);
    assert!(out.source.contains("head : Bits < 4 >"), "{}", out.source);
    assert!(out.source.contains("masked : Bits < 4 >"), "{}", out.source);
    assert!(out.source.contains("masked.to_u64 ()"), "{}", out.source);
    syn::parse_file(&out.source).expect("output re-parses");
}

#[test]
fn transform_param_values_literal_width() {
    let config = AutoConfig {
        narrow: NarrowConfig {
            enabled: true,
            param_values: vec![("DEPTH".into(), 64)],
            ..NarrowConfig::default()
        },
        ..AutoConfig::default()
    };
    let out = transform_source("test.rs", FIFO, &config).expect("transform");
    assert!(out.source.contains("head : Bits < 6 >"), "{}", out.source);
    assert!(!out.source.contains("W_DEPTH"), "{}", out.source);
}

#[test]
fn transform_saturate_opt_in_ledgered() {
    let src = r#"
        #[invariant(head < DEPTH)]
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            head: usize,
        }
        impl<const DEPTH: usize> C<DEPTH> {
            pub fn construct() -> Self { Self::cl_new() }
            pub fn set(&mut self, v: usize) { self.head = v; }
        }
    "#;
    let config = AutoConfig {
        narrow: NarrowConfig {
            enabled: true,
            saturate_sites: vec!["head".into()],
            ..NarrowConfig::default()
        },
        ..AutoConfig::default()
    };
    let out = transform_source("test.rs", src, &config).expect("transform");
    assert!(
        out.source.contains(".min ("),
        "saturate clamp: {}",
        out.source
    );
    assert!(
        !out.source.contains("bound-exceed fault: C.head"),
        "saturate replaces fault: {}",
        out.source
    );
    assert!(
        out.report
            .deltas
            .iter()
            .any(|d| d.contains("saturate opt-in at C.head")),
        "ledgered delta: {:?}",
        out.report.deltas
    );
    assert!(out
        .report
        .narrowing
        .iter()
        .any(|s| s.name == "C.head" && s.rung == Rung::Saturate));
}

#[test]
fn transform_formal_rung_no_runtime_assert() {
    let src = r#"
        #[invariant(head < DEPTH)]
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            head: usize,
        }
        impl<const DEPTH: usize> C<DEPTH> {
            pub fn construct() -> Self { Self::cl_new() }
            pub fn set(&mut self, v: usize) { self.head = v; }
        }
    "#;
    let config = AutoConfig {
        narrow: NarrowConfig {
            enabled: true,
            formal_sites: vec!["C.head".into()],
            ..NarrowConfig::default()
        },
        ..AutoConfig::default()
    };
    let out = transform_source("test.rs", src, &config).expect("transform");
    let head = out
        .report
        .narrowing
        .iter()
        .find(|s| s.name == "C.head")
        .expect("head");
    assert_eq!(head.rung, Rung::Formal);
    assert!(head.formal_obligation.is_some());
    assert!(
        !out.source.contains("bound-exceed fault: C.head"),
        "formal rung emits no runtime assert: {}",
        out.source
    );
    assert!(
        out.report
            .obligations
            .iter()
            .any(|o| o.detail.contains("rung formal")),
        "formal obligation ledgered"
    );
}

#[test]
fn transform_compound_assign_wide_arithmetic_checked() {
    // Wrap-vs-fault trap: head += 1 must compute wide
    // (faulting on bound exceed), never Bits<4> wrap.
    let src = r#"
        #[invariant(head < 16)]
        #[cl_component]
        pub struct C {
            #[state(default = 0)]
            head: usize,
        }
        impl C {
            pub fn construct() -> Self { Self::cl_new() }
            pub fn bump(&mut self) { self.head += 1; }
            pub fn get(&self) -> usize { self.head }
        }
    "#;
    let out = transform_narrow(src);
    assert!(out.source.contains("head : Bits < 4 >"), "{}", out.source);
    assert!(
        out.source.contains("self.head.to_u64 () + 1"),
        "wide arithmetic: {}",
        out.source
    );
    assert!(
        out.source.contains("bound-exceed fault: C.head"),
        "checked write: {}",
        out.source
    );
    syn::parse_file(&out.source).expect("output re-parses");
}

// ---------- equivalence: wide vs narrow ----------

/// Wide original with the contract bound as an assert
/// (fault class the narrowed form must match).
fn wide_counter(v: u64) -> u64 {
    assert!(
        v <= 15,
        "autosynth bound-exceed fault: head exceeds its bound 15"
    );
    v
}

/// Narrowed form as emitted: check wide, then truncate.
fn narrow_counter(v: u64) -> u64 {
    let __autosynth_narrow_v = v;
    assert!(
        __autosynth_narrow_v <= 15,
        "autosynth bound-exceed fault: head exceeds its bound 15"
    );
    Bits::<4>::from_u64(__autosynth_narrow_v).to_u64()
}

/// Mutation: dropped check, Bits<4> wraps 16 -> 0.
fn narrow_counter_mutation(v: u64) -> u64 {
    Bits::<4>::from_u64(v).to_u64()
}

#[test]
fn equivalence_bound_boundary_and_random() {
    // bound - 1 / bound / bound + 1 directed.
    let mut inputs: Vec<u64> = vec![0, 1, 14, 15, 16, 17, 255, u64::MAX];
    let mut rng = StimulusRng::new(0xC0FFEE);
    inputs.extend(rng.vec_range(10_000, 0, 64));
    let report = run_differential(
        "wide-vs-narrow counter",
        &inputs,
        |v| wide_counter(*v),
        |v| narrow_counter(*v),
    );
    report.assert_equivalent();
    assert!(report.faults > 0, "bound-exceed faults exercised");
    println!("{}", report.summary());
}

#[test]
fn equivalence_wrap_vs_fault_mutation_caught() {
    // The mutation wraps where the original faults; the
    // harness must catch it (fault vs value mismatch).
    let inputs: Vec<u64> = vec![14, 15, 16, 17, 31, 32];
    let report = run_differential(
        "wrap-vs-fault mutation",
        &inputs,
        |v| wide_counter(*v),
        |v| narrow_counter_mutation(*v),
    );
    assert!(
        !report.is_equivalent(),
        "wrap mutation must be caught: {}",
        report.summary()
    );
    // And the checked form faults, never wraps, at bound+1.
    let result = std::panic::catch_unwind(|| narrow_counter(16));
    assert!(result.is_err(), "bound+1 faults, does not wrap to 0");
}

#[test]
fn equivalence_arithmetic_datapath() {
    // x < 16, result x + 1 stored back under the same
    // bound: wide arithmetic faults at the bound, narrow
    // checked write faults identically.
    fn wide(x: u64) -> u64 {
        assert!(
            x <= 15,
            "autosynth bound-exceed fault: head exceeds its bound 15"
        );
        let r = x.checked_add(1).expect("overflow pin");
        assert!(
            r <= 15,
            "autosynth bound-exceed fault: head exceeds its bound 15"
        );
        r
    }
    fn narrow(x: u64) -> u64 {
        let head = Bits::<4>::from_u64({
            assert!(
                x <= 15,
                "autosynth bound-exceed fault: head exceeds its bound 15"
            );
            x
        });
        let __autosynth_narrow_v = head.to_u64().checked_add(1).expect("overflow pin");
        assert!(
            __autosynth_narrow_v <= 15,
            "autosynth bound-exceed fault: head exceeds its bound 15"
        );
        Bits::<4>::from_u64(__autosynth_narrow_v).to_u64()
    }
    let mut inputs: Vec<u64> = (0..=20).collect();
    let mut rng = StimulusRng::new(42);
    inputs.extend(rng.vec_range(5_000, 0, 32));
    run_differential("datapath x+1", &inputs, |x| wide(*x), |x| narrow(*x)).assert_equivalent();
}

#[test]
fn equivalence_stateful_counter_cycles() {
    // Cycle-exact: modulo counter, wide vs Bits<4> storage
    // with wide arithmetic + checked write (construction
    // rung shape from the FIFO transform).
    struct Wide {
        head: usize,
    }
    struct Narrow {
        head: Bits<4>,
    }
    let mut rng = StimulusRng::new(7);
    let inputs: Vec<u64> = (0..2_000).map(|_| rng.range(0, 3)).collect();
    let report = run_stateful_differential(
        "modulo counter cycles",
        &inputs,
        || Wide { head: 0 },
        |s: &mut Wide, op: &u64| {
            if *op != 0 {
                s.head = (s.head + 1) % 16;
            }
            s.head as u64
        },
        || Narrow {
            head: Bits::<4>::ZERO,
        },
        |s: &mut Narrow, op: &u64| {
            if *op != 0 {
                let v = (s.head.to_u64() + 1) % 16;
                assert!(v <= 15, "autosynth bound-exceed fault");
                s.head = Bits::<4>::from_u64(v);
            }
            s.head.to_u64()
        },
    );
    report.assert_equivalent();
    println!("{}", report.summary());
}

#[test]
fn equivalence_saturate_delta() {
    // Saturate opt-in: clamps where fault default faults;
    // equivalence holds on the fault-free subdomain and
    // the delta is explicit above it.
    fn saturate(v: u64) -> u64 {
        Bits::<4>::from_u64(v.min(15)).to_u64()
    }
    let inputs: Vec<u64> = (0..=15).collect();
    run_differential(
        "saturate subdomain",
        &inputs,
        |v| wide_counter(*v),
        |v| saturate(*v),
    )
    .assert_equivalent();
    assert_eq!(saturate(16), 15);
    assert_eq!(saturate(1_000), 15);
}

// ---------- StorageManager measurement ----------

#[test]
fn storage_manager_measurement() {
    let path = PathBuf::from("/Local/chenpeng/nova/src/cl/storage_manager.rs");
    if !path.exists() {
        println!("storage_manager.rs not present; measurement skipped");
        return;
    }
    let source = std::fs::read_to_string(&path).expect("read storage_manager");
    let analysis =
        analyze_source("storage_manager.rs", &source, &narrow_config()).expect("analysis");
    println!("{}", analysis.render_markdown());
    // Symbolic widths in DEPTH / NUM_THREADS dominate.
    let depth_widths = analysis
        .sites
        .iter()
        .filter(|s| {
            s.width
                .as_ref()
                .is_some_and(|w| format!("{w}").contains("DEPTH"))
        })
        .count();
    let tid_widths = analysis
        .sites
        .iter()
        .filter(|s| {
            s.width
                .as_ref()
                .is_some_and(|w| format!("{w}").contains("NUM_THREADS"))
        })
        .count();
    assert!(depth_widths >= 20, "DEPTH widths: {depth_widths}");
    assert!(tid_widths >= 10, "NUM_THREADS widths: {tid_widths}");
    // The two counters with no invariant keep wide, named.
    for name in ["StorageManager.free_count", "StorageManager.count"] {
        let site = analysis.site(name).expect(name);
        assert_eq!(site.rung, Rung::KeepWide, "{name}");
        assert!(site.reason.contains("unbounded"), "{name}: {}", site.reason);
    }
    // Most sites narrowable; none rewritten (nested /
    // unspellable / port / unannotated reasons ledgered).
    assert!(
        analysis.narrowable() * 2 > analysis.sites.len(),
        "majority narrowable: {} / {}",
        analysis.narrowable(),
        analysis.sites.len()
    );
    for site in analysis.sites.iter().filter(|s| !s.rewritten) {
        if site.rung != Rung::KeepWide {
            assert!(
                site.rewrite_reason.is_some(),
                "{} narrowable but no rewrite reason",
                site.name
            );
        }
    }
    // Summary facts: alloc return + tid preconditions.
    assert!(analysis
        .summaries
        .iter()
        .any(|s| s.name == "alloc" && s.return_bound.is_some()));
    assert!(analysis
        .summaries
        .iter()
        .any(|s| s.name == "alloc" && !s.param_preconditions.is_empty()));
}
