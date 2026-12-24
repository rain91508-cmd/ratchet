//! Bounded-unroll tests (SPEC §13 v0.27): clone-chain
//! recursion (direct + mutual), data-dependent loops to
//! bounded `for`, bound-source priority and contract
//! carry-over, obligation rungs, named errors, original-
//! vs-transformed equivalence incl. fault matching at
//! bound-1/bound/bound+1, and SV emission of a transformed
//! component.
//!
//! Equivalence mirrors the emitted forms (asserted present
//! in transformer output) against the original carrying
//! its contract bound as an assert with the same fault
//! message — the narrow-phase pattern. Within the bound
//! the transform is exact; past it both fault by name.

use ratchet_autosynth::narrow::Rung;
use ratchet_autosynth::{
    run_differential, run_stateful_differential, transform_source, AutoConfig, BoundFact,
    BoundSource, StimulusRng, UnrollBound, UnrollConfig, UnrollKind,
};

fn unroll_config() -> UnrollConfig {
    UnrollConfig {
        enabled: true,
        ..UnrollConfig::default()
    }
}

fn transform(src: &str, unroll: UnrollConfig) -> ratchet_autosynth::transform::TransformOutput {
    let config = AutoConfig {
        unroll,
        ..AutoConfig::default()
    };
    transform_source("test.rs", src, &config)
        .unwrap_or_else(|e| panic!("transform failed: {e}\nsource:\n{src}"))
}

fn transform_err(src: &str, unroll: UnrollConfig) -> String {
    let config = AutoConfig {
        unroll,
        ..AutoConfig::default()
    };
    match transform_source("test.rs", src, &config) {
        Ok(out) => panic!("expected named error, got:\n{}", out.source),
        Err(e) => e.to_string(),
    }
}

const SUM_TO: &str = r#"
use ratchet::{cl_component, cl_impl};
#[cl_component]
pub struct UnrollCL {
    #[state(default = 0)]
    pub acc: u64,
}
#[cl_impl]
impl UnrollCL {
    #[autosynth_unroll(bound = 8)]
    pub fn sum_to(&self, n: u64) -> u64 {
        if n == 0 { 0 } else { n + self.sum_to(n - 1) }
    }
    #[requires(n <= 8)]
    #[callee]
    pub fn run(&self, n: u64) -> u64 {
        let mut i = 0u64;
        let mut s = 0u64;
        while i < n {
            s += i;
            i += 1;
        }
        s + self.sum_to(n)
    }
}
"#;

// ---------- recursion ----------

#[test]
fn direct_recursion_clone_chain_from_requires() {
    let out = transform(SUM_TO, unroll_config());
    syn::parse_file(&out.source).expect("transformed output re-parses");
    assert!(
        out.source.contains("cl_component (synth)"),
        "{}",
        out.source
    );
    // Entry keeps name; clones are private
    // helpers; fault stub at bound+1.
    assert!(out.source.contains("pub fn sum_to ("), "{}", out.source);
    assert!(
        out.source.contains("fn sum_to__autosynth_unroll1 ("),
        "{}",
        out.source
    );
    assert!(
        !out.source.contains("pub fn sum_to__autosynth_unroll1"),
        "clones are private: {}",
        out.source
    );
    assert!(
        out.source.contains("fn sum_to__autosynth_unroll9 ("),
        "{}",
        out.source
    );
    assert!(
        out.source.contains(
            "autosynth unroll bound-exceed fault: UnrollCL::sum_to recursion \
             depth exceeds bound 8"
        ),
        "{}",
        out.source
    );
    // No self-call remains (acyclic clone chain).
    assert!(
        !out.source.contains("self.sum_to (n - 1)"),
        "{}",
        out.source
    );
    let site = out
        .report
        .unrolling
        .iter()
        .find(|s| s.kind == UnrollKind::Recursion)
        .expect("recursion site");
    assert_eq!(site.name, "UnrollCL::sum_to");
    assert_eq!(site.bound_value, Some(8));
    assert_eq!(site.bound_source, BoundSource::Annotation);
    assert_eq!(site.rung, Rung::RuntimeAssert);
    assert!(site.blowup.contains("x10 fns"), "{}", site.blowup);
    assert!(out
        .report
        .obligations
        .iter()
        .any(|o| o.kind == "unroll-bound" && o.source == Some(BoundSource::Annotation)));
    assert!(out
        .report
        .render_markdown()
        .contains("Bounded-unroll sites"));
}

#[test]
fn mutual_recursion_combined_bound() {
    let src = r#"
        #[requires(n <= 16)]
        pub fn is_even(n: u64) -> bool {
            if n == 0 { true } else { is_odd(n - 1) }
        }
        pub fn is_odd(n: u64) -> bool {
            if n == 0 { false } else { is_even(n - 1) }
        }
    "#;
    let out = transform(src, unroll_config());
    syn::parse_file(&out.source).expect("re-parses");
    let site = out
        .report
        .unrolling
        .iter()
        .find(|s| s.kind == UnrollKind::MutualRecursion)
        .expect("mutual site");
    assert_eq!(site.bound_value, Some(16));
    assert!(site.name.contains("is_even") && site.name.contains("is_odd"));
    // Both members cloned; cross-calls retarget levels.
    assert!(
        out.source.contains("fn is_even__autosynth_unroll1"),
        "{}",
        out.source
    );
    assert!(
        out.source.contains("fn is_odd__autosynth_unroll1"),
        "{}",
        out.source
    );
    assert!(
        out.source.contains("is_odd__autosynth_unroll17"),
        "{}",
        out.source
    );
    assert!(
        out.source.contains("is_even__autosynth_unroll17"),
        "{}",
        out.source
    );
}

#[test]
fn bound_source_priority_config_over_annotation_over_contract() {
    let src = r#"
        #[autosynth_unroll(bound = 4)]
        #[requires(n <= 8)]
        pub fn f(n: u64) -> u64 {
            if n == 0 { 0 } else { f(n - 1) }
        }
    "#;
    // Annotation (4) beats requires (8).
    let out = transform(src, unroll_config());
    assert_eq!(out.report.unrolling[0].bound_value, Some(4));
    assert_eq!(
        out.report.unrolling[0].bound_source,
        BoundSource::Annotation
    );
    // Annotation is stripped from the output.
    assert!(
        !out.source.contains("autosynth_unroll (bound"),
        "{}",
        out.source
    );
    // Config (2) beats annotation.
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "2"));
    let out = transform(src, cfg);
    assert_eq!(out.report.unrolling[0].bound_value, Some(2));
    assert_eq!(out.report.unrolling[0].bound_source, BoundSource::Config);
}

#[test]
fn symbolic_recursion_bound_needs_param_value() {
    let src = r#"
        pub struct C<const DEPTH: usize> { pub dummy: u64 }
        impl<const DEPTH: usize> C<DEPTH> {
            #[requires(n <= DEPTH)]
            pub fn f(&self, n: u64) -> u64 {
                if n == 0 { 0 } else { self.f(n - 1) }
            }
        }
    "#;
    let err = transform_err(src, unroll_config());
    assert!(err.contains("UnrollSymbolicRecursionBound"), "{err}");
    let mut cfg = unroll_config();
    cfg.param_values.push(("DEPTH".to_string(), 5));
    let out = transform(src, cfg);
    assert_eq!(out.report.unrolling[0].bound_value, Some(5));
    assert!(
        out.source.contains("fn f__autosynth_unroll6"),
        "{}",
        out.source
    );
}

#[test]
fn assert_and_bound_fact_and_invariant_sources() {
    // In-body assert.
    let src = r#"
        pub fn f(n: u64) -> u64 {
            assert!(n <= 6, "depth");
            if n == 0 { 0 } else { f(n - 1) }
        }
    "#;
    let out = transform(src, unroll_config());
    assert_eq!(out.report.unrolling[0].bound_source, BoundSource::Assert);
    assert_eq!(out.report.unrolling[0].bound_value, Some(6));

    // Bound fact supplied by the caller (contract
    // carry-over / plain-config relation).
    let src = "pub fn g(n: u64) -> u64 { if n == 0 { 0 } else { g(n - 1) } }";
    let config = AutoConfig {
        unroll: unroll_config(),
        bound_facts: vec![BoundFact {
            target: "n".to_string(),
            predicate: "n <= 3".to_string(),
            source: BoundSource::Config,
            width: None,
        }],
        ..AutoConfig::default()
    };
    let out = transform_source("test.rs", src, &config).expect("transform");
    assert_eq!(out.report.unrolling[0].bound_value, Some(3));

    // Owner invariant bounds a loop over the field.
    let src = r#"
        #[invariant(count <= 12)]
        pub struct C { pub count: u64, pub flag: bool }
        impl C {
            pub fn run(&mut self) -> u64 {
                let mut s = 0u64;
                while self.flag {
                    s += 1;
                    if s >= self.count { self.flag = false; }
                }
                s
            }
        }
    "#;
    let out = transform(src, unroll_config());
    let site = &out.report.unrolling[0];
    assert_eq!(site.kind, UnrollKind::WhileLoop);
    assert_eq!(site.bound_source, BoundSource::Invariant);
    assert_eq!(site.bound_value, Some(12));
}

// ---------- loops ----------

#[test]
fn while_flag_and_runtime_for_and_bare_loop() {
    // while flag, config bound.
    let src = r#"
        pub fn f(mut n: u64) -> u64 {
            let mut s = 0u64;
            while n > 0 && s < 1000 {
                s += n;
                n -= 1;
            }
            s
        }
    "#;
    // Comparison against runtime n / const: `s < 1000` is a
    // const comparison conjunct, so this while is already
    // synth-shaped and left alone.
    let out = transform(src, unroll_config());
    assert!(
        out.report.unrolling.is_empty(),
        "{:?}",
        out.report.unrolling
    );

    let src = r#"
        pub fn f(mut flag: bool, n: u64) -> u64 {
            let mut s = 0u64;
            let mut i = 0u64;
            while flag {
                s += i;
                i += 1;
                if i >= n { flag = false; }
            }
            s
        }
    "#;
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f#loop0", "10"));
    let out = transform(src, cfg);
    syn::parse_file(&out.source).expect("re-parses");
    assert!(
        out.source.contains("for __autosynth_unroll_i"),
        "{}",
        out.source
    );
    assert!(out.source.contains("0..(10)"), "{}", out.source);
    assert!(
        out.source.contains("iteration count exceeds bound 10"),
        "{}",
        out.source
    );
    assert!(!out.source.contains("while flag"), "{}", out.source);

    // Runtime-range for with symbolic bound: bounded for
    // over DEPTH, count pre-check, code-size cap assert.
    let src = r#"
        pub struct C<const DEPTH: usize> { pub dummy: u64 }
        impl<const DEPTH: usize> C<DEPTH> {
            #[requires(n <= DEPTH)]
            pub fn sum(&self, n: u64) -> u64 {
                let mut s = 0u64;
                for i in 0..n {
                    s += i;
                }
                s
            }
        }
    "#;
    let out = transform(src, unroll_config());
    syn::parse_file(&out.source).expect("re-parses");
    let site = &out.report.unrolling[0];
    assert_eq!(site.kind, UnrollKind::ForLoop);
    assert_eq!(site.bound_value, None);
    assert_eq!(site.bound_expr, "DEPTH");
    assert!(out.source.contains("max_unroll = 256"), "{}", out.source);
    assert!(
        out.source.contains("iteration count exceeds bound DEPTH"),
        "{}",
        out.source
    );

    // Bare loop with break value.
    let src = r#"
        #[autosynth_unroll(bound = 20)]
        pub fn find(n: u64) -> u64 {
            let mut i = 0u64;
            loop {
                if i >= n { break i; }
                i += 1;
            }
        }
    "#;
    let out = transform(src, unroll_config());
    syn::parse_file(&out.source).expect("re-parses");
    assert!(
        out.source.contains("__autosynth_unroll_result"),
        "{}",
        out.source
    );
    assert!(
        out.source.contains("Some (__autosynth_unroll_v)"),
        "{}",
        out.source
    );
    assert_eq!(out.report.unrolling[0].kind, UnrollKind::BareLoop);
}

#[test]
fn array_len_construction_rung_no_assert() {
    let src = r#"
        pub struct C<const DEPTH: usize> { pub data: [u64; DEPTH] }
        impl<const DEPTH: usize> C<DEPTH> {
            pub fn sum(&self) -> u64 {
                let mut s = 0u64;
                for i in 0..self.data.len() {
                    s += self.data[i];
                }
                s
            }
        }
    "#;
    let out = transform(src, unroll_config());
    let site = &out.report.unrolling[0];
    assert_eq!(site.rung, Rung::Construction);
    assert_eq!(site.bound_source, BoundSource::Construction);
    assert!(site.fault.is_empty());
    assert!(
        !out.source.contains("iteration count exceeds"),
        "construction rung emits no bound-exceed assert: {}",
        out.source
    );
    // Symbolic bound still carries the code-size cap assert.
    assert!(out.source.contains("code-size cap fault"), "{}", out.source);
}

#[test]
fn formal_and_saturate_rungs() {
    let src = r#"
        pub fn f(n: u64) -> u64 {
            let mut s = 0u64;
            let mut i = 0u64;
            while i < n {
                s += i;
                i += 1;
            }
            s
        }
    "#;
    // Formal: bound from config, assert omitted, property
    // ledgered.
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "8"));
    cfg.formal_sites.push("f".to_string());
    let out = transform(src, cfg);
    assert_eq!(out.report.unrolling[0].rung, Rung::Formal);
    assert!(!out.source.contains("bound-exceed fault"), "{}", out.source);
    assert!(out
        .report
        .obligations
        .iter()
        .any(|o| o.detail.contains("formal obligation")));

    // Saturate: truncates, delta ledgered.
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "8"));
    cfg.saturate_sites.push("f#loop0".to_string());
    let out = transform(src, cfg);
    assert_eq!(out.report.unrolling[0].rung, Rung::Saturate);
    assert!(!out.source.contains("bound-exceed fault"), "{}", out.source);
    assert!(out
        .report
        .deltas
        .iter()
        .any(|d| d.contains("saturate opt-in")));

    // Saturate unit recursion drops deeper levels; value
    // recursion is a named error.
    let src_unit = r#"
        pub fn tick(n: u64, acc: &mut u64) {
            if n > 0 {
                *acc += 1;
                tick(n - 1, acc);
            }
        }
    "#;
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("tick", "4"));
    cfg.saturate_sites.push("tick".to_string());
    let out = transform(src_unit, cfg);
    assert_eq!(out.report.unrolling[0].rung, Rung::Saturate);
    assert!(!out.source.contains("panic!"), "{}", out.source);

    let src_val = "pub fn g(n: u64) -> u64 { if n == 0 { 0 } else { g(n - 1) } }";
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("g", "4"));
    cfg.saturate_sites.push("g".to_string());
    let err = transform_err(src_val, cfg);
    assert!(err.contains("UnrollSaturateRecursionValue"), "{err}");
}

// ---------- named errors / default off ----------

#[test]
fn named_errors() {
    // No bound source.
    let err = transform_err(
        "pub fn f(n: u64) -> u64 { if n == 0 { 0 } else { f(n - 1) } }",
        unroll_config(),
    );
    assert!(err.contains("UnrollNoBound"), "{err}");
    let err = transform_err(
        "pub fn f(mut flag: bool) { while flag { flag = false; } }",
        unroll_config(),
    );
    assert!(err.contains("UnrollNoBound"), "{err}");

    // Bound over code-size cap.
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "1000"));
    let err = transform_err(
        "pub fn f(n: u64) -> u64 { if n == 0 { 0 } else { f(n - 1) } }",
        cfg,
    );
    assert!(err.contains("UnrollBoundTooLarge"), "{err}");

    // Non-const bound (plain-config field without value).
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "capacity"));
    let err = transform_err(
        "pub fn f(n: u64) -> u64 { if n == 0 { 0 } else { f(n - 1) } }",
        cfg.clone(),
    );
    assert!(err.contains("UnrollBoundNotConst"), "{err}");
    // ... resolved through param_values.
    cfg.param_values.push(("capacity".to_string(), 7));
    let out = transform(
        "pub fn f(n: u64) -> u64 { if n == 0 { 0 } else { f(n - 1) } }",
        cfg,
    );
    assert_eq!(out.report.unrolling[0].bound_value, Some(7));

    // Recursion through latency.
    let src = r#"
        pub struct C { pub dummy: u64 }
        impl C {
            #[latency(4, multicycle)]
            #[requires(n <= 4)]
            pub fn f(&self, n: u64) -> u64 {
                if n == 0 { 0 } else { self.f(n - 1) }
            }
        }
    "#;
    let err = transform_err(src, unroll_config());
    assert!(err.contains("UnrollLatencyRecursion"), "{err}");

    // Recursion through dyn: pre-scan named rejection.
    let src = r#"
        pub trait T { fn go(&self, n: u64) -> u64; }
        pub fn f(t: &dyn T, n: u64) -> u64 {
            if n == 0 { 0 } else { f(t, n - 1) }
        }
    "#;
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "4"));
    let err = transform_err(src, cfg);
    assert!(err.contains("DynNotTier3"), "{err}");

    // Stateful recursion.
    let src = r#"
        pub struct C { pub acc: u64 }
        impl C {
            #[requires(n <= 4)]
            pub fn f(&mut self, n: u64) {
                if n > 0 {
                    self.acc += 1;
                    self.f(n - 1);
                }
            }
        }
    "#;
    let err = transform_err(src, unroll_config());
    assert!(err.contains("UnrollStatefulRecursion"), "{err}");

    // Formal + saturate conflict.
    let mut cfg = unroll_config();
    cfg.bounds.push(UnrollBound::new("f", "4"));
    cfg.formal_sites.push("f".to_string());
    cfg.saturate_sites.push("f".to_string());
    let err = transform_err(
        "pub fn f(n: u64) -> u64 { if n == 0 { 0 } else { f(n - 1) } }",
        cfg,
    );
    assert!(err.contains("UnrollConfigConflict"), "{err}");
}

#[test]
fn default_off_behavior_unchanged() {
    let err = match transform_source(
        "test.rs",
        "pub fn f(n: u64) -> u64 { f(n) }",
        &AutoConfig::default(),
    ) {
        Ok(out) => panic!("expected error, got {}", out.source),
        Err(e) => e.to_string(),
    };
    assert!(err.contains("RecursionLaterPhase"), "{err}");
    let err = match transform_source(
        "test.rs",
        "pub fn f(mut flag: bool) { while flag { flag = false; } }",
        &AutoConfig::default(),
    ) {
        Ok(out) => panic!("expected error, got {}", out.source),
        Err(e) => e.to_string(),
    };
    assert!(err.contains("DataDependentLoopLaterPhase"), "{err}");
    // Already-synth loops pass with unroll enabled and no
    // bound source.
    let out = transform(
        "pub fn f() -> u64 { let mut s = 0u64; for i in 0..16 { s += i; } s }",
        unroll_config(),
    );
    assert!(out.report.unrolling.is_empty());
}

// ---------- equivalence ----------

const SUM_FAULT: &str = "autosynth unroll bound-exceed fault: UnrollCL::sum_to \
    recursion depth exceeds bound 8 (annotation bound; #[autosynth_unroll] on \
    `UnrollCL::sum_to`)";

/// Original with its contract bound as an assert (the
/// fault class the clone chain must match).
fn sum_original(n: u64) -> u64 {
    assert!(n <= 8, "{SUM_FAULT}");
    if n == 0 {
        0
    } else {
        n + sum_original_inner(n - 1)
    }
}
fn sum_original_inner(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        n + sum_original_inner(n - 1)
    }
}

/// Clone-chain form as emitted (levels 0..=8 + fault stub
/// at 9).
macro_rules! sum_clone {
    ($name:ident, $next:ident) => {
        fn $name(n: u64) -> u64 {
            if n == 0 {
                0
            } else {
                n + $next(n - 1)
            }
        }
    };
}
sum_clone!(sum_u0, sum_u1);
sum_clone!(sum_u1, sum_u2);
sum_clone!(sum_u2, sum_u3);
sum_clone!(sum_u3, sum_u4);
sum_clone!(sum_u4, sum_u5);
sum_clone!(sum_u5, sum_u6);
sum_clone!(sum_u6, sum_u7);
sum_clone!(sum_u7, sum_u8);
sum_clone!(sum_u8, sum_u9);
fn sum_u9(_n: u64) -> u64 {
    panic!("{SUM_FAULT}")
}

#[test]
fn equivalence_recursion_bound_boundary_and_random() {
    // The mirror is the emitted form: fault text present.
    let out = transform(SUM_TO, unroll_config());
    assert!(out.source.contains(SUM_FAULT), "{}", out.source);
    // bound-1 / bound / bound+1 directed + random.
    let mut inputs: Vec<u64> = vec![0, 1, 7, 8, 9, 10, 100];
    let mut rng = StimulusRng::new(0xB0BA);
    inputs.extend(rng.vec_range(5_000, 0, 20));
    let report = run_differential(
        "recursion sum_to bound 8",
        &inputs,
        |n| sum_original(*n),
        |n| sum_u0(*n),
    );
    report.assert_equivalent();
    assert!(report.faults > 0, "bound-exceed faults exercised");
    println!("{}", report.summary());
}

#[test]
fn equivalence_mutual_recursion() {
    const FAULT: &str = "autosynth unroll bound-exceed fault: is_even + is_odd \
        recursion depth exceeds bound 16 (requires bound; #[requires] on \
        `is_even` `n <= 16`)";
    fn even_orig(n: u64) -> bool {
        assert!(n <= 16, "{FAULT}");
        if n == 0 {
            true
        } else {
            odd_inner(n - 1)
        }
    }
    fn odd_inner(n: u64) -> bool {
        if n == 0 {
            false
        } else {
            even_inner(n - 1)
        }
    }
    fn even_inner(n: u64) -> bool {
        if n == 0 {
            true
        } else {
            odd_inner(n - 1)
        }
    }
    // Clone chain with a depth counter standing in for the
    // level clones (same fault point: re-entry 17).
    fn even_clone(n: u64, depth: u64) -> bool {
        if n == 0 {
            true
        } else if depth >= 16 {
            panic!("{FAULT}")
        } else {
            odd_clone(n - 1, depth + 1)
        }
    }
    fn odd_clone(n: u64, depth: u64) -> bool {
        if n == 0 {
            false
        } else if depth >= 16 {
            panic!("{FAULT}")
        } else {
            even_clone(n - 1, depth + 1)
        }
    }
    let mut inputs: Vec<u64> = vec![0, 1, 15, 16, 17, 18, 64];
    let mut rng = StimulusRng::new(7);
    inputs.extend(rng.vec_range(2_000, 0, 40));
    let report = run_differential(
        "mutual even/odd bound 16",
        &inputs,
        |n| even_orig(*n),
        |n| even_clone(*n, 0),
    );
    report.assert_equivalent();
    assert!(report.faults > 0);
    println!("{}", report.summary());
}

#[test]
fn equivalence_while_and_for_loops() {
    const WHILE_FAULT: &str = "autosynth unroll bound-exceed fault: \
        UnrollCL::run#loop0 iteration count exceeds bound 8 (requires bound; \
        #[requires] on `UnrollCL::run` `n <= 8`)";
    fn while_orig(n: u64) -> u64 {
        assert!(n <= 8, "{WHILE_FAULT}");
        let mut i = 0u64;
        let mut s = 0u64;
        while i < n {
            s += i;
            i += 1;
        }
        s
    }
    /// Bounded-for form as emitted.
    fn while_unrolled(n: u64) -> u64 {
        let mut i = 0u64;
        let mut s = 0u64;
        let mut done = false;
        for _ in 0..8u64 {
            if !done {
                if i < n {
                    s += i;
                    i += 1;
                } else {
                    done = true;
                }
            }
        }
        assert!(done || !(i < n), "{WHILE_FAULT}");
        s
    }
    /// Mutation: silent truncation (saturate without the
    /// opt-in) must be caught at bound+1.
    fn while_truncated(n: u64) -> u64 {
        let mut i = 0u64;
        let mut s = 0u64;
        let mut done = false;
        for _ in 0..8u64 {
            if !done {
                if i < n {
                    s += i;
                    i += 1;
                } else {
                    done = true;
                }
            }
        }
        s
    }
    let mut inputs: Vec<u64> = vec![0, 1, 7, 8, 9, 10, 255];
    let mut rng = StimulusRng::new(42);
    inputs.extend(rng.vec_range(5_000, 0, 24));
    let report = run_differential(
        "while i<n bound 8",
        &inputs,
        |n| while_orig(*n),
        |n| while_unrolled(*n),
    );
    report.assert_equivalent();
    assert!(report.faults > 0);
    println!("{}", report.summary());
    let mutation = run_differential(
        "while truncation mutation",
        &inputs,
        |n| while_orig(*n),
        |n| while_truncated(*n),
    );
    assert!(
        !mutation.is_equivalent(),
        "silent truncation must be caught: {}",
        mutation.summary()
    );

    // Runtime-range for: pre-check faults before the body.
    const FOR_FAULT: &str = "autosynth unroll bound-exceed fault: sum#loop0 \
        iteration count exceeds bound 8 (config bound; config bound for `sum`)";
    fn for_orig(start: u64, end: u64) -> u64 {
        assert!(end <= start || end - start <= 8, "{FOR_FAULT}");
        let mut s = 0u64;
        for i in start..end {
            s += i;
        }
        s
    }
    fn for_unrolled(start: u64, end: u64) -> u64 {
        let mut s = 0u64;
        assert!(end <= start || end - start <= 8, "{FOR_FAULT}");
        let mut done = false;
        for iter in 0..8u64 {
            if !done {
                let cur = start + iter;
                if cur < end {
                    s += cur;
                } else {
                    done = true;
                }
            }
        }
        s
    }
    let mut inputs: Vec<(u64, u64)> = vec![
        (0, 0),
        (0, 7),
        (0, 8),
        (0, 9),
        (5, 5),
        (5, 3),
        (3, 11),
        (3, 12),
    ];
    let mut rng = StimulusRng::new(99);
    for _ in 0..5_000 {
        inputs.push((rng.range(0, 16), rng.range(0, 24)));
    }
    let report = run_differential(
        "for start..end bound 8",
        &inputs,
        |(a, b)| for_orig(*a, *b),
        |(a, b)| for_unrolled(*a, *b),
    );
    report.assert_equivalent();
    assert!(report.faults > 0);
    println!("{}", report.summary());
}

#[test]
fn equivalence_stateful_cycles() {
    // Cycle-exact: accumulator ticked with a data-dependent
    // while vs its bounded-for form; fault cycles rebuild.
    const FAULT: &str = "autosynth unroll bound-exceed fault: tick#loop0 \
        iteration count exceeds bound 4 (config bound; config bound for `tick`)";
    struct Orig {
        acc: u64,
    }
    struct Unrolled {
        acc: u64,
    }
    let mut rng = StimulusRng::new(1234);
    let inputs: Vec<u64> = (0..2_000).map(|_| rng.range(0, 8)).collect();
    let report = run_stateful_differential(
        "stateful tick cycles",
        &inputs,
        || Orig { acc: 0 },
        |s: &mut Orig, n: &u64| {
            assert!(*n <= 4, "{FAULT}");
            let mut i = 0u64;
            while i < *n {
                s.acc += i + 1;
                i += 1;
            }
            s.acc
        },
        || Unrolled { acc: 0 },
        |s: &mut Unrolled, n: &u64| {
            let mut i = 0u64;
            let mut done = false;
            for _ in 0..4u64 {
                if !done {
                    if i < *n {
                        s.acc += i + 1;
                        i += 1;
                    } else {
                        done = true;
                    }
                }
            }
            assert!(done || !(i < *n), "{FAULT}");
            s.acc
        },
    );
    report.assert_equivalent();
    assert!(report.faults > 0, "fault cycles exercised");
    println!("{}", report.summary());
}

// ---------- SV emission ----------

#[test]
fn transformed_component_emits_sv() {
    let out = transform(SUM_TO, unroll_config());
    assert!(
        out.source.contains("cl_component (synth)"),
        "{}",
        out.source
    );
    let sources = vec![ratchet_sv::SourceFile::new("unroll_cl.rs", &out.source)];
    let emitted = ratchet_sv::emit(&sources, &ratchet_sv::EmitConfig::new("UnrollCL"))
        .expect("SV emission of transformed UnrollCL");
    assert!(emitted.sv.contains("module UnrollCL"), "{}", emitted.sv);
    println!(
        "UnrollCL SV: {} bytes, shapes {:?}",
        emitted.sv.len(),
        emitted.shapes
    );
}

#[test]
fn nested_loops_fib_while_let_labeled_inclusive() {
    let src = r#"
        pub fn fib(n: u64) -> u64 {
            if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
        }
        pub fn nested(n: u64) -> u64 {
            let mut s = 0u64;
            let mut i = 0u64;
            while i < n {
                let mut j = 0u64;
                while j < n {
                    s += 1;
                    j += 1;
                }
                i += 1;
            }
            s
        }
        pub fn wl(mut opt: Option<u64>) -> u64 {
            let mut s = 0u64;
            while let Some(v) = opt {
                s += v;
                opt = if v > 0 { Some(v - 1) } else { None };
            }
            s
        }
        pub fn lab(n: u64) -> u64 {
            let mut s = 0u64;
            'outer: loop {
                s += 1;
                if s >= n { break 'outer; }
            }
            s
        }
        pub fn incl(n: u64) -> u64 {
            let mut s = 0u64;
            for i in 0..=n {
                s += i;
            }
            s
        }
    "#;
    let mut cfg = unroll_config();
    for target in ["fib", "nested", "wl", "lab", "incl"] {
        cfg.bounds.push(UnrollBound::new(target, "8"));
    }
    let out = transform(src, cfg);
    syn::parse_file(&out.source).expect("re-parses");
    // fib: two recursive calls per clone retarget.
    assert_eq!(out.source.matches("fib__autosynth_unroll1").count(), 3);
    // Nested loops are separate sites.
    assert!(out
        .report
        .unrolling
        .iter()
        .any(|s| s.name == "nested#loop0"));
    assert!(out
        .report
        .unrolling
        .iter()
        .any(|s| s.name == "nested#loop1"));
    assert_eq!(out.report.unrolling.len(), 6);
}

#[test]
fn unroll_and_narrow_combine() {
    // Unroll runs first; narrow then analyzes the bounded
    // form. Both ledgers populate.
    let src = r#"
        use ratchet::{cl_component, cl_impl};
        #[cl_component]
        pub struct C<const DEPTH: usize> {
            #[state(default = 0)]
            head: usize,
            #[state(default = [0u64; DEPTH])]
            data: [u64; DEPTH],
        }
        #[cl_impl]
        impl<const DEPTH: usize> C<DEPTH> {
            #[requires(n <= 8)]
            #[callee]
            pub fn run(&mut self, n: u64) -> u64 {
                let mut i = 0u64;
                let mut s = 0u64;
                while i < n {
                    s += i;
                    i += 1;
                }
                self.head = (self.head + 1) % DEPTH;
                s
            }
        }
    "#;
    let config = AutoConfig {
        unroll: unroll_config(),
        narrow: ratchet_autosynth::NarrowConfig {
            enabled: true,
            ..Default::default()
        },
        ..AutoConfig::default()
    };
    let out = transform_source("test.rs", src, &config).expect("transform");
    syn::parse_file(&out.source).expect("re-parses");
    assert_eq!(out.report.unrolling.len(), 1);
    assert!(!out.report.narrowing.is_empty());
}
