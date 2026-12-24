//! Phase 0+1 tests: census, transformer desugars, registry,
//! and original-vs-transformed equivalence (pure functions
//! and a ticked CL component pair). Float-phase tests live
//! in `float_autosynth.rs`.

use ratchet_autosynth::census::CensusClass;
use ratchet_autosynth::registry::{Latency, RegistryKey, Throughput};
use ratchet_autosynth::{
    census_dir, census_paths, census_sources, pre_narrow_check, run_differential,
    run_stateful_differential, transform_source, AutoConfig, BoundFact, BoundSource, StimulusRng,
    SubstitutionRequest,
};
use std::path::PathBuf;

fn transform(src: &str) -> ratchet_autosynth::transform::TransformOutput {
    transform_source("test.rs", src, &AutoConfig::default())
        .unwrap_or_else(|e| panic!("transform failed: {e}\nsource:\n{src}"))
}

fn transform_err(src: &str) -> String {
    match transform_source("test.rs", src, &AutoConfig::default()) {
        Ok(out) => panic!("expected named error, got:\n{}", out.source),
        Err(e) => e.to_string(),
    }
}

// ---------- Phase 0: census ----------

#[test]
fn census_counts_each_class() {
    let src = r#"
        pub struct S { pub a: usize, pub b: Option<isize>, pub c: char, pub d: f64 }
        pub fn f(v: Option<usize>) -> Option<usize> {
            let x = v?;
            match x {
                n if n > 3 => Some(n),
                0 | 1 => Some(0),
                m @ 2..=5 => Some(m),
                _ => None,
            }
        }
        pub fn g(xs: [u64; 4]) -> u64 {
            let [a, .., z] = xs;
            let (p, (q, r)) = (a, (z, a));
            p + q + r
        }
        pub fn h(v: Option<u64>) -> u64 {
            let Some(x) = v else { return 0 };
            x
        }
        pub fn rec(n: u64) -> u64 { if n == 0 { 0 } else { rec(n - 1) } }
        pub fn spin(mut n: u64) -> u64 { while n != 0 && n > 1 { n -= 1; } n }
        pub fn wait(v: &dyn core::fmt::Debug) {}
        pub struct Heap { pub xs: Vec<u64> }
    "#;
    let report = census_sources("snippet", &[("s.rs".into(), src.into())]).unwrap();
    assert_eq!(report.count(CensusClass::UsizeDomain), 3); // field + param + ret
    assert_eq!(report.count(CensusClass::IsizeDomain), 1);
    assert_eq!(report.count(CensusClass::Char), 1);
    assert_eq!(report.count(CensusClass::Float), 1);
    assert_eq!(report.count(CensusClass::MatchGuard), 1);
    assert_eq!(report.count(CensusClass::TryOperator), 1);
    assert_eq!(report.count(CensusClass::LetElse), 1);
    assert_eq!(report.count(CensusClass::OrPattern), 1);
    assert_eq!(report.count(CensusClass::AtBinding), 1);
    assert_eq!(report.count(CensusClass::RangePattern), 1);
    assert_eq!(report.count(CensusClass::SlicePattern), 1);
    assert_eq!(report.count(CensusClass::NestedPattern), 1);
    assert_eq!(report.count(CensusClass::Recursion), 1);
    assert_eq!(report.count(CensusClass::DynTrait), 1);
    assert_eq!(report.count(CensusClass::HeapType), 1);
    // while with a comparison conjunct is bounded, not data-dependent.
    assert_eq!(report.count(CensusClass::DataDependentLoop), 0);
    println!("{}", report.render_markdown());
}

#[test]
fn census_stdlib_and_storage_manager() {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let stdlib = census_dir("stdlib", &manifest.join("../ratchet-stdlib/src")).unwrap();
    println!("{}", stdlib.render_markdown());
    // The corpus reality check: stdlib is already synth-shaped;
    // float is exactly the latency FPU surface.
    assert_eq!(stdlib.count(CensusClass::MatchGuard), 0);
    assert_eq!(stdlib.count(CensusClass::TryOperator), 0);
    assert_eq!(stdlib.count(CensusClass::Float), 5);
    assert_eq!(stdlib.count(CensusClass::LatencyAnnotation), 2);
    assert_eq!(stdlib.count(CensusClass::Recursion), 0);
    assert!(stdlib.synth_components >= 80);

    let sm_path = PathBuf::from("/Local/chenpeng/nova/src/cl/storage_manager.rs");
    if sm_path.exists() {
        let sm = census_paths("storage-manager", &[sm_path]).unwrap();
        println!("{}", sm.render_markdown());
        assert_eq!(sm.count(CensusClass::UsizeDomain), 55);
        assert_eq!(sm.count(CensusClass::MatchGuard), 1);
        assert_eq!(sm.count(CensusClass::TryOperator), 3);
        assert_eq!(sm.count(CensusClass::LetElse), 3);
        assert_eq!(sm.count(CensusClass::HeapType), 0);
        assert_eq!(sm.components, 1);
        assert_eq!(sm.synth_components, 0);
    }
}

// ---------- Phase 1: desugars ----------

#[test]
fn guard_and_try_desugar() {
    let out = transform(
        r#"
        pub fn classify(v: Option<usize>) -> Option<usize> {
            let n = v?;
            match n {
                m if m > 10 => Some(m * 2),
                m => Some(m + 1),
            }
        }
        "#,
    );
    assert!(!out.source.contains("usize"), "{}", out.source);
    assert!(!out.source.contains("?"), "{}", out.source);
    assert!(!out.source.contains(" if m > 10 =>"), "{}", out.source);
    assert!(out.source.contains("__autosynth_done"), "{}", out.source);
    assert_eq!(out.report.count_kind("try-operator"), 1);
    assert_eq!(out.report.count_kind("match-guard"), 1);
    assert!(out.report.count_kind("usize-carrier") >= 2);
    syn::parse_file(&out.source).expect("transformed output re-parses");
    println!("{}", out.source);
    println!("{}", out.report.render_markdown());
}

#[test]
fn pattern_desugars() {
    let out = transform(
        r#"
        pub fn f(v: (Option<u64>, u64)) -> u64 {
            match v {
                (Some(n), _) if n > 5 => n,
                (Some(0 | 1), m @ 2..=4) => m,
                (None, _) => 0,
                _ => 99,
            }
        }
        pub fn g(xs: [u64; 4]) -> u64 {
            match xs {
                [a, .., z] if a > z => a,
                [a, b, c, d] => a + b + c + d,
            }
        }
        pub fn h(v: Option<u64>) -> u64 {
            let Some(x) = v else { return 7 };
            x + 1
        }
        "#,
    );
    syn::parse_file(&out.source).expect("transformed output re-parses");
    assert!(
        out.report.count_kind("or-pattern") >= 1,
        "{:?}",
        out.report.sites
    );
    assert!(out.report.count_kind("let-else") >= 1);
    assert!(out.report.count_kind("slice-pattern") >= 1);
    assert!(!out.source.contains("..="), "{}", out.source);
    println!("{}", out.source);
}

#[test]
fn usize_and_char_carriers() {
    let out = transform(
        r#"
        pub struct S {
            pub idx: usize,
            pub tag: char,
            pub data: [u64; 8],
        }
        impl S {
            pub fn get(&self, i: usize) -> u64 {
                let c: char = 'a';
                self.data[i] + c as u64 + self.idx
            }
        }
        "#,
    );
    assert!(out.source.contains("idx : u64"), "{}", out.source);
    assert!(out.source.contains("tag : u32"), "{}", out.source);
    assert!(!out.source.contains("'a'"), "{}", out.source);
    assert!(out.source.contains("97u32"), "{}", out.source);
    assert!(
        out.source.contains("as usize"),
        "index cast: {}",
        out.source
    );
    assert!(
        out.report
            .obligations
            .iter()
            .any(|o| o.kind == "char-validity"),
        "{:?}",
        out.report.obligations
    );
    assert_eq!(out.report.count_kind("char-validity-assert"), 1);
    syn::parse_file(&out.source).expect("transformed output re-parses");
}

#[test]
fn synth_marker_added_latency_and_blackbox_untouched() {
    let out = transform(
        r#"
        use ratchet::{cl_component, cl_impl, LatencyCaller};
        #[cl_component]
        pub struct Stage {
            #[state(default = 0)]
            pub acc: usize,
            #[caller]
            pub div: LatencyCaller<(f64, f64), f64>,
        }
        #[cl_impl]
        impl Stage {
            #[latency(57, multicycle)]
            pub fn div(&self, a: f64, b: f64) -> f64 { a / b }
        }
        #[cl_component(blackbox)]
        pub struct Fp {
            #[state(default = 0.0)]
            pub result: f64,
        }
        "#,
    );
    assert!(
        out.source.contains("cl_component (synth)"),
        "{}",
        out.source
    );
    assert!(out.source.contains("acc : u64"), "{}", out.source);
    // Latency body rewritten combinationally to Bits +
    // helper (sim exact), exact FpDivSqrt64CL substitution
    // resolved at the annotated contract; LatencyCaller
    // payload rewrites with the callee signature. Blackbox
    // float storage untouched.
    assert!(!out.source.contains("a / b"), "{}", out.source);
    assert!(
        out.source.contains("fp_divsqrt :: pure :: f64_div"),
        "{}",
        out.source
    );
    assert!(
        out.source
            .contains("LatencyCaller < (Bits < 64 >, Bits < 64 >), Bits < 64 > >"),
        "{}",
        out.source
    );
    assert!(out.source.contains("result : f64"), "{}", out.source);
    assert_eq!(out.report.count_kind("latency-body-rewritten"), 1);
    assert_eq!(out.report.count_kind("synth-marker"), 1);
    assert!(out
        .report
        .sites
        .iter()
        .any(|s| s.kind == "registry-substitution" && s.detail.contains("FpDivSqrt64CL")));
}

#[test]
fn named_rejections() {
    assert!(transform_err("pub fn f(x: f64) -> f64 { x.sin() }").contains("FloatMethodUnsupported"));
    assert!(
        transform_err("pub fn f(x: f64, y: f64) -> f64 { x % y }").contains("FloatRemUnsupported")
    );
    assert!(transform_err("pub struct S { pub xs: Vec<u64> }").contains("HeapNotTier3"));
    assert!(transform_err("pub fn f(v: &dyn core::fmt::Debug) {}").contains("DynNotTier3"));
    assert!(transform_err("pub fn f(n: u64) -> u64 { f(n) }").contains("RecursionLaterPhase"));
    assert!(transform_err(
        "pub fn f(mut n: u64) -> u64 { loop { n += 1; if n > 3 { break n; } } }"
    )
    .contains("DataDependentLoopLaterPhase"));
    assert!(transform_err("pub fn f() -> u64 { let x = Some(1)?; x }")
        .contains("TryWithoutOptionResultReturn"));
    assert!(transform_err("pub fn f() -> &'static str { \"hi\" }").contains("StringNotTier3"));
}

#[test]
fn storage_manager_transforms_to_synth_shape() {
    let sm_path = PathBuf::from("/Local/chenpeng/nova/src/cl/storage_manager.rs");
    if !sm_path.exists() {
        return;
    }
    let src = std::fs::read_to_string(&sm_path).unwrap();
    let out = transform_source("storage_manager.rs", &src, &AutoConfig::default())
        .expect("StorageManager transforms");
    syn::parse_file(&out.source).expect("transformed StorageManager re-parses");
    assert!(out.source.contains("cl_component (synth)"));
    assert!(
        !out.source.contains("Option < usize"),
        "usize domain remains"
    );
    assert_eq!(out.report.count_kind("usize-carrier"), 55);
    assert_eq!(out.report.count_kind("match-guard"), 1);
    assert_eq!(out.report.count_kind("try-operator"), 3);
    assert_eq!(out.report.count_kind("let-else"), 3);
    println!(
        "storage-manager transform: {} sites, {} obligations",
        out.report.sites.len(),
        out.report.obligations.len()
    );
}

// ---------- registry skeleton ----------

#[test]
fn registry_exact_no_match_and_fallback() {
    let config = AutoConfig::default();
    // Exact: combinational f64_add/f64_div and the iterative
    // FpDivSqrtCL latency contracts (F 28 / D 57 multicycle).
    let key = RegistryKey::combinational("f64_add", &["f64", "f64"]);
    let entry = config.registry.lookup(&key).unwrap();
    assert!(entry.implementation.contains("f64_add"));
    let key = RegistryKey::combinational("f64_div", &["f64", "f64"]);
    assert!(config.registry.lookup(&key).is_ok());
    for (op, types, cycles, unit) in [
        ("f32_div", &["f32", "f32"][..], 28, "FpDivSqrt32CL"),
        ("f32_sqrt", &["f32"][..], 28, "FpDivSqrt32CL"),
        ("f64_div", &["f64", "f64"][..], 57, "FpDivSqrt64CL"),
        ("f64_sqrt", &["f64"][..], 57, "FpDivSqrt64CL"),
    ] {
        let key = RegistryKey::new(op, types, Latency::Cycles(cycles), Throughput::Multicycle);
        let entry = config.registry.lookup(&key).unwrap();
        assert!(entry.implementation.contains(unit), "{entry:?}");
    }

    // No exact unit at the FpuLatencyCL example contracts
    // (div 10 pipelined / sqrt 20 multicycle): named
    // no-match listing nearest.
    for (op, types, cycles, tp) in [
        ("f64_div", &["f64", "f64"][..], 10, Throughput::Pipelined),
        ("f64_sqrt", &["f64"][..], 20, Throughput::Multicycle),
    ] {
        let key = RegistryKey::new(op, types, Latency::Cycles(cycles), tp);
        let err = config.registry.lookup(&key).unwrap_err().to_string();
        assert!(err.contains("RegistryNoMatch"), "{err}");
        assert!(err.contains("nearest"), "{err}");
        assert!(err.contains(op), "{err}");
    }

    // Comb+delay fallback: opt-in only, warned + ledgered.
    let request = SubstitutionRequest {
        key: RegistryKey::new(
            "f64_add",
            &["f64", "f64"],
            Latency::Cycles(4),
            Throughput::Multicycle,
        ),
        site: "test adder".into(),
    };
    let mut cfg = AutoConfig::default();
    cfg.substitution_requests = vec![request.clone()];
    let err = transform_source("t.rs", "pub fn f() {}", &cfg)
        .unwrap_err()
        .to_string();
    assert!(err.contains("RegistryNoMatch"), "{err}");

    cfg.allow_comb_delay_fallback = true;
    let out = transform_source("t.rs", "pub fn f() {}", &cfg).unwrap();
    assert_eq!(out.report.count_kind("registry-comb-delay-fallback"), 1);
    assert!(
        out.report
            .warnings
            .iter()
            .any(|w| w.contains("comb+delay fallback")),
        "{:?}",
        out.report.warnings
    );
    assert!(
        out.report
            .deltas
            .iter()
            .any(|d| d.contains("comb+delay fallback")),
        "{:?}",
        out.report.deltas
    );

    // No reverse fallback: a latency-only entry cannot serve
    // a combinational request even with the flag on.
    let mut cfg = AutoConfig::default();
    cfg.allow_comb_delay_fallback = true;
    cfg.registry = ratchet_autosynth::Registry::new();
    cfg.registry.register(ratchet_autosynth::RegistryEntry {
        key: RegistryKey::new(
            "f64_div",
            &["f64", "f64"],
            Latency::Cycles(57),
            Throughput::Multicycle,
        ),
        implementation: "ratchet_stdlib::fp_divsqrt::FpDivSqrt64CL".into(),
        delta: None,
    });
    let request = SubstitutionRequest {
        key: RegistryKey::combinational("f64_div", &["f64", "f64"]),
        site: "test divider".into(),
    };
    cfg.substitution_requests = vec![request];
    let err = transform_source("t.rs", "pub fn f() {}", &cfg)
        .unwrap_err()
        .to_string();
    assert!(err.contains("RegistryNoMatch"), "{err}");
}

#[test]
fn bound_fact_carryover_and_pre_narrow_check() {
    let fact = BoundFact {
        target: "head".into(),
        predicate: "head < DEPTH".into(),
        source: BoundSource::Requires,
        width: Some(13),
    };
    let check = pre_narrow_check(&fact, "head");
    assert!(check.contains("assert!((head < DEPTH)"), "{check}");
    assert!(check.contains("1u64 << 13"), "{check}");
    assert!(check.contains("bound-exceed fault"), "{check}");

    let mut cfg = AutoConfig::default();
    cfg.bound_facts = vec![fact];
    let out = transform_source(
        "t.rs",
        "#[requires(head < DEPTH)] pub fn f(head: usize) -> usize { head }",
        &cfg,
    )
    .unwrap();
    assert!(
        out.report
            .obligations
            .iter()
            .any(|o| o.kind == "narrowing-bound" && o.source == Some(BoundSource::Requires)),
        "{:?}",
        out.report.obligations
    );
    assert!(
        out.report
            .obligations
            .iter()
            .any(|o| o.kind == "contract-bound-carryover"),
        "{:?}",
        out.report.obligations
    );
}

// ---------- equivalence harness proof ----------

fn classify_original(v: Option<usize>) -> Option<usize> {
    let n = v?;
    match n {
        m if m > 10 => Some(m * 2),
        m => Some(m + 1),
    }
}

/// The decision-tree form the transformer emits (u64 carrier).
fn classify_transformed(v: Option<u64>) -> Option<u64> {
    let n = match v {
        Some(__autosynth_v) => __autosynth_v,
        None => return None,
    };
    let __autosynth_scrut = n;
    let mut __autosynth_done = false;
    let mut __autosynth_result = None;
    if !__autosynth_done {
        let m = __autosynth_scrut;
        if m > 10 {
            __autosynth_result = Some(Some(m * 2));
            __autosynth_done = true;
        }
    }
    if !__autosynth_done {
        let m = __autosynth_scrut;
        __autosynth_result = Some(Some(m + 1));
        __autosynth_done = true;
    }
    match __autosynth_result {
        Some(__autosynth_v) => __autosynth_v,
        None => panic!("autosynth: no match arm taken"),
    }
}

#[test]
fn equivalence_pure_directed_and_random() {
    let mut inputs: Vec<Option<u64>> = vec![
        None,
        Some(0),
        Some(1),
        Some(10),
        Some(11),
        Some(u64::MAX / 4),
    ];
    let mut rng = StimulusRng::new(0xA070_5EED);
    for _ in 0..10_000 {
        inputs.push(if rng.bool() {
            Some(rng.range(0, 100))
        } else {
            None
        });
    }
    let report = run_differential(
        "classify guard+try+usize",
        &inputs,
        |v| classify_original(v.map(|n| n as usize)).map(|n| n as u64),
        |v| classify_transformed(*v),
    );
    println!("{}", report.summary());
    report.assert_equivalent();

    // Fault class comparison: overflow faults on both sides.
    let inputs = vec![Some(u64::MAX), Some(20)];
    let report = run_differential(
        "classify overflow fault",
        &inputs,
        |v| classify_original(v.map(|n| n as usize)).map(|n| n as u64),
        |v| classify_transformed(*v),
    );
    println!("{}", report.summary());
    assert_eq!(report.faults, 1);
    report.assert_equivalent();
}

#[test]
fn equivalence_pattern_forms() {
    fn original(v: (Option<u64>, u64)) -> u64 {
        match v {
            (Some(n), _) if n > 5 => n,
            (Some(0 | 1), m @ 2..=4) => m,
            (None, _) => 0,
            _ => 99,
        }
    }
    fn transformed(v: (Option<u64>, u64)) -> u64 {
        // Decision tree over the expanded arms.
        let scrut = v;
        let mut done = false;
        let mut result = None;
        if !done
            && match scrut.0 {
                Some(elem) => elem > 5,
                _ => false,
            }
        {
            let n = match scrut.0 {
                Some(elem) => elem,
                _ => panic!("refuted"),
            };
            result = Some(n);
            done = true;
        }
        if !done
            && (match scrut.0 {
                Some(elem) => elem == 0,
                _ => false,
            } && scrut.1 >= 2
                && scrut.1 <= 4)
        {
            result = Some(scrut.1);
            done = true;
        }
        if !done
            && (match scrut.0 {
                Some(elem) => elem == 1,
                _ => false,
            } && scrut.1 >= 2
                && scrut.1 <= 4)
        {
            result = Some(scrut.1);
            done = true;
        }
        if !done
            && match scrut.0 {
                None => true,
                _ => false,
            }
        {
            result = Some(0);
            done = true;
        }
        if !done {
            result = Some(99);
            done = true;
        }
        let _ = done;
        result.unwrap()
    }
    let mut inputs: Vec<(Option<u64>, u64)> = vec![
        (None, 0),
        (Some(0), 2),
        (Some(1), 4),
        (Some(1), 5),
        (Some(6), 0),
        (Some(5), 3),
        (Some(2), 3),
    ];
    let mut rng = StimulusRng::new(42);
    for _ in 0..10_000 {
        inputs.push((
            if rng.bool() {
                Some(rng.range(0, 10))
            } else {
                None
            },
            rng.range(0, 10),
        ));
    }
    let report = run_differential(
        "pattern forms",
        &inputs,
        |v| original(*v),
        |v| transformed(*v),
    );
    println!("{}", report.summary());
    report.assert_equivalent();
}

// ---------- CL component cycle equivalence ----------

use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, Sim};

/// Original tier-3 component: usize domain, match guard.
#[cl_component]
pub struct OrigCL {
    #[state(default = 0)]
    pub acc: usize,
    #[next]
    pub acc_next: Next<usize>,
    #[pending(vis = bypass)]
    pub req: Pending<Option<usize>>,
}

impl OrigCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl OrigCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Option<usize>) {
        self.req.set(v);
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let d = match v {
                Some(n) if n > 10 => n * 2,
                Some(n) => n + 1,
                None => 0,
            };
            self.acc_next.set(self.acc + d);
        }
    }
}

/// Transformed synth component: u64 carrier, decision tree,
/// synth marker — the form the transformer emits.
#[cl_component(synth)]
pub struct SynthCL {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<Option<u64>>,
}

impl SynthCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SynthCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Option<u64>) {
        self.req.set(v);
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let __autosynth_scrut = v;
            let mut __autosynth_done = false;
            let mut __autosynth_result = None;
            if !__autosynth_done
                && match __autosynth_scrut {
                    Some(__autosynth_elem) => __autosynth_elem > 10,
                    _ => false,
                }
            {
                let n = match __autosynth_scrut {
                    Some(__autosynth_elem) => __autosynth_elem,
                    _ => panic!("autosynth: pattern refuted after condition held"),
                };
                __autosynth_result = Some(n * 2);
                __autosynth_done = true;
            }
            if !__autosynth_done
                && match __autosynth_scrut {
                    Some(_) => true,
                    _ => false,
                }
            {
                let n = match __autosynth_scrut {
                    Some(__autosynth_elem) => __autosynth_elem,
                    _ => panic!("autosynth: pattern refuted after condition held"),
                };
                __autosynth_result = Some(n + 1);
                __autosynth_done = true;
            }
            if !__autosynth_done
                && match __autosynth_scrut {
                    None => true,
                    _ => false,
                }
            {
                __autosynth_result = Some(0);
                __autosynth_done = true;
            }
            let d = match __autosynth_result {
                Some(__autosynth_v) => __autosynth_v,
                None => panic!("autosynth: no match arm taken"),
            };
            self.acc_next.set(self.acc + d);
        }
    }
}

struct OrigModel {
    sim: Sim,
    comp: CompHandle<OrigCL>,
    prod: Caller<Option<usize>, ()>,
}

struct SynthModel {
    sim: Sim,
    comp: CompHandle<SynthCL>,
    prod: Caller<Option<u64>, ()>,
}

fn make_orig() -> OrigModel {
    let mut sim = Sim::new();
    let comp = sim.add_named("orig", OrigCL::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, OrigCL::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate orig");
    OrigModel { sim, comp, prod }
}

fn make_synth() -> SynthModel {
    let mut sim = Sim::new();
    let comp = sim.add_named("synth", SynthCL::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, SynthCL::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate synth");
    SynthModel { sim, comp, prod }
}

#[test]
fn equivalence_cl_component_cycle_exact() {
    // One stimulus per cycle; observable is (accepted, acc
    // after the tick) — acc moves at the next COMMIT, so
    // per-cycle comparison proves cycle-exactness, not just
    // final values.
    let mut inputs: Vec<Option<u64>> =
        vec![None, Some(0), Some(10), Some(11), Some(3), None, Some(100)];
    let mut rng = StimulusRng::new(0xC1C1E);
    for _ in 0..2_000 {
        inputs.push(if rng.bool() {
            Some(rng.range(0, 50))
        } else {
            None
        });
    }
    let report = run_stateful_differential(
        "OrigCL vs SynthCL",
        &inputs,
        make_orig,
        |m: &mut OrigModel, v: &Option<u64>| {
            let mut accepted = false;
            let prod = &mut m.prod;
            let input = v.map(|n| n as usize);
            m.sim
                .tick_with(|| accepted = prod.try_call(input).is_some());
            (accepted, m.comp.borrow().acc as u64)
        },
        make_synth,
        |m: &mut SynthModel, v: &Option<u64>| {
            let mut accepted = false;
            let prod = &mut m.prod;
            let input = *v;
            m.sim
                .tick_with(|| accepted = prod.try_call(input).is_some());
            (accepted, m.comp.borrow().acc)
        },
    );
    println!("{}", report.summary());
    report.assert_equivalent();
}
