//! Float phase tests (SPEC v0.25): transformer rewriting,
//! registry entries/contracts, latency resolution, and
//! original-vs-transformed equivalence against host float
//! semantics through the stdlib helpers the transformer
//! emits (directed specials + deterministic random, NaN
//! canonicalization accounted).

use ratchet::Bits;
use ratchet_autosynth::registry::RegistryKey;
use ratchet_autosynth::{run_differential, transform_source, AutoConfig, StimulusRng};
use ratchet_stdlib::{fp_addmul, fp_divsqrt, fp_foundation};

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

// ---------- rewriting: types, ops, methods, literals ----------

#[test]
fn float_types_and_ops_rewrite() {
    let out = transform(
        r#"
        use ratchet::{cl_component, cl_impl, Bits};
        #[cl_component]
        pub struct Fpu {
            #[state(default = 0.0)]
            pub acc: f64,
            #[state(default = 1.5f32)]
            pub gain: f32,
        }
        #[cl_impl]
        impl Fpu {
            pub fn step(&self, x: f64, y: f32) -> f64 {
                let a: f32 = y * 2.0 + self.gain;
                let mut b = x - a as f64;
                b += x / 3.0;
                b *= -x;
                let c = b.sqrt().abs().min(x).max(0.0);
                if c >= self.acc && c != x && !c.is_nan() && c.is_finite() {
                    c
                } else if c < 1.0 || c <= 2.0 || c > 3.0 || c == x {
                    -c
                } else {
                    f64::NAN
                }
            }
            pub fn bits(&self, x: f32) -> u32 {
                x.to_bits() + f32::from_bits(0x3f800000).to_bits()
            }
            pub fn classify(&self, x: f64) -> bool {
                x.is_infinite() || x.is_nan()
            }
        }
        "#,
    );
    let src = &out.source;
    syn::parse_file(src).expect("transformed output re-parses");
    assert!(src.contains("cl_component (synth)"), "{src}");
    assert!(src.contains("acc : Bits < 64 >"), "{src}");
    assert!(src.contains("gain : Bits < 32 >"), "{src}");
    // State defaults are call-free value construction.
    assert!(src.contains("default = Bits :: < 64 > :: ZERO"), "{src}");
    assert!(
        !src.contains("default = Bits :: < 32 > :: from_u64"),
        "{src}"
    );
    for needle in [
        "fp_addmul :: pure :: f32_mul",
        "fp_addmul :: pure :: f32_add",
        "fp_foundation :: pure :: fcvt_d_s",
        "fp_addmul :: pure :: f64_sub",
        "fp_addmul :: pure :: f64_add",
        "fp_divsqrt :: pure :: f64_div",
        "fp_addmul :: pure :: f64_mul",
        "fp_foundation :: pure :: f64_sgnjn",
        "fp_divsqrt :: pure :: f64_sqrt",
        "fp_foundation :: pure :: f64_sgnj",
        "fp_foundation :: pure :: f64_min",
        "fp_foundation :: pure :: f64_max",
        "fp_foundation :: pure :: f64_cmp_le",
        "fp_foundation :: pure :: f64_cmp_eq",
        "fp_foundation :: pure :: f64_cmp_lt",
        "fp_foundation :: pure :: f64_classify",
        "fp_foundation :: pure :: fmv_x_w",
        "fp_foundation :: pure :: fmv_w_x",
        "Bits :: < 64 > :: from_u64 (0x7ff8000000000000u64)",
        "Bits :: < 32 > :: from_u64 (0x40000000u64)",
    ] {
        assert!(src.contains(needle), "missing {needle} in:\n{src}");
    }
    // No float type or literal remains in the datapath.
    assert!(
        !src.contains("x : f64") && !src.contains("y : f32"),
        "{src}"
    );
    assert!(!src.contains("-> f64") && !src.contains("-> f32"), "{src}");
    // NaN canonicalization ledgered per arithmetic site.
    let nan_deltas = out
        .report
        .deltas
        .iter()
        .filter(|d| d.contains("NaN result canonicalized"))
        .count();
    assert!(nan_deltas >= 6, "deltas: {:?}", out.report.deltas);
    assert!(out.report.count_kind("float-arith") >= 3);
    assert_eq!(out.report.count_kind("float-compound-assign"), 2);
    assert!(out.report.count_kind("float-compare") >= 6);
    assert!(out.report.count_kind("registry-substitution") >= 12);
    println!(
        "float rewrite: {} sites, {} deltas, {} obligations",
        out.report.sites.len(),
        out.report.deltas.len(),
        out.report.obligations.len()
    );
}

#[test]
fn float_casts_rewrite_with_saturating_delta() {
    let out = transform(
        r#"
        pub fn casts(x: f64, y: f32, n: i32, m: u8, big: u64) -> i32 {
            let a = x as i32;
            let b = y as u64;
            let c = x as i16;
            let d = (n as f64) + (m as f32) as f64 + (big as f64);
            let e = x as f32;
            a + (b as i32) + (c as i32) + (d as i32) + (e as i32)
        }
        "#,
    );
    let src = &out.source;
    syn::parse_file(src).expect("transformed output re-parses");
    for needle in [
        "fp_foundation :: pure :: fcvt_w_d",
        "fp_foundation :: pure :: fcvt_lu_s",
        "fp_foundation :: pure :: fcvt_d_w",
        "fp_foundation :: pure :: fcvt_s_wu",
        "fp_foundation :: pure :: fcvt_d_lu",
        "fp_foundation :: pure :: fcvt_s_d",
        // Rust saturating wrapper: NaN check before fcvt.
        "0x7ff0000000000000u64",
    ] {
        assert!(src.contains(needle), "missing {needle} in:\n{src}");
    }
    // The fcvt delta vs RISC-V is named per float->int site.
    let cast_deltas = out
        .report
        .deltas
        .iter()
        .filter(|d| d.contains("delta vs raw RISC-V fcvt"))
        .count();
    assert_eq!(cast_deltas, 5, "deltas: {:?}", out.report.deltas);
}

#[test]
fn float_unsupported_named_errors() {
    assert!(transform_err("pub fn f(x: f64) -> f64 { x.sin() }").contains("FloatMethodUnsupported"));
    assert!(
        transform_err("pub fn f(x: f64, y: f64) -> f64 { x % y }").contains("FloatRemUnsupported")
    );
    assert!(
        transform_err("pub fn f(x: f64) -> i128 { x as i128 }").contains("FloatCastUnsupported")
    );
    assert!(transform_err("pub fn f(x: i128) -> f64 { x as f64 }").contains("FloatCastUnsupported"));
}

// ---------- registry: all combinational ops + contracts ----------

#[test]
fn registry_all_combinational_float_ops() {
    let config = AutoConfig::default();
    let mut checked = 0;
    for ty in ["f32", "f64"] {
        for (op, types) in [
            ("add", vec![ty, ty]),
            ("sub", vec![ty, ty]),
            ("mul", vec![ty, ty]),
            ("div", vec![ty, ty]),
            ("sqrt", vec![ty]),
            ("neg", vec![ty]),
            ("abs", vec![ty]),
            ("min", vec![ty, ty]),
            ("max", vec![ty, ty]),
            ("cmp_eq", vec![ty, ty]),
            ("cmp_lt", vec![ty, ty]),
            ("cmp_le", vec![ty, ty]),
            ("classify", vec![ty]),
            ("is_nan", vec![ty]),
            ("is_infinite", vec![ty]),
            ("is_finite", vec![ty]),
            ("to_bits", vec![ty]),
            ("from_bits", vec![ty]),
        ] {
            let key = RegistryKey::combinational(format!("{ty}_{op}"), &types);
            let entry = config
                .registry
                .lookup(&key)
                .unwrap_or_else(|e| panic!("missing comb entry {key}: {e}"));
            assert!(
                entry.implementation.contains("::pure::"),
                "{key} -> {}",
                entry.implementation
            );
            assert!(entry.delta.is_some(), "{key} has no delta ledger text");
            checked += 1;
        }
    }
    for (op, types) in [
        ("f32_to_f64", vec!["f32"]),
        ("f64_to_f32", vec!["f64"]),
        ("i32_to_f32", vec!["i32"]),
        ("u32_to_f32", vec!["u32"]),
        ("i64_to_f32", vec!["i64"]),
        ("u64_to_f32", vec!["u64"]),
        ("i32_to_f64", vec!["i32"]),
        ("u32_to_f64", vec!["u32"]),
        ("i64_to_f64", vec!["i64"]),
        ("u64_to_f64", vec!["u64"]),
        ("f32_to_i32", vec!["f32"]),
        ("f32_to_u32", vec!["f32"]),
        ("f32_to_i64", vec!["f32"]),
        ("f32_to_u64", vec!["f32"]),
        ("f64_to_i32", vec!["f64"]),
        ("f64_to_u32", vec!["f64"]),
        ("f64_to_i64", vec!["f64"]),
        ("f64_to_u64", vec!["f64"]),
    ] {
        let key = RegistryKey::combinational(op, &types);
        assert!(config.registry.lookup(&key).is_ok(), "missing {key}");
        checked += 1;
    }
    println!("registry combinational float entries checked: {checked}");
    assert_eq!(checked, 54);
}

// ---------- latency resolution ----------

const FPU_LATENCY_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Bits};
#[cl_component]
pub struct FpuLatencyCL {
    #[state(default = 0)]
    pub dummy: u64,
}
impl FpuLatencyCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl FpuLatencyCL {
    #[latency(10, pipelined)]
    pub fn div(&self, a: f64, b: f64) -> f64 {
        a / b
    }
    #[latency(20, multicycle)]
    pub fn sqrt(&self, a: f64) -> f64 {
        a.sqrt()
    }
}
"#;

#[test]
fn latency_fpu_no_exact_match_is_named_error() {
    // div 10 pipelined / sqrt 20 multicycle have no exact
    // stdlib unit (FpDivSqrtCL is 57 multicycle for D).
    let err = transform_err(FPU_LATENCY_SRC);
    assert!(err.contains("RegistryNoMatch"), "{err}");
    assert!(err.contains("f64_div"), "{err}");
    assert!(err.contains("nearest"), "{err}");
}

#[test]
fn latency_fpu_comb_delay_opt_in_ledgers_warning() {
    let mut cfg = AutoConfig::default();
    cfg.allow_comb_delay_fallback = true;
    let out = transform_source("latency_fpu.rs", FPU_LATENCY_SRC, &cfg)
        .expect("comb+delay opt-in transforms FpuLatencyCL");
    let src = &out.source;
    syn::parse_file(src).expect("transformed output re-parses");
    assert!(src.contains("cl_component (synth)"), "{src}");
    assert!(src.contains("a : Bits < 64 >"), "{src}");
    assert!(src.contains("-> Bits < 64 >"), "{src}");
    assert!(src.contains("fp_divsqrt :: pure :: f64_div"), "{src}");
    assert!(src.contains("fp_divsqrt :: pure :: f64_sqrt"), "{src}");
    assert!(!src.contains("a : f64") && !src.contains("-> f64"), "{src}");
    assert_eq!(out.report.count_kind("latency-body-rewritten"), 2);
    assert_eq!(out.report.count_kind("registry-comb-delay-fallback"), 2);
    assert_eq!(
        out.report
            .warnings
            .iter()
            .filter(|w| w.contains("comb+delay fallback"))
            .count(),
        2,
        "warnings: {:?}",
        out.report.warnings
    );
    assert!(out
        .report
        .deltas
        .iter()
        .any(|d| d.contains("comb+delay fallback")));
}

#[test]
fn latency_exact_fpdivsqrt_contracts_resolve() {
    let out = transform(
        r#"
        use ratchet::{cl_component, cl_impl, Bits};
        #[cl_component]
        pub struct Units {
            #[state(default = 0)]
            pub dummy: u64,
        }
        #[cl_impl]
        impl Units {
            #[latency(57, multicycle)]
            pub fn div64(&self, a: f64, b: f64) -> f64 { a / b }
            #[latency(57, multicycle)]
            pub fn sqrt64(&self, a: f64) -> f64 { a.sqrt() }
            #[latency(28, multicycle)]
            pub fn div32(&self, a: f32, b: f32) -> f32 { a / b }
            #[latency(28, multicycle)]
            pub fn sqrt32(&self, a: f32) -> f32 { a.sqrt() }
        }
        "#,
    );
    assert!(out.report.warnings.is_empty(), "{:?}", out.report.warnings);
    for unit in ["FpDivSqrt64CL", "FpDivSqrt32CL"] {
        assert!(
            out.report
                .sites
                .iter()
                .any(|s| s.kind == "registry-substitution" && s.detail.contains(unit)),
            "no {unit} substitution in {:?}",
            out.report.sites
        );
    }
    // Wrong throughput at the exact cycle count still misses.
    let err = transform_err(
        r#"
        use ratchet::{cl_component, cl_impl, Bits};
        #[cl_component]
        pub struct U { #[state(default = 0)] pub dummy: u64 }
        #[cl_impl]
        impl U {
            #[latency(57, pipelined)]
            pub fn div(&self, a: f64, b: f64) -> f64 { a / b }
        }
        "#,
    );
    assert!(err.contains("RegistryNoMatch"), "{err}");
}

#[test]
fn fpu_latency_transformed_emits_sv() {
    // Closing FpuLatencyCL: transformed (comb+delay opt-in,
    // since 10/20 have no exact unit) source is synth + Bits,
    // and the SV emitter accepts it with the stdlib pure
    // helper sources supplied.
    let mut cfg = AutoConfig::default();
    cfg.allow_comb_delay_fallback = true;
    let out =
        transform_source("latency_fpu.rs", FPU_LATENCY_SRC, &cfg).expect("transform FpuLatencyCL");
    assert!(
        out.source.contains("cl_component (synth)"),
        "{}",
        out.source
    );
    assert!(out.source.contains("Bits < 64 >"), "{}", out.source);
    assert!(
        !out.source.contains("a : f64") && !out.source.contains("-> f64"),
        "{}",
        out.source
    );

    let stdlib_src =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../ratchet-stdlib/src");
    let mut sources = vec![ratchet_sv::SourceFile::new("latency_fpu.rs", &out.source)];
    for name in ["fp_divsqrt.rs"] {
        let text = std::fs::read_to_string(stdlib_src.join(name))
            .unwrap_or_else(|e| panic!("read {name}: {e}"));
        sources.push(ratchet_sv::SourceFile::new(name, &text));
    }
    let emitted = ratchet_sv::emit(&sources, &ratchet_sv::EmitConfig::new("FpuLatencyCL"))
        .expect("SV emission of transformed FpuLatencyCL");
    assert!(emitted.sv.contains("module FpuLatencyCL"), "{}", emitted.sv);
    println!(
        "FpuLatencyCL SV: {} bytes, shapes {:?}",
        emitted.sv.len(),
        emitted.shapes
    );
}

// ---------- equivalence vs host through emitted helpers ----------

fn canon64(v: f64) -> u64 {
    if v.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        v.to_bits()
    }
}
fn canon32(v: f32) -> u64 {
    if v.is_nan() {
        0x7fc0_0000
    } else {
        v.to_bits() as u64
    }
}

fn directed64() -> Vec<u64> {
    [
        0.0f64,
        -0.0,
        1.0,
        -1.0,
        1.5,
        -2.75,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::MAX,
        f64::MIN,
        f64::MIN_POSITIVE,
        5e-324, // smallest subnormal
        1e300,
        -1e-300,
        123456.789,
    ]
    .iter()
    .map(|v| v.to_bits())
    .chain([0x7ff0_0000_0000_0001, 0xfff8_1234_5678_9abc]) // sNaN, NaN payload
    .collect()
}

#[test]
fn equivalence_float_ops_vs_host() {
    // The transformed forms, spelled exactly as the
    // transformer emits them (asserted in the rewrite tests
    // above), against host Rust float semantics. NaN results
    // compare canonicalized — the ledgered delta.
    let directed = directed64();
    let mut rng = StimulusRng::new(0xf10a7);
    let mut cases: Vec<(u64, u64)> = Vec::new();
    for &a in &directed {
        for &b in &directed {
            cases.push((a, b));
        }
    }
    for _ in 0..4000 {
        cases.push((rng.next_u64(), rng.next_u64()));
    }
    // Finite-biased randoms (exponent clamped) for rounding
    // coverage beyond specials.
    for _ in 0..4000 {
        let a =
            (rng.next_u64() & 0x800f_ffff_ffff_ffff) | ((0x3c0 + (rng.next_u64() % 0x80)) << 52);
        let b =
            (rng.next_u64() & 0x800f_ffff_ffff_ffff) | ((0x3c0 + (rng.next_u64() % 0x80)) << 52);
        cases.push((a, b));
    }
    let report = run_differential(
        "f64-arith-cmp",
        &cases,
        |&(a, b)| {
            let (x, y) = (f64::from_bits(a), f64::from_bits(b));
            [
                canon64(x + y),
                canon64(x - y),
                canon64(x * y),
                canon64(x / y),
                canon64(x.sqrt()),
                // Rust leaves the sign of a zero min/max
                // result unspecified (profile-dependent);
                // the RISC-V helper returns min=-0, max=+0,
                // ledgered in the registry delta.
                if x == 0.0 && y == 0.0 && x.signum() != y.signum() {
                    0x8000_0000_0000_0000
                } else {
                    canon64(x.min(y))
                },
                if x == 0.0 && y == 0.0 && x.signum() != y.signum() {
                    0
                } else {
                    canon64(x.max(y))
                },
                (x == y) as u64,
                (x != y) as u64,
                (x < y) as u64,
                (x <= y) as u64,
                (x > y) as u64,
                (x >= y) as u64,
                x.is_nan() as u64,
                x.is_infinite() as u64,
                x.is_finite() as u64,
                (-x).to_bits(),
                x.abs().to_bits(),
            ]
        },
        |&(a, b)| {
            let (x, y) = (Bits::<64>::from_u64(a), Bits::<64>::from_u64(b));
            [
                fp_addmul::f64_add(x, y, 0).0.to_u64(),
                fp_addmul::f64_sub(x, y, 0).0.to_u64(),
                fp_addmul::f64_mul(x, y, 0).0.to_u64(),
                fp_divsqrt::f64_div(x, y, 0).0.to_u64(),
                fp_divsqrt::f64_sqrt(x, 0).0.to_u64(),
                fp_foundation::f64_min(x, y).0.to_u64(),
                fp_foundation::f64_max(x, y).0.to_u64(),
                fp_foundation::f64_cmp_eq(x, y).0 as u64,
                (!fp_foundation::f64_cmp_eq(x, y).0) as u64,
                fp_foundation::f64_cmp_lt(x, y).0 as u64,
                fp_foundation::f64_cmp_le(x, y).0 as u64,
                fp_foundation::f64_cmp_lt(y, x).0 as u64,
                fp_foundation::f64_cmp_le(y, x).0 as u64,
                (fp_foundation::f64_classify(x) & 0x300 != 0) as u64,
                (fp_foundation::f64_classify(x) & 0x81 != 0) as u64,
                (fp_foundation::f64_classify(x) & 0x381 == 0) as u64,
                fp_foundation::f64_sgnjn(x, x).to_u64(),
                fp_foundation::f64_sgnj(x, Bits::<64>::from_u64(0)).to_u64(),
            ]
        },
    );
    println!("{}", report.summary());
    report.assert_equivalent();
}

#[test]
fn equivalence_f32_and_casts_vs_host() {
    let mut rng = StimulusRng::new(0xca57);
    let mut cases: Vec<u64> = directed64();
    for _ in 0..4000 {
        cases.push(rng.next_u64());
    }
    let report = run_differential(
        "f64-casts",
        &cases,
        |&a| {
            let x = f64::from_bits(a);
            (
                x as i32,
                x as u32,
                x as i64,
                x as u64,
                x as i16,
                x as u8,
                canon32(x as f32),
            )
        },
        |&a| {
            // Transformed forms: saturating wrapper (NaN -> 0,
            // rm=1) + narrow clamp, as emitted.
            let x = Bits::<64>::from_u64(a);
            let is_nan = (x.to_u64() & 0x7ff0_0000_0000_0000) == 0x7ff0_0000_0000_0000
                && (x.to_u64() & 0x000f_ffff_ffff_ffff) != 0;
            let i32v = if is_nan {
                0
            } else {
                (fp_foundation::fcvt_w_d(x, 1).0.to_u64() as u32) as i32
            };
            let u32v = if is_nan {
                0
            } else {
                fp_foundation::fcvt_wu_d(x, 1).0.to_u64() as u32
            };
            let i64v = if is_nan {
                0
            } else {
                fp_foundation::fcvt_l_d(x, 1).0.to_u64() as i64
            };
            let u64v = if is_nan {
                0
            } else {
                fp_foundation::fcvt_lu_d(x, 1).0.to_u64()
            };
            let i16v = if is_nan {
                0
            } else if i32v > 32767 {
                32767
            } else if i32v < -32768 {
                -32768
            } else {
                i32v as i16
            };
            let u8v = if is_nan {
                0
            } else if u32v > 255 {
                255
            } else {
                u32v as u8
            };
            (
                i32v,
                u32v,
                i64v,
                u64v,
                i16v,
                u8v,
                fp_foundation::fcvt_s_d(x, 0).0.to_u64(),
            )
        },
    );
    println!("{}", report.summary());
    report.assert_equivalent();

    // int -> float, directed endpoints + random.
    let mut ints: Vec<i64> = vec![
        0,
        1,
        -1,
        i32::MAX as i64,
        i32::MIN as i64,
        i64::MAX,
        i64::MIN,
        (1i64 << 53) + 1,
        -(1i64 << 53) - 1,
    ];
    for _ in 0..2000 {
        ints.push(rng.next_u64() as i64);
    }
    let report = run_differential(
        "int-to-float",
        &ints,
        |&n| {
            (
                canon64(n as f64),
                canon32(n as f32),
                canon64(n as u64 as f64),
            )
        },
        |&n| {
            (
                fp_foundation::fcvt_d_l(Bits::<64>::from_u64(n as u64), 0)
                    .0
                    .to_u64(),
                fp_foundation::fcvt_s_l(Bits::<64>::from_u64(n as u64), 0)
                    .0
                    .to_u64(),
                fp_foundation::fcvt_d_lu(Bits::<64>::from_u64(n as u64), 0)
                    .0
                    .to_u64(),
            )
        },
    );
    println!("{}", report.summary());
    report.assert_equivalent();

    // f32 arithmetic spot equivalence (directed + random).
    let mut cases32: Vec<(u32, u32)> = Vec::new();
    for &a in &[
        0.0f32,
        -0.0,
        1.0,
        -1.5,
        f32::INFINITY,
        f32::NAN,
        f32::MAX,
        1e-40,
    ] {
        for &b in &[0.0f32, 1.0, -2.0, f32::INFINITY, f32::NAN, 3.25] {
            cases32.push((a.to_bits(), b.to_bits()));
        }
    }
    for _ in 0..2000 {
        cases32.push((rng.next_u64() as u32, rng.next_u64() as u32));
    }
    let report = run_differential(
        "f32-arith",
        &cases32,
        |&(a, b)| {
            let (x, y) = (f32::from_bits(a), f32::from_bits(b));
            (
                canon32(x + y),
                canon32(x * y),
                canon32(x / y),
                canon32(x.sqrt()),
                canon64(x as f64),
            )
        },
        |&(a, b)| {
            let (x, y) = (
                Bits::<32>::from_u64(a as u64),
                Bits::<32>::from_u64(b as u64),
            );
            (
                fp_addmul::f32_add(x, y, 0).0.to_u64(),
                fp_addmul::f32_mul(x, y, 0).0.to_u64(),
                fp_divsqrt::f32_div(x, y, 0).0.to_u64(),
                fp_divsqrt::f32_sqrt(x, 0).0.to_u64(),
                fp_foundation::fcvt_d_s(x).0.to_u64(),
            )
        },
    );
    println!("{}", report.summary());
    report.assert_equivalent();
}
