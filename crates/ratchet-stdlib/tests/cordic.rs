//! Tests for `ratchet_stdlib::cordic` (fixed-point CORDIC
//! rotation/vectoring pure helpers, `CordicIterCL`,
//! `CordicPipeCL`).
//!
//! Equivalence judge: angle/gain tables against `f64`
//! recomputation; rotation and sin/cos against `f64` over
//! the convergence range with asserted error bounds at
//! 16/20/24 iterations; vectoring magnitude/angle against
//! `f64` over all quadrants (modulo-4 angle unwrap);
//! directed corners and deterministic randomized vectors;
//! component latency/throughput/back-to-back/bubble/hold
//! checks bit-compared against the pure helpers.

use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::cordic::{
    pure, CordicIterCL, CordicMode, CordicPipeCL, CordicReq, CORDIC_MAX_ITERS, CORDIC_RANGE_Q30,
};

const S: f64 = (1u64 << 30) as f64;

fn q30(v: f64) -> i32 {
    (v * S).round() as i32
}

fn unq(v: i32) -> f64 {
    v as f64 / S
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    /// Uniform in [0, 1).
    fn unit(&mut self) -> f64 {
        (self.next() % (1 << 53)) as f64 / (1u64 << 53) as f64
    }
    fn range(&mut self, lo: f64, hi: f64) -> f64 {
        lo + (hi - lo) * self.unit()
    }
}

/// Unwrap a modulo-4 Q2.30 angle to the representative
/// nearest `theta`.
fn unwrap_angle(angle_q30: i32, theta: f64) -> f64 {
    let mut a = unq(angle_q30);
    while a - theta > 2.0 {
        a -= 4.0;
    }
    while a - theta < -2.0 {
        a += 4.0;
    }
    a
}

#[test]
fn tables_match_f64() {
    for i in 0..24u32 {
        let want = (2f64).powi(-(i as i32)).atan();
        let got = unq(pure::cordic_angle(i));
        assert!(
            (got - want).abs() <= 0.51 / S,
            "angle[{i}]: got {got} want {want}"
        );
    }
    // Range constant is the table sum.
    let sum: i32 = (0..24).map(pure::cordic_angle).sum();
    assert_eq!(sum, CORDIC_RANGE_Q30);
    assert!((unq(CORDIC_RANGE_Q30) - 1.7432865).abs() < 1e-6);
    assert_eq!(CORDIC_MAX_ITERS, 24);

    let mut k = 1.0f64;
    for iters in 1..=24u32 {
        k *= (1.0 + (2f64).powi(-2 * (iters as i32 - 1))).sqrt();
        let want = 1.0 / k;
        let got = unq(pure::cordic_gain_inv_q30(iters));
        assert!(
            (got - want).abs() <= 0.51 / S,
            "gain_inv[{iters}]: got {got} want {want}"
        );
    }
    let pi_wrapped = unq(pure::cordic_pi_wrapped_q30());
    assert!((pi_wrapped - (std::f64::consts::PI - 4.0)).abs() <= 0.51 / S);
}

#[test]
fn step_matches_formula() {
    let mut rng = Lcg(0xc0d1c);
    for _ in 0..2000 {
        let x = q30(rng.range(-0.6, 0.6));
        let y = q30(rng.range(-0.6, 0.6));
        let z = q30(rng.range(-1.7, 1.7));
        let i = (rng.next() % 24) as u32;
        for vector in [false, true] {
            let (x2, y2, z2) = pure::cordic_step(x, y, z, i, vector);
            let sigma_pos = if vector { y < 0 } else { z >= 0 };
            let ang = pure::cordic_angle(i);
            // Wrapping: z +/- ang can leave Q2.30 range for
            // a single isolated step (in a full run z is
            // driven toward zero and stays in range).
            let want = if sigma_pos {
                (x - (y >> i), y + (x >> i), z.wrapping_sub(ang))
            } else {
                (x + (y >> i), y - (x >> i), z.wrapping_add(ang))
            };
            assert_eq!((x2, y2, z2), want, "i={i} vector={vector}");
        }
    }
}

#[test]
fn gain_comp_matches_i128_floor() {
    let mut rng = Lcg(0x9a17);
    for iters in [1u32, 2, 7, 16, 20, 24] {
        let inv = pure::cordic_gain_inv_q30(iters) as i128;
        let mut cases: Vec<i32> = vec![0, 1, -1, i32::MAX / 2, -i32::MAX / 2, 1 << 30, -(1 << 30)];
        for _ in 0..200 {
            cases.push((rng.next() % (1 << 31)) as i32 - (1 << 30));
        }
        for v in cases {
            let want = ((v as i128 * inv) >> 30) as i32;
            assert_eq!(
                pure::cordic_gain_comp(v, iters),
                want,
                "v={v} iters={iters}"
            );
        }
    }
}

/// Asserted component-error bounds by iteration count
/// (measured maxima are about half these; see module docs).
fn err_bound(iters: u32) -> f64 {
    match iters {
        16 => 2f64.powi(-14),
        20 => 2f64.powi(-18),
        24 => 2f64.powi(-21),
        _ => unreachable!(),
    }
}

#[test]
fn rotate_unit_and_sincos_vs_f64() {
    for iters in [16u32, 20, 24] {
        let bound = err_bound(iters);
        let mut max_err = 0.0f64;
        let mut max_res = 0i32;
        for k in 0..=2000 {
            let theta = -1.74 + 3.48 * k as f64 / 2000.0;
            let z = q30(theta);
            let (x, y, zres) = pure::cordic_rotate_compensated(1 << 30, 0, z, iters);
            let err = (unq(x) - theta.cos())
                .abs()
                .max((unq(y) - theta.sin()).abs());
            max_err = max_err.max(err);
            max_res = max_res.max(zres.abs());
            assert!(err < bound, "iters={iters} theta={theta} err={err:e}");
            // Residual bounded by the last table angle plus
            // accumulated table/shift rounding.
            assert!(
                zres.abs() <= pure::cordic_angle(iters - 1) + 64,
                "iters={iters} theta={theta} zres={zres}"
            );
            let (c, s) = pure::cordic_sincos(z, iters);
            assert_eq!((c, s), (x, y));
        }
        println!("rotate unit iters={iters}: max_err={max_err:e} max|zres|={max_res} ulp");
    }
}

#[test]
fn rotate_general_vs_f64() {
    let mut rng = Lcg(0x807a7e);
    for iters in [16u32, 20, 24] {
        let bound = err_bound(iters) * 2.0;
        let mut max_err = 0.0f64;
        for _ in 0..3000 {
            // Magnitude <= 0.95 at Q1.30 scale: inside the
            // headroom contract with margin.
            let r = rng.range(0.0, 0.95);
            let phi = rng.range(-std::f64::consts::PI, std::f64::consts::PI);
            let theta = rng.range(-1.74, 1.74);
            let x = q30(r * phi.cos());
            let y = q30(r * phi.sin());
            let (x2, y2, _) = pure::cordic_rotate_compensated(x, y, q30(theta), iters);
            let want_x = r * (phi + theta).cos();
            let want_y = r * (phi + theta).sin();
            let err = (unq(x2) - want_x).abs().max((unq(y2) - want_y).abs());
            max_err = max_err.max(err);
            assert!(err < bound, "iters={iters} err={err:e}");
        }
        println!("rotate general iters={iters}: max_err={max_err:e}");
    }
}

#[test]
fn raw_gain_relation() {
    // Raw magnitude is K(iters) times the input magnitude;
    // compensated magnitude equals it. Both to rounding.
    let mut rng = Lcg(0x6a17);
    for iters in [1u32, 4, 12, 20, 24] {
        let mut k = 1.0f64;
        for i in 0..iters {
            k *= (1.0 + (2f64).powi(-2 * i as i32)).sqrt();
        }
        for _ in 0..500 {
            let r = rng.range(0.1, 0.7);
            let phi = rng.range(-3.0, 3.0);
            let theta = rng.range(-1.7, 1.7);
            let x = q30(r * phi.cos());
            let y = q30(r * phi.sin());
            let (rx, ry, _) = pure::cordic_rotate(x, y, q30(theta), iters);
            let raw_mag = (unq(rx).powi(2) + unq(ry).powi(2)).sqrt();
            let tol = r * (2f64).powi(-(iters as i32) + 2) + 1e-6;
            assert!(
                (raw_mag - k * r).abs() < tol,
                "iters={iters} raw_mag={raw_mag} k*r={}",
                k * r
            );
            let (cx, cy, _) = pure::cordic_rotate_compensated(x, y, q30(theta), iters);
            let comp_mag = (unq(cx).powi(2) + unq(cy).powi(2)).sqrt();
            assert!(
                (comp_mag - r).abs() < tol,
                "iters={iters} comp_mag={comp_mag} r={r}"
            );
        }
    }
}

#[test]
fn vector_vs_f64_all_quadrants() {
    let mut rng = Lcg(0x9ec70);
    for iters in [16u32, 20, 24] {
        let ang_bound = err_bound(iters) * 2.0;
        let mut max_mag_err = 0.0f64;
        let mut max_ang_err = 0.0f64;
        let mut max_yres = 0.0f64;
        for _ in 0..4000 {
            let r = rng.range(0.01, 1.0);
            let theta = rng.range(-std::f64::consts::PI, std::f64::consts::PI);
            let x = q30(r * theta.cos());
            let y = q30(r * theta.sin());
            let (mag, angle, yres) = pure::cordic_vector(x, y, iters);
            let mag_err = (unq(mag) - r).abs();
            let ang_err = (unwrap_angle(angle, theta) - theta).abs();
            max_mag_err = max_mag_err.max(mag_err);
            max_ang_err = max_ang_err.max(ang_err);
            max_yres = max_yres.max(unq(yres).abs());
            assert!(mag_err < 1e-6, "iters={iters} mag_err={mag_err:e}");
            assert!(
                ang_err < ang_bound,
                "iters={iters} theta={theta} ang_err={ang_err:e}"
            );
            assert!(
                unq(yres).abs() < 2f64.powi(-14),
                "iters={iters} yres={yres}"
            );
        }
        println!(
            "vector iters={iters}: max_mag_err={max_mag_err:e} \
             max_ang_err={max_ang_err:e} max|yres|={max_yres:e}"
        );
    }
}

#[test]
fn directed_corners() {
    let iters = 20;
    // Zero vector: magnitude 0 (angle meaningless).
    let (mag, _, yres) = pure::cordic_vector(0, 0, iters);
    assert_eq!(mag, 0);
    assert_eq!(yres, 0);
    // Axes.
    let (mag, angle, _) = pure::cordic_vector(1 << 30, 0, iters);
    assert!((unq(mag) - 1.0).abs() < 1e-6);
    assert!(unq(angle).abs() < err_bound(iters) * 2.0);
    let (mag, angle, _) = pure::cordic_vector(0, 1 << 30, iters);
    assert!((unq(mag) - 1.0).abs() < 1e-6);
    assert!((unq(angle) - std::f64::consts::FRAC_PI_2).abs() < err_bound(iters) * 2.0);
    let (mag, angle, _) = pure::cordic_vector(0, -(1 << 30), iters);
    assert!((unq(mag) - 1.0).abs() < 1e-6);
    assert!((unq(angle) + std::f64::consts::FRAC_PI_2).abs() < err_bound(iters) * 2.0);
    // Negative x axis: true angle pi, returned wrapped
    // pi - 4 (modulo-4 convention).
    let (mag, angle, _) = pure::cordic_vector(-(1 << 30), 0, iters);
    assert!((unq(mag) - 1.0).abs() < 1e-6);
    assert!(
        (unq(angle) - (std::f64::consts::PI - 4.0)).abs() < err_bound(iters) * 2.0,
        "angle={}",
        unq(angle)
    );
    // Just below the negative x axis: true angle near -pi,
    // returned near 4 - pi.
    let y = q30(-0.001);
    let (_, angle, _) = pure::cordic_vector(-(1 << 30), y, iters);
    let theta = (y as f64).atan2(-((1u64 << 30) as f64));
    assert!((unwrap_angle(angle, theta) - theta).abs() < err_bound(iters) * 2.0);
    assert!(
        unq(angle) > 0.8,
        "expected wrapped positive, got {}",
        unq(angle)
    );

    // Rotation by zero is the identity up to rounding.
    let (x, y, zres) = pure::cordic_rotate_compensated(1 << 30, 0, 0, iters);
    assert!((unq(x) - 1.0).abs() < err_bound(iters));
    assert!(unq(y).abs() < err_bound(iters));
    assert!(zres.abs() <= pure::cordic_angle(iters - 1) + 64);
    // Range edge converges; beyond range leaves a residual
    // of the correct sign (clamped rotation).
    let (_, _, zres) = pure::cordic_rotate(1 << 30, 0, CORDIC_RANGE_Q30, 24);
    assert!(zres.abs() <= pure::cordic_angle(23) + 64, "zres={zres}");
    let (_, _, zres) = pure::cordic_rotate(1 << 30, 0, q30(1.9), 24);
    assert!(
        zres > q30(0.1),
        "beyond-range residual must stay positive: {zres}"
    );
    let (_, _, zres) = pure::cordic_rotate(1 << 30, 0, q30(-1.9), 24);
    assert!(
        zres < q30(-0.1),
        "beyond-range residual must stay negative: {zres}"
    );

    // iters = 1 directed: one pseudo-rotation by 45
    // degrees, gain sqrt(2) compensated away.
    let (x, y, z) = pure::cordic_rotate(1 << 30, 0, q30(0.5), 1);
    assert_eq!((x, y), (1 << 30, 1 << 30));
    assert_eq!(z, q30(0.5) - pure::cordic_angle(0));
    let (x, y, _) = pure::cordic_rotate_compensated(1 << 30, 0, q30(0.5), 1);
    assert!((unq(x) - std::f64::consts::FRAC_1_SQRT_2).abs() < 1e-6);
    assert!((unq(y) - std::f64::consts::FRAC_1_SQRT_2).abs() < 1e-6);

    // Headroom edge: magnitude i32::MAX / 2 (the documented
    // safe bound) rotates without wrapping.
    let big = i32::MAX / 2;
    let (x, y, _) = pure::cordic_rotate_compensated(big, 0, q30(0.7), 24);
    let scale = big as f64;
    assert!((x as f64 / scale - 0.7f64.cos()).abs() < 1e-5);
    assert!((y as f64 / scale - 0.7f64.sin()).abs() < 1e-5);
    let (mag, angle, _) = pure::cordic_vector(big / 2, big / 2, 24);
    assert!((mag as f64 / scale - std::f64::consts::FRAC_1_SQRT_2).abs() < 1e-5);
    assert!((unq(angle) - std::f64::consts::FRAC_PI_4).abs() < 1e-5);

    // Pre-rotation helper directed cases.
    assert_eq!(pure::cordic_vector_init(5, -7), (5, -7, 0));
    assert_eq!(
        pure::cordic_vector_init(-5, 7),
        (5, -7, pure::cordic_pi_wrapped_q30())
    );
    assert_eq!(
        pure::cordic_vector_init(-5, -7),
        (5, 7, -pure::cordic_pi_wrapped_q30())
    );
    assert_eq!(
        pure::cordic_vector_init(-5, 0),
        (5, 0, pure::cordic_pi_wrapped_q30())
    );
}

// ---- components ----

fn expected(req: CordicReq, iters: u32) -> (i32, i32, i32) {
    match req.mode {
        CordicMode::Rotate => pure::cordic_rotate_compensated(req.x, req.y, req.z, iters),
        CordicMode::Vector => {
            let (mag, angle, yres) = pure::cordic_vector(req.x, req.y, iters);
            (mag, yres, angle)
        }
    }
}

fn random_req(rng: &mut Lcg) -> CordicReq {
    let r = rng.range(0.0, 0.9);
    let phi = rng.range(-std::f64::consts::PI, std::f64::consts::PI);
    let mode = if rng.next() % 2 == 0 {
        CordicMode::Rotate
    } else {
        CordicMode::Vector
    };
    CordicReq {
        x: q30(r * phi.cos()),
        y: q30(r * phi.sin()),
        z: q30(rng.range(-1.74, 1.74)),
        mode,
    }
}

struct IterH<const ITERS: usize> {
    sim: Sim,
    issue: Caller<CordicReq, ()>,
    busy: Caller<(), bool>,
    valid: Caller<(), bool>,
    out_x: Caller<(), i32>,
    out_y: Caller<(), i32>,
    out_z: Caller<(), i32>,
}

impl<const ITERS: usize> IterH<ITERS> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(CordicIterCL::<ITERS>::construct());
        let mut h = IterH {
            sim,
            issue: Caller::unbound(),
            busy: Caller::unbound(),
            valid: Caller::unbound(),
            out_x: Caller::unbound(),
            out_y: Caller::unbound(),
            out_z: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, CordicIterCL::issue_ref());
        bind(&mut h.busy, &dut, CordicIterCL::busy_ref());
        bind(&mut h.valid, &dut, CordicIterCL::valid_ref());
        bind(&mut h.out_x, &dut, CordicIterCL::out_x_ref());
        bind(&mut h.out_y, &dut, CordicIterCL::out_y_ref());
        bind(&mut h.out_z, &dut, CordicIterCL::out_z_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.busy);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.out_x);
        h.sim.declare_external(&h.out_y);
        h.sim.declare_external(&h.out_z);
        h.sim.elaborate().expect("elaborate");
        h
    }

    /// One cycle: observe (busy, valid, outs), then
    /// optionally attempt an issue; returns whether the
    /// issue was accepted.
    fn cycle(&mut self, req: Option<CordicReq>) -> ((bool, bool, (i32, i32, i32)), bool) {
        let (busy, valid, ox, oy, oz, issue) = (
            &mut self.busy,
            &mut self.valid,
            &mut self.out_x,
            &mut self.out_y,
            &mut self.out_z,
            &mut self.issue,
        );
        let mut obs = None;
        let mut accepted = false;
        self.sim.tick_with(|| {
            obs = Some((
                busy.try_call(()).unwrap(),
                valid.try_call(()).unwrap(),
                (
                    ox.try_call(()).unwrap(),
                    oy.try_call(()).unwrap(),
                    oz.try_call(()).unwrap(),
                ),
            ));
            if let Some(r) = req {
                accepted = issue.try_call(r).is_some();
            }
        });
        (obs.unwrap(), accepted)
    }
}

#[test]
fn iter_cl_latency_busy_back_to_back_hold() {
    const ITERS: usize = 20;
    for seed in [None, Some(7), Some(99)] {
        let mut h = IterH::<ITERS>::new(seed);
        let mut rng = Lcg(0x17e2);
        // Idle at reset.
        let ((busy, valid, _), _) = h.cycle(None);
        assert!(!busy && !valid);
        let mut last_out: Option<(i32, i32, i32)> = None;
        for round in 0..12 {
            let req = random_req(&mut rng);
            let want = expected(req, ITERS as u32);
            // Issue cycle: not busy, accepted; a second issue
            // in the same cycle is not ready (checked via a
            // raw tick on round 0 only, to keep the helper
            // simple).
            let ((busy, valid, outs), accepted) = h.cycle(Some(req));
            assert!(accepted, "round {round}: issue not accepted");
            assert!(!busy, "round {round}: busy in issue cycle");
            if round == 0 {
                assert!(!valid);
            } else {
                // Back-to-back: this issue lands in the
                // previous result's valid cycle.
                assert!(valid, "round {round}: expected valid in issue cycle");
                assert_eq!(outs, last_out.unwrap());
            }
            // Busy cycles: busy high, valid low, issue
            // attempts rejected, outputs hold the previous
            // result.
            for c in 1..ITERS {
                let attempt = if c == ITERS / 2 { Some(req) } else { None };
                let ((busy, valid, outs), accepted) = h.cycle(attempt);
                assert!(busy, "round {round} cycle +{c}: not busy");
                assert!(!valid, "round {round} cycle +{c}: valid early");
                assert!(
                    !accepted,
                    "round {round} cycle +{c}: issue while busy accepted"
                );
                if let Some(prev) = last_out {
                    assert_eq!(outs, prev, "outputs must hold while computing");
                }
            }
            // The next cycle is the valid cycle; it is also
            // the next round's issue cycle, except after the
            // last round where we observe it directly. So
            // peek by issuing nothing only on the last round.
            if round == 11 {
                let ((busy, valid, outs), _) = h.cycle(None);
                assert!(!busy && valid, "final valid cycle");
                assert_eq!(outs, want);
                last_out = Some(want);
                // Hold across idle cycles; valid pulses once.
                for _ in 0..3 {
                    let ((busy, valid, outs), _) = h.cycle(None);
                    assert!(!busy && !valid);
                    assert_eq!(outs, want, "outputs must hold while idle");
                }
            } else {
                last_out = Some(want);
            }
        }
    }
}

#[test]
fn iter_cl_small_iters_and_double_issue() {
    // ITERS = 1: valid the cycle after issue, never busy.
    let mut h = IterH::<1>::new(None);
    let mut rng = Lcg(0x1);
    let mut pending: Option<(i32, i32, i32)> = None;
    for _ in 0..50 {
        let req = random_req(&mut rng);
        let ((busy, valid, outs), accepted) = h.cycle(Some(req));
        assert!(accepted && !busy);
        match pending {
            Some(want) => {
                assert!(valid);
                assert_eq!(outs, want);
            }
            None => assert!(!valid),
        }
        pending = Some(expected(req, 1));
    }
    let ((busy, valid, outs), _) = h.cycle(None);
    assert!(!busy && valid);
    assert_eq!(outs, pending.unwrap());

    // Double issue in one cycle: second is not ready.
    let mut h = IterH::<24>::new(None);
    let req = CordicReq {
        x: 1 << 30,
        y: 0,
        z: q30(0.3),
        mode: CordicMode::Rotate,
    };
    let (issue, valid) = (&mut h.issue, &mut h.valid);
    let mut first = false;
    let mut second = true;
    h.sim.tick_with(|| {
        first = issue.try_call(req).is_some();
        second = issue.try_call(req).is_some();
        let _ = valid.try_call(());
    });
    assert!(
        first && !second,
        "second same-cycle issue must not be ready"
    );
    for c in 1..24 {
        let ((busy, valid, _), _) = h.cycle(None);
        assert!(busy && !valid, "cycle +{c}");
    }
    let ((busy, valid, outs), _) = h.cycle(None);
    assert!(!busy && valid);
    assert_eq!(outs, expected(req, 24));
}

struct PipeH<const ITERS: usize> {
    sim: Sim,
    issue: Caller<CordicReq, ()>,
    valid: Caller<(), bool>,
    out_x: Caller<(), i32>,
    out_y: Caller<(), i32>,
    out_z: Caller<(), i32>,
}

impl<const ITERS: usize> PipeH<ITERS> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(CordicPipeCL::<ITERS>::construct());
        let mut h = PipeH {
            sim,
            issue: Caller::unbound(),
            valid: Caller::unbound(),
            out_x: Caller::unbound(),
            out_y: Caller::unbound(),
            out_z: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, CordicPipeCL::issue_ref());
        bind(&mut h.valid, &dut, CordicPipeCL::valid_ref());
        bind(&mut h.out_x, &dut, CordicPipeCL::out_x_ref());
        bind(&mut h.out_y, &dut, CordicPipeCL::out_y_ref());
        bind(&mut h.out_z, &dut, CordicPipeCL::out_z_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.out_x);
        h.sim.declare_external(&h.out_y);
        h.sim.declare_external(&h.out_z);
        h.sim.elaborate().expect("elaborate");
        h
    }

    fn cycle(&mut self, req: Option<CordicReq>) -> ((bool, (i32, i32, i32)), bool) {
        let (valid, ox, oy, oz, issue) = (
            &mut self.valid,
            &mut self.out_x,
            &mut self.out_y,
            &mut self.out_z,
            &mut self.issue,
        );
        let mut obs = None;
        let mut accepted = false;
        self.sim.tick_with(|| {
            obs = Some((
                valid.try_call(()).unwrap(),
                (
                    ox.try_call(()).unwrap(),
                    oy.try_call(()).unwrap(),
                    oz.try_call(()).unwrap(),
                ),
            ));
            if let Some(r) = req {
                accepted = issue.try_call(r).is_some();
            }
        });
        (obs.unwrap(), accepted)
    }
}

fn pipe_stream<const ITERS: usize>(seed: Option<u64>, n: usize) {
    let mut h = PipeH::<ITERS>::new(seed);
    let mut rng = Lcg(0x919e + ITERS as u64);
    // Expected results by due cycle.
    let mut due: Vec<Option<(i32, i32, i32)>> = Vec::new();
    let total = n + ITERS + 2;
    for cycle in 0..total {
        // Issue on most cycles, with periodic bubbles.
        let req = if cycle < n && cycle % 7 != 3 {
            Some(random_req(&mut rng))
        } else {
            None
        };
        if let Some(r) = req {
            let d = cycle + ITERS;
            if due.len() <= d {
                due.resize(d + 1, None);
            }
            due[d] = Some(expected(r, ITERS as u32));
        }
        let ((valid, outs), accepted) = h.cycle(req);
        if req.is_some() {
            assert!(accepted, "cycle {cycle}: pipe issue not ready");
        }
        match due.get(cycle).copied().flatten() {
            Some(want) => {
                assert!(valid, "cycle {cycle}: valid low, result due");
                assert_eq!(outs, want, "cycle {cycle}: pipe result != pure");
            }
            None => assert!(!valid, "cycle {cycle}: valid high, nothing due"),
        }
    }
}

#[test]
fn pipe_cl_latency_throughput_bubbles() {
    for seed in [None, Some(7), Some(99)] {
        pipe_stream::<20>(seed, 300);
    }
    pipe_stream::<1>(None, 100);
    pipe_stream::<24>(None, 200);
    pipe_stream::<2>(Some(3), 100);
}

#[test]
fn pipe_cl_double_issue_not_ready() {
    let mut h = PipeH::<20>::new(None);
    let req = CordicReq {
        x: -(1 << 29),
        y: 1 << 29,
        z: 0,
        mode: CordicMode::Vector,
    };
    let (issue, valid) = (&mut h.issue, &mut h.valid);
    let mut first = false;
    let mut second = true;
    h.sim.tick_with(|| {
        first = issue.try_call(req).is_some();
        second = issue.try_call(req).is_some();
        let _ = valid.try_call(());
    });
    assert!(
        first && !second,
        "second same-cycle issue must not be ready"
    );
    for c in 1..20 {
        let ((valid, _), _) = h.cycle(None);
        assert!(!valid, "cycle +{c}: valid early");
    }
    let ((valid, outs), _) = h.cycle(None);
    assert!(valid);
    assert_eq!(outs, expected(req, 20));
    let ((valid, _), _) = h.cycle(None);
    assert!(!valid, "valid must pulse for one cycle per result");
}
