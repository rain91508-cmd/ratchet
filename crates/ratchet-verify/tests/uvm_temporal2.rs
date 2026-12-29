//! Captured-data temporal assertions
//! (`ratchet_verify::temporal::spawn_assert_captured*`): SVA
//! `disable iff (rst) (req, addr = req_addr) |-> ##[min:max]
//! rsp && rsp_addr == addr`, sampled by closures over cycle
//! tables. Main starts at cycle 1 (reset tick first), as in
//! `feature_coverage::temporal_*`.

use std::cell::RefCell;
use std::rc::Rc;

use ratchet::Sim;
use ratchet_verify::prelude::*;
use ratchet_verify::temporal::{
    spawn_assert_captured, spawn_assert_captured_disable_if, CapturedCheck,
};

fn empty_sim() -> Sim {
    let mut sim = Sim::new();
    sim.elaborate().expect("empty sim elaborates");
    sim
}

struct FnComponent<F: FnMut(&Ctx)> {
    f: Option<F>,
}

impl<F: FnMut(&Ctx)> Component for FnComponent<F> {
    fn run(&mut self, ctx: &Ctx) {
        if let Some(mut f) = self.f.take() {
            f(ctx);
        }
    }
}

fn run_with(name: &str, comp: impl Component + 'static) -> TestResult {
    let mut sim = empty_sim();
    run_test(
        name,
        &mut sim,
        comp,
        RunConfig {
            timeout_cycles: 1000,
            ..Default::default()
        },
    )
}

/// Keep the test alive for `cycles` cycles: the assertion holds
/// no objection while idle, so stimulus (here, this keeper) must
/// span the antecedent, as in a real testbench.
fn keep_alive(ctx: &Ctx, cycles: u64) {
    let ctx = ctx.clone();
    ctx.clone().spawn("keeper", async move {
        let _guard = ctx.raise_objection("keeper");
        ctx.wait_cycles(cycles).await;
    });
}

/// Response-address table: `Some(addr)` on response cycles.
fn rsp_at(table: &[(u64, u64)], cycle: u64) -> Option<u64> {
    table.iter().find(|(c, _)| *c == cycle).map(|(_, a)| *a)
}

#[test]
fn captured_pass_req_addr_echoes_on_rsp() {
    // req addr 0x100 at cycle 2, rsp addr 0x100 at cycle 4,
    // window ##[1:3] (earliest 3, expiry 5).
    let checked = Rc::new(RefCell::new(Vec::new()));
    let log = checked.clone();
    let result = run_with(
        "captured_pass",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                keep_alive(ctx, 10);
                let log = log.clone();
                spawn_assert_captured(
                    ctx,
                    "req_rsp_addr",
                    1..=3,
                    |c| (c == 2).then_some(0x100u64),
                    move |c, captured: &u64| {
                        log.borrow_mut().push((c, *captured));
                        match rsp_at(&[(4, 0x100)], c) {
                            Some(a) if a == *captured => CapturedCheck::Pass,
                            Some(a) => CapturedCheck::fail(format!(
                                "rsp addr {a:#x} != captured {captured:#x}"
                            )),
                            None => CapturedCheck::Pending,
                        }
                    },
                );
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(result.errors, 0);
    // Not vacuous: sampled in-window at 3 (pending) and 4 (pass),
    // never before the window opens.
    assert_eq!(*checked.borrow(), vec![(3, 0x100), (4, 0x100)]);
}

#[test]
fn captured_fail_wrong_data_names_capture_and_window() {
    // req 0x100 at cycle 2, rsp 0x104 at cycle 3 (single
    // outstanding, so any rsp is this req's: definitive Fail).
    let result = run_with(
        "captured_fail",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                keep_alive(ctx, 10);
                spawn_assert_captured(
                    ctx,
                    "req_rsp_addr",
                    1..=3,
                    |c| (c == 2).then_some(0x100u64),
                    |c, captured: &u64| match rsp_at(&[(3, 0x104)], c) {
                        Some(a) if a == *captured => CapturedCheck::Pass,
                        Some(a) => CapturedCheck::fail(format!(
                            "rsp addr {a:#x} != captured {captured:#x}"
                        )),
                        None => CapturedCheck::Pending,
                    },
                );
            }),
        },
    );
    assert!(!result.passed, "{}", result.report);
    // Retired on Fail: exactly one error, not one per cycle.
    assert_eq!(result.errors, 1, "{}", result.report);
    for needle in [
        "req_rsp_addr",
        "captured 256 at cycle 2",
        "failed at cycle 3",
        "window [1,3]",
        "expiry cycle 5",
        "rsp addr 0x104 != captured 0x100",
    ] {
        assert!(
            result.report.contains(needle),
            "{needle:?} in {}",
            result.report
        );
    }
}

#[test]
fn captured_timeout_expiry_names_capture_and_expiry() {
    // req 0x200 at cycle 2, no rsp, window ##[1:2] (expiry 4).
    // Keeper drops at cycle 3; the outstanding capture's own
    // objection must keep the test alive until expiry.
    let result = run_with(
        "captured_timeout",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                keep_alive(ctx, 2);
                spawn_assert_captured(
                    ctx,
                    "req_rsp_addr",
                    1..=2,
                    |c| (c == 2).then_some(0x200u64),
                    |c, captured: &u64| match rsp_at(&[], c) {
                        Some(a) if a == *captured => CapturedCheck::Pass,
                        Some(a) => CapturedCheck::fail(format!("rsp addr {a:#x}")),
                        None => CapturedCheck::Pending,
                    },
                );
            }),
        },
    );
    assert!(!result.passed, "{}", result.report);
    assert_eq!(result.errors, 1, "{}", result.report);
    assert!(result.cycles >= 4, "cycles {}", result.cycles);
    for needle in [
        "req_rsp_addr",
        "captured 512 at cycle 2",
        "expired at cycle 4",
        "window [1,2]",
        "expiry cycle 4",
    ] {
        assert!(
            result.report.contains(needle),
            "{needle:?} in {}",
            result.report
        );
    }
}

#[test]
fn captured_overlapping_antecedents_tracked_independently() {
    // Three reqs outstanding at once (cycles 2,3,4); rsps echo
    // in order at 5,6,7. A rsp for another capture is Pending
    // for this one, not Fail.
    let passed = Rc::new(RefCell::new(Vec::new()));
    let log = passed.clone();
    let result = run_with(
        "captured_overlap",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                keep_alive(ctx, 12);
                let log = log.clone();
                spawn_assert_captured(
                    ctx,
                    "req_rsp_addr",
                    1..=4,
                    |c| match c {
                        2 => Some(0x10u64),
                        3 => Some(0x20),
                        4 => Some(0x30),
                        _ => None,
                    },
                    move |c, captured: &u64| match rsp_at(&[(5, 0x10), (6, 0x20), (7, 0x30)], c) {
                        Some(a) if a == *captured => {
                            log.borrow_mut().push(*captured);
                            CapturedCheck::Pass
                        }
                        _ => CapturedCheck::Pending,
                    },
                );
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(result.errors, 0);
    assert_eq!(*passed.borrow(), vec![0x10, 0x20, 0x30]);
}

#[test]
fn captured_overlapping_one_expires_others_pass() {
    // Same overlap, but the middle rsp (0x20) never arrives:
    // only that capture expires (cycle 3 + 4 = 7); the other two
    // still pass, in capture order.
    let passed = Rc::new(RefCell::new(Vec::new()));
    let log = passed.clone();
    let result = run_with(
        "captured_overlap_expiry",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                keep_alive(ctx, 12);
                let log = log.clone();
                spawn_assert_captured(
                    ctx,
                    "req_rsp_addr",
                    1..=4,
                    |c| match c {
                        2 => Some(0x10u64),
                        3 => Some(0x20),
                        4 => Some(0x30),
                        _ => None,
                    },
                    move |c, captured: &u64| match rsp_at(&[(5, 0x10), (7, 0x30)], c) {
                        Some(a) if a == *captured => {
                            log.borrow_mut().push(*captured);
                            CapturedCheck::Pass
                        }
                        _ => CapturedCheck::Pending,
                    },
                );
            }),
        },
    );
    assert!(!result.passed, "{}", result.report);
    assert_eq!(result.errors, 1, "{}", result.report);
    assert_eq!(*passed.borrow(), vec![0x10, 0x30]);
    for needle in [
        "captured 32 at cycle 3",
        "expired at cycle 7",
        "expiry cycle 7",
    ] {
        assert!(
            result.report.contains(needle),
            "{needle:?} in {}",
            result.report
        );
    }
}

#[test]
fn captured_disable_suppresses_and_rearms() {
    // Reset (disable) at cycles 3..=4 aborts the cycle-2 capture
    // (no rsp ever comes for it) and ignores a cycle-3 req.
    // After reset, a cycle-6 req echoes at cycle 8 and passes.
    let checked = Rc::new(RefCell::new(Vec::new()));
    let log = checked.clone();
    let result = run_with(
        "captured_disable",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                keep_alive(ctx, 12);
                let log = log.clone();
                spawn_assert_captured_disable_if(
                    ctx,
                    "req_rsp_addr",
                    1..=3,
                    |c| (3..=4).contains(&c),
                    |c| match c {
                        2 => Some(0x100u64),
                        3 => Some(0x200), // during reset: not sampled
                        6 => Some(0x300),
                        _ => None,
                    },
                    move |c, captured: &u64| {
                        log.borrow_mut().push((c, *captured));
                        match rsp_at(&[(8, 0x300)], c) {
                            Some(a) if a == *captured => CapturedCheck::Pass,
                            Some(a) => CapturedCheck::fail(format!(
                                "rsp addr {a:#x} != captured {captured:#x}"
                            )),
                            None => CapturedCheck::Pending,
                        }
                    },
                );
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(result.errors, 0);
    // Only the post-reset capture was ever checked (pending at 7,
    // pass at 8); the aborted/ignored captures never reached the
    // consequent.
    assert_eq!(*checked.borrow(), vec![(7, 0x300), (8, 0x300)]);
}

#[test]
fn captured_early_response_before_min_does_not_satisfy() {
    // Window ##[2:4]: rsp pulse at cycle 3 is one cycle after
    // the cycle-2 req, before the window opens at 4, so it does
    // not satisfy; with no later rsp the capture expires at 6.
    let result = run_with(
        "captured_early_rsp",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                keep_alive(ctx, 12);
                spawn_assert_captured(
                    ctx,
                    "req_rsp_addr",
                    2..=4,
                    |c| (c == 2).then_some(0x100u64),
                    |c, captured: &u64| match rsp_at(&[(3, 0x100)], c) {
                        Some(a) if a == *captured => CapturedCheck::Pass,
                        Some(a) => CapturedCheck::fail(format!("rsp addr {a:#x}")),
                        None => CapturedCheck::Pending,
                    },
                );
            }),
        },
    );
    assert!(!result.passed, "{}", result.report);
    assert_eq!(result.errors, 1, "{}", result.report);
    for needle in [
        "captured 256 at cycle 2",
        "expired at cycle 6",
        "window [2,4]",
    ] {
        assert!(
            result.report.contains(needle),
            "{needle:?} in {}",
            result.report
        );
    }
}

#[test]
fn captured_invalid_window_is_an_error_not_a_spawn() {
    let result = run_with(
        "captured_invalid_window",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                keep_alive(ctx, 4);
                spawn_assert_captured(
                    ctx,
                    "bad_window",
                    3..=1,
                    |c| (c == 2).then_some(0x100u64),
                    |_, _: &u64| CapturedCheck::Pending,
                );
            }),
        },
    );
    assert!(!result.passed, "{}", result.report);
    assert_eq!(result.errors, 1, "{}", result.report);
    assert!(
        result.report.contains("bad_window")
            && result.report.contains("invalid captured-data window [3,1]"),
        "{}",
        result.report
    );
}
