//! Comparator / mask / epoch / timeout / cross-port scoreboard
//! tests (`ratchet_verify::scoreboard` additive cluster).

use std::cell::Cell;
use std::rc::Rc;

use ratchet::Sim;
use ratchet_verify::prelude::*;
use ratchet_verify::scoreboard::{
    field_mask_compare, mask_compare, mask_mismatch, CmpScoreboard, FieldMask, MultiPortScoreboard,
    PortOrdering,
};

fn run_with(name: &str, comp: impl Component + 'static) -> TestResult {
    let mut sim = Sim::new();
    sim.elaborate().expect("empty sim elaborates");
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

fn run_fn(name: &str, f: impl FnMut(&Ctx) + 'static) -> TestResult {
    run_with(name, FnComponent { f: Some(f) })
}

// ---------- custom comparator ----------

/// Deliberately no `PartialEq`: only the comparator can judge it.
#[derive(Debug)]
struct Sample {
    tag: u32,
    value: f64,
}

#[test]
fn custom_comparator_without_partialeq_approx_match() {
    let calls = Rc::new(Cell::new(0u32));
    let calls2 = calls.clone();
    let result = run_fn("cmp_approx", move |ctx: &Ctx| {
        let calls = calls2.clone();
        let mut board = CmpScoreboard::<Sample>::new("samples", move |exp, act| {
            calls.set(calls.get() + 1);
            if exp.tag != act.tag {
                return Err(format!("tag: expected {}, got {}", exp.tag, act.tag));
            }
            if (exp.value - act.value).abs() > 0.01 {
                return Err(format!(
                    "value: expected {}, got {} (tolerance 0.01)",
                    exp.value, act.value
                ));
            }
            Ok(())
        });
        board.write_expected(
            ctx,
            Sample {
                tag: 1,
                value: 1.000,
            },
        );
        board.write_actual(
            ctx,
            Sample {
                tag: 1,
                value: 1.005,
            },
        );
        // Actual-first buffering, as in the base scoreboard.
        board.write_actual(ctx, Sample { tag: 2, value: 2.5 });
        board.write_expected(
            ctx,
            Sample {
                tag: 2,
                value: 2.495,
            },
        );
        assert_eq!(board.matched(), 2);
        assert_eq!(board.mismatched(), 0);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
    // The stateful (FnMut) comparator really ran, once per pair.
    assert_eq!(calls.get(), 2);
}

#[test]
fn custom_comparator_failure_reason_is_named() {
    let result = run_fn("cmp_bad", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<Sample>::new("samples", |exp, act| {
            if exp.tag != act.tag {
                Err(format!("tag: expected {}, got {}", exp.tag, act.tag))
            } else {
                Ok(())
            }
        });
        board.write_expected(ctx, Sample { tag: 7, value: 0.0 });
        board.write_actual(ctx, Sample { tag: 9, value: 0.0 });
        assert_eq!(board.mismatched(), 1);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result.report.contains("mismatch at pair #1"),
        "{}",
        result.report
    );
    assert!(
        result.report.contains("tag: expected 7, got 9"),
        "{}",
        result.report
    );
}

#[test]
fn eq_convenience_board_still_supports_epoch_and_timeout() {
    let result = run_fn("cmp_eq", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("eq").with_timeout_cycles(10);
        board.write_expected(ctx, 42);
        board.write_actual(ctx, 42);
        assert_eq!(board.matched(), 1);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

// ---------- field mask ----------

#[test]
fn mask_helpers_name_differing_bits() {
    // Bits outside the mask are don't-care.
    assert_eq!(mask_mismatch(0b1010, 0b1111, 0b1010), None);
    assert_eq!(mask_mismatch(0b1010, 0b1000, 0b1010), Some(0b0010));
    assert!(mask_compare(0xff, 0x0f, 0x0f).is_ok());
    let err = mask_compare(0b1010, 0b1000, 0b1111).unwrap_err();
    assert!(err.contains("differing bits 0x2"), "{err}");
    assert!(err.contains("bit positions [1]"), "{err}");
}

#[test]
fn masked_board_ignores_masked_out_bits_and_fails_on_masked() {
    let result = run_fn("masked", |ctx: &Ctx| {
        // Compare low byte only; high byte is don't-care.
        let mut board = CmpScoreboard::<u64>::masked("masked", 0xff);
        board.write_expected(ctx, 0xab12);
        board.write_actual(ctx, 0xcd12);
        assert_eq!(board.matched(), 1);
        board.write_expected(ctx, 0x0012);
        board.write_actual(ctx, 0x0013);
        assert_eq!(board.mismatched(), 1);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result.report.contains("masked mismatch"),
        "{}",
        result.report
    );
    assert!(
        result.report.contains("differing bits 0x1"),
        "{}",
        result.report
    );
}

#[test]
fn field_mask_names_mismatching_field_only() {
    let fields = vec![
        FieldMask::bits("op", 3, 0),
        FieldMask::bits("addr", 15, 4),
        FieldMask::new("valid", 1 << 16),
    ];
    // Differ only in unfielded bit 20: don't-care.
    assert!(field_mask_compare(0x1234, 0x1234 | (1 << 20), &fields).is_ok());
    let err = field_mask_compare(0x1_2345, 0x1_2355, &fields).unwrap_err();
    assert!(err.contains("field addr"), "{err}");
    assert!(!err.contains("field op"), "{err}");
    assert!(!err.contains("field valid"), "{err}");

    let result = run_fn("field_masked", move |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::field_masked("fields", fields.clone());
        board.write_expected(ctx, 0x1_2345);
        board.write_actual(ctx, 0x1_2345 | (1 << 20)); // don't-care bit
        assert_eq!(board.matched(), 1);
        board.write_expected(ctx, 0x1_2345);
        board.write_actual(ctx, 0x0_2345); // valid dropped
        assert_eq!(board.mismatched(), 1);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result.report.contains("field valid: expected 0x1, got 0x0"),
        "{}",
        result.report
    );
}

// ---------- epoch ----------

#[test]
fn epoch_flush_drops_stale_with_count_then_new_epoch_matches() {
    let result = run_fn("epoch_flush", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb");
        board.write_expected(ctx, 1);
        board.write_expected(ctx, 2);
        let report = board.flush_epoch(ctx);
        assert_eq!(report.flushed_epoch, 0);
        assert_eq!(report.new_epoch, 1);
        assert_eq!(report.dropped_expected, 2);
        assert_eq!(report.dropped_actual, 0);
        assert_eq!(board.epoch(), 1);
        assert_eq!(board.pending_expected(), 0);
        // Post-reset traffic checks normally.
        board.write_expected(ctx, 3);
        board.write_actual(ctx, 3);
        assert_eq!(board.matched(), 1);
        // Pending actuals flush too (reset alias).
        board.write_actual(ctx, 99);
        let report = board.reset_epoch(ctx);
        assert_eq!(report.dropped_actual, 1);
        assert_eq!(board.epoch(), 2);
        board.check(ctx);
    });
    // A flush is a counted reset, not an error.
    assert!(result.passed, "{}", result.report);
    assert!(
        result
            .report
            .contains("epoch flush 0 -> 1: dropped 2 stale expected, 0 stale actual"),
        "{}",
        result.report
    );
}

#[test]
fn cross_epoch_pair_is_named_and_stale_side_dropped() {
    let result = run_fn("cross_epoch", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb");
        board.advance_epoch(); // now epoch 1
                               // Lagging producer still tags epoch 0; fresh actual is epoch 1.
        board.write_expected_in_epoch(ctx, 0, 10);
        board.write_actual(ctx, 20);
        assert_eq!(board.cross_epoch(), 1);
        assert_eq!(board.stale_dropped(), 1);
        // The fresh actual was kept and matches its own expected.
        assert_eq!(board.pending_actual(), 1);
        board.write_expected(ctx, 20);
        assert_eq!(board.matched(), 1);
        // Reverse direction: stale actual vs fresh expected.
        board.write_actual_in_epoch(ctx, 0, 30);
        board.write_expected(ctx, 40);
        assert_eq!(board.cross_epoch(), 2);
        assert_eq!(board.pending_expected(), 1);
        board.write_actual(ctx, 40);
        assert_eq!(board.matched(), 2);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result.report.contains(
            "cross-epoch mismatch: expected item 10 tagged epoch 0, \
             actual item 20 tagged epoch 1"
        ),
        "{}",
        result.report
    );
    assert!(
        result.report.contains("dropping stale actual item"),
        "{}",
        result.report
    );
}

#[test]
fn flush_stale_keeps_current_epoch_entries() {
    let result = run_fn("flush_stale", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb");
        board.write_expected(ctx, 1); // epoch 0
        board.advance_epoch();
        board.write_expected(ctx, 2); // epoch 1
        let report = board.flush_stale(ctx);
        assert_eq!(report.dropped_expected, 1);
        assert_eq!(report.dropped_actual, 0);
        assert_eq!(board.pending_expected(), 1);
        board.write_actual(ctx, 2);
        assert_eq!(board.matched(), 1);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
    assert!(
        result.report.contains("flush stale (epoch < 1)"),
        "{}",
        result.report
    );
}

// ---------- timeout ----------

#[test]
fn timeout_expires_expected_missing_with_age() {
    let result = run_fn("timeout", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb").with_timeout_cycles(5);
        board.write_expected(ctx, 77);
        assert_eq!(board.tick(ctx, 4), 0, "age 4 < timeout 5: still alive");
        assert_eq!(board.pending_expected(), 1);
        assert_eq!(board.tick(ctx, 1), 1, "age 5 reaches timeout: expires");
        assert_eq!(board.expired(), 1);
        assert_eq!(board.pending_expected(), 0);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result.report.contains(
            "timeout: expected item 77 missing after age 5 cycles \
             (timeout 5 cycles"
        ),
        "{}",
        result.report
    );
}

#[test]
fn timeout_actual_before_deadline_matches_and_never_expires() {
    let result = run_fn("timeout_ok", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb").with_timeout_cycles(5);
        board.write_expected(ctx, 1);
        assert_eq!(board.tick(ctx, 4), 0);
        board.write_actual(ctx, 1);
        assert_eq!(board.matched(), 1);
        assert_eq!(board.tick(ctx, 100), 0);
        assert_eq!(board.expired(), 0);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

#[test]
fn timeout_advance_to_absolute_cycle_and_check_expires() {
    let result = run_fn("timeout_advance", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb");
        board.set_timeout_cycles(Some(3));
        board.write_expected(ctx, 5);
        board.write_expected(ctx, 6);
        let start = board.now();
        assert_eq!(board.advance_to(ctx, start + 2), 0);
        assert_eq!(board.now(), start + 2);
        // check() evaluates expiry at the current board clock after
        // a further advance: both entries expire, named by age.
        assert_eq!(board.advance_to(ctx, start + 10), 2);
        assert_eq!(board.expired(), 2);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result
            .report
            .contains("expected item 5 missing after age 10 cycles"),
        "{}",
        result.report
    );
    assert!(
        result
            .report
            .contains("expected item 6 missing after age 10 cycles"),
        "{}",
        result.report
    );
}

#[test]
fn no_timeout_configured_never_expires() {
    let result = run_fn("no_timeout", |ctx: &Ctx| {
        let mut board = CmpScoreboard::<u64>::eq("sb");
        board.write_expected(ctx, 1);
        assert_eq!(board.tick(ctx, 10_000), 0);
        board.write_actual(ctx, 1);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

// ---------- cross-port ordering ----------

#[derive(Clone, Debug, PartialEq)]
enum Port {
    Cpu,
    Dma,
}

#[test]
fn global_order_across_ports_passes_in_sequence() {
    let result = run_fn("global_ok", |ctx: &Ctx| {
        let mut board = MultiPortScoreboard::<Port, u64>::global_eq("xport");
        assert_eq!(board.ordering(), PortOrdering::Global);
        board.write_expected(ctx, Port::Cpu, 1);
        board.write_expected(ctx, Port::Dma, 2);
        board.write_expected(ctx, Port::Cpu, 3);
        board.write_actual(ctx, Port::Cpu, 1);
        board.write_actual(ctx, Port::Dma, 2);
        board.write_actual(ctx, Port::Cpu, 3);
        assert_eq!(board.matched(), 3);
        assert_eq!(board.out_of_order(), 0);
        assert_eq!(board.pending(), (0, 0));
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

#[test]
fn global_order_out_of_order_actual_is_named_and_dropped() {
    let result = run_fn("global_ooo", |ctx: &Ctx| {
        let mut board = MultiPortScoreboard::<Port, u64>::global_eq("xport");
        board.write_expected(ctx, Port::Cpu, 1);
        board.write_expected(ctx, Port::Dma, 2);
        // Dma actual arrives ahead of its global turn.
        board.write_actual(ctx, Port::Dma, 2);
        assert_eq!(board.out_of_order(), 1);
        assert_eq!(board.matched(), 0);
        // Head of sequence still matches when it arrives; the
        // dropped Dma item is then missing at check.
        board.write_actual(ctx, Port::Cpu, 1);
        assert_eq!(board.matched(), 1);
        assert_eq!(board.pending_on_port(&Port::Dma), (1, 0));
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result.report.contains(
            "cross-port out-of-order: expected head is port Cpu item 1, \
             got actual from port Dma item 2"
        ),
        "{}",
        result.report
    );
    assert!(result.report.contains("unmatched"), "{}", result.report);
}

#[test]
fn global_order_right_port_wrong_item_is_mismatch_not_reorder() {
    let result = run_fn("global_mismatch", |ctx: &Ctx| {
        let mut board = MultiPortScoreboard::<Port, u64>::new_global("xport", |exp, act| {
            if exp == act {
                Ok(())
            } else {
                Err(format!("payload: expected {exp}, got {act}"))
            }
        });
        board.write_expected(ctx, Port::Dma, 10);
        board.write_actual(ctx, Port::Dma, 11);
        assert_eq!(board.mismatched(), 1);
        assert_eq!(board.out_of_order(), 0);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result
            .report
            .contains("mismatch on port Dma: expected 10, got 11: payload: expected 10, got 11"),
        "{}",
        result.report
    );
}

#[test]
fn per_port_order_free_across_ports_in_order_within() {
    let result = run_fn("per_port_ok", |ctx: &Ctx| {
        let mut board = MultiPortScoreboard::<Port, u64>::per_port_eq("xport");
        assert_eq!(board.ordering(), PortOrdering::PerPort);
        board.write_expected(ctx, Port::Cpu, 1);
        board.write_expected(ctx, Port::Cpu, 2);
        board.write_expected(ctx, Port::Dma, 10);
        board.write_expected(ctx, Port::Dma, 20);
        // Whole Dma stream first: free across ports.
        board.write_actual(ctx, Port::Dma, 10);
        board.write_actual(ctx, Port::Dma, 20);
        board.write_actual(ctx, Port::Cpu, 1);
        board.write_actual(ctx, Port::Cpu, 2);
        assert_eq!(board.matched(), 4);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

#[test]
fn per_port_wrong_order_within_port_fails_named() {
    let result = run_fn("per_port_bad", |ctx: &Ctx| {
        let mut board = MultiPortScoreboard::<Port, u64>::new_per_port("xport", |exp, act| {
            if exp == act {
                Ok(())
            } else {
                Err(format!("seq: expected {exp}, got {act}"))
            }
        });
        board.write_expected(ctx, Port::Cpu, 1);
        board.write_expected(ctx, Port::Cpu, 2);
        board.write_actual(ctx, Port::Cpu, 2); // swapped within port
        board.write_actual(ctx, Port::Cpu, 1);
        assert_eq!(board.mismatched(), 2);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result
            .report
            .contains("mismatch on port Cpu: expected 1, got 2"),
        "{}",
        result.report
    );
}
