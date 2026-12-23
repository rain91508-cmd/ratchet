//! Worked-example acceptance tests (MVP spec §10–§11, §14).
#![cfg(feature = "example")]

use ratchet_verify::example::{run_arbiter_queue, run_arbiter_queue_sabotage, Sabotage};
use ratchet_verify::Knobs;

fn knobs(pairs: &[(&str, &str)]) -> Knobs {
    let mut k = Knobs::new();
    for (name, value) in pairs {
        k.set(name, ratchet_verify::KnobValue::parse(value));
    }
    k
}

#[test]
fn example_passes_across_seeds_and_policies() {
    for seed in [1u64, 2, 42, 12345] {
        for policy in ["rr", "fixed"] {
            let result = run_arbiter_queue(seed, knobs(&[("policy", policy)]));
            assert!(
                result.passed,
                "seed {seed} policy {policy}:\n{}",
                result.report
            );
            assert_eq!(result.errors, 0);
        }
    }
}

#[test]
fn example_is_deterministic_per_seed() {
    let a = run_arbiter_queue(42, Knobs::new());
    let b = run_arbiter_queue(42, Knobs::new());
    assert_eq!(a.report, b.report);
    assert_eq!(a.cycles, b.cycles);
    let c = run_arbiter_queue(43, Knobs::new());
    assert_ne!(
        a.cycles, c.cycles,
        "different seed should change stimulus timing"
    );
}

#[test]
fn example_knob_variations() {
    let result = run_arbiter_queue(
        7,
        knobs(&[("items_per_source", "25"), ("backpressure_pct", "80")]),
    );
    assert!(result.passed, "{}", result.report);
    // High backpressure fills the queue: full occupancy bin hits.
    assert!(
        result.report.contains("queue_occ: 3/3"),
        "expected full occupancy coverage:\n{}",
        result.report
    );
}

/// Mutation check (verification of the verification): dropping one
/// observed item must fail the scoreboard, not pass silently.
#[test]
fn mutation_dropped_item_fails() {
    let result = run_arbiter_queue_sabotage(42, Knobs::new(), Sabotage::DropFirstActual);
    assert!(
        !result.passed,
        "sabotaged run must fail:\n{}",
        result.report
    );
    assert!(result.report.contains("never arrived"), "{}", result.report);
}

#[test]
fn unread_cli_knob_is_an_error() {
    let mut k = Knobs::new();
    k.parse_cli(&["--knob".to_string(), "bogus_knob=1".to_string()])
        .unwrap();
    let result = run_arbiter_queue(1, k);
    assert!(!result.passed);
    assert!(result.report.contains("bogus_knob"), "{}", result.report);
}

#[test]
fn ral_demo_example_passes() {
    for seed in [1u64, 42] {
        let result = ratchet_verify::example::run_ral_example(seed);
        assert!(result.passed, "seed {seed}: {}", result.report);
        assert!(
            result.report.contains("ral backdoor check clean"),
            "{}",
            result.report
        );
    }
}

#[test]
fn codec_uvm_example_port_passes() {
    for seed in [1u64, 42] {
        let result = ratchet_verify::example::run_codec_example(seed);
        assert!(result.passed, "seed {seed}: {}", result.report);
        assert!(
            result.report.contains("alignment acquired"),
            "{}",
            result.report
        );
    }
}

#[test]
fn ubus_uvm_example_port_passes() {
    for seed in [1u64, 42] {
        let result = ratchet_verify::example::run_ubus_example(seed);
        assert!(result.passed, "seed {seed}: {}", result.report);
        assert!(result.report.contains("reads checked"), "{}", result.report);
    }
}

#[test]
fn tinyalu_reg_pyuvm_example_port_passes() {
    for seed in [1u64, 42] {
        let result = ratchet_verify::example::run_tinyalu_example(seed);
        assert!(result.passed, "seed {seed}: {}", result.report);
    }
}

#[test]
fn vertical_reuse_uvm_example_port_passes() {
    let result = ratchet_verify::example::run_vertical_example(1);
    assert!(result.passed, "{}", result.report);
}

#[test]
fn opentitan_uart_subset_port_passes() {
    for seed in [1u64, 42] {
        let result = ratchet_verify::example::run_uart_example(seed);
        assert!(result.passed, "seed {seed}: {}", result.report);
        assert!(
            result.report.contains("interrupt pin asserted"),
            "{}",
            result.report
        );
    }
}

#[cfg(feature = "crg")]
#[test]
fn ubus_and_uart_crg_stimulus_ports_pass() {
    if !ratchet_formal::solver_gate("ubus_uart_crg") {
        return;
    }
    for seed in [1u64, 42] {
        let result = ratchet_verify::example::run_ubus_example_crg(seed);
        assert!(result.passed, "ubus crg seed {seed}: {}", result.report);
        assert!(result.report.contains("reads checked"), "{}", result.report);
        let result = ratchet_verify::example::run_uart_example_crg(seed);
        assert!(result.passed, "uart crg seed {seed}: {}", result.report);
        assert!(
            result.report.contains("interrupt pin asserted"),
            "{}",
            result.report
        );
    }
}
