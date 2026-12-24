//! Ported UVM scenarios (MVP spec §11).
//!
//! Accellera's `uvm-core` ships no test suite in-repo and
//! `accellera-official/uvm-tests` is an empty placeholder (checked
//! 2026-12-22), so scenarios are ported from pyuvm's test suite
//! (Apache-2.0, organized by IEEE 1800.2 section) and the UVM 1.2
//! kit's `examples/simple`. Only in-scope features are ported:
//! factory/config_db/RAL/callback scenarios are skipped per grill
//! G2/G6. Each test names its source; assertions are translated,
//! code is not copied.

use std::cell::RefCell;
use std::rc::Rc;

use ratchet::Sim;
use ratchet_verify::prelude::*;
use ratchet_verify::tlm::AnalysisPort;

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

// Source: pyuvm tests/pytests/test_uvm_objection.py
//   test_count_tracks_raises_and_drops,
//   test_count_spans_multiple_components,
//   test_raise_drop_same_slot_is_balanced
// (UVM 1.2 examples/simple/objections is the same scenario in SV.)
// Our form is RAII guards: unmatched/extra drop is unrepresentable.
#[test]
fn objection_count_tracks_raises_and_drops() {
    let observed = Rc::new(RefCell::new(Vec::new()));
    let obs = observed.clone();
    let result = run_with(
        "objections",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let obs = obs.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("worker", async move {
                    let _g1 = ctx.raise_objection("first");
                    obs.borrow_mut().push(ctx.objection_count());
                    {
                        let _g2 = ctx.raise_objection("second");
                        obs.borrow_mut().push(ctx.objection_count());
                    }
                    obs.borrow_mut().push(ctx.objection_count());
                    ctx.next_cycle().await;
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*observed.borrow(), vec![1, 2, 1]);
    // Test ended after the guard dropped, not at timeout.
    assert!(result.cycles < 100, "cycles {}", result.cycles);
}

// Source: pyuvm tests/pytests/test_uvm_phasing.py
//   test_topdown_phases, test_bottomup_phases
#[test]
fn phasing_order_topdown_build_bottomup_connect_check() {
    let log = Rc::new(RefCell::new(Vec::new()));
    struct Node {
        name: &'static str,
        log: Rc<RefCell<Vec<String>>>,
        child: Option<Box<Node>>,
    }
    impl Component for Node {
        fn build(&mut self, _ctx: &Ctx, children: &mut Children) {
            self.log.borrow_mut().push(format!("build {}", self.name));
            if let Some(child) = self.child.take() {
                children.add(child.name, *child);
            }
        }
        fn connect(&mut self, _ctx: &Ctx) {
            self.log.borrow_mut().push(format!("connect {}", self.name));
        }
        fn check(&mut self, _ctx: &Ctx) {
            self.log.borrow_mut().push(format!("check {}", self.name));
        }
    }
    let leaf = Node {
        name: "leaf",
        log: log.clone(),
        child: None,
    };
    let mid = Node {
        name: "mid",
        log: log.clone(),
        child: Some(Box::new(leaf)),
    };
    let root = Node {
        name: "root",
        log: log.clone(),
        child: Some(Box::new(mid)),
    };
    let result = run_with("phasing", root);
    assert!(result.passed, "{}", result.report);
    assert_eq!(
        *log.borrow(),
        vec![
            "build root",
            "build mid",
            "build leaf", // top-down
            "connect leaf",
            "connect mid",
            "connect root", // bottom-up
            "check leaf",
            "check mid",
            "check root",
        ]
    );
}

// Source: pyuvm tests/pytests/test_uvm_seq_item_port.py
//   test_try_next_item_returns_success_and_available_sequence_item,
//   test_try_next_item_returns_failure_tuple_when_sequence_queue_is_empty,
//   test_try_next_item_raises_error_if_called_twice_without_item_done
#[test]
fn seq_item_port_try_next_item_rules() {
    let seqr = Sequencer::<u64>::new("seqr");
    let port = seqr.port();
    // Empty queue: failure, not a block.
    assert!(port.try_next_item().unwrap().is_none());

    let result = run_with(
        "seq_item_port",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                ctx.start_sequence(
                    "seq",
                    seq_fn(|mut sctx| async move {
                        sctx.finish_item(11);
                        sctx.finish_item(22);
                    }),
                    seqr.clone(),
                );
                let port = port.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("driver", async move {
                    let _guard = ctx.raise_objection("driving");
                    let item = port.get_next_item().await;
                    assert_eq!(item.req, 11);
                    // Second pull without item_done is an error.
                    assert!(port.try_next_item().is_err());
                    port.item_done(item.id, item.req);
                    let item = port.get_next_item().await;
                    assert_eq!(item.req, 22);
                    port.item_done(item.id, item.req);
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

// Source: pyuvm tests/cocotb_tests/t14_15_sequences and
// t12_tlm (sequence -> sequencer -> driver rendezvous with
// response; analysis broadcast to multiple subscribers).
#[test]
fn sequence_driver_response_and_analysis_broadcast() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let responses = Rc::new(RefCell::new(Vec::new()));
    let (recv, resp) = (received.clone(), responses.clone());
    let result = run_with(
        "seq_rsp",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64, u64>::new("seqr");
                let analysis = AnalysisPort::<u64>::new();
                let recv2 = recv.clone();
                analysis.subscribe(move |v: &u64| recv2.borrow_mut().push(*v));
                let recv3 = recv.clone();
                analysis.subscribe(move |v: &u64| recv3.borrow_mut().push(*v * 100));

                let resp2 = resp.clone();
                ctx.start_sequence(
                    "seq",
                    seq_fn(move |mut sctx| async move {
                        for v in [1u64, 2, 3] {
                            let id = sctx.finish_item(v);
                            let rsp = sctx.get_response(id).await;
                            resp2.borrow_mut().push(rsp);
                        }
                    }),
                    seqr.clone(),
                );
                let port = seqr.port();
                let ctx = ctx.clone();
                ctx.clone().spawn("driver", async move {
                    let _guard = ctx.raise_objection("driving");
                    for _ in 0..3 {
                        let item = port.get_next_item().await;
                        analysis.write(&item.req);
                        port.item_done(item.id, item.req + 1000);
                    }
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    // Both subscribers saw every item, in registration order.
    assert_eq!(*received.borrow(), vec![1, 100, 2, 200, 3, 300]);
    assert_eq!(*responses.borrow(), vec![1001, 1002, 1003]);
}

// Source: pyuvm tests/cocotb_tests/queue (UVM queue put/get
// blocking) and t09_phasing/run_phase (run ends on objection drop).
#[test]
fn tlm_fifo_bounded_blocks_until_space() {
    let done_at = Rc::new(RefCell::new(0u64));
    let done = done_at.clone();
    let result = run_with(
        "fifo",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let fifo = TlmFifo::<u64>::bounded("fifo", 2);
                let f1 = fifo.clone();
                let ctx1 = ctx.clone();
                ctx.spawn("producer", async move {
                    let _guard = ctx1.raise_objection("producing");
                    for v in 0..5u64 {
                        ctx1.labeled("fifo put", f1.put(v)).await;
                    }
                });
                let done = done.clone();
                let ctx2 = ctx.clone();
                ctx.spawn("consumer", async move {
                    let _guard = ctx2.raise_objection("consuming");
                    let mut got = Vec::new();
                    while got.len() < 5 {
                        // Slow consumer: one item every 3 cycles.
                        ctx2.wait_cycles(3).await;
                        got.push(ctx2.labeled("fifo get", fifo.get()).await);
                    }
                    assert_eq!(got, vec![0, 1, 2, 3, 4]);
                    *done.borrow_mut() = ctx2.cycle();
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(*done_at.borrow() >= 12, "consumer pacing respected");
}

// Source: pyuvm tests/pytests/test_uvm_reporting.py (severity
// counting) — errors fail the test, verbosity filters info.
#[test]
fn reporting_severity_and_verbosity() {
    let result = run_with(
        "reporting",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                ctx.info("visible info");
                ctx.info_v(5, "hidden info");
                ctx.warning("a warning");
                ctx.error("an error");
            }),
        },
    );
    assert!(!result.passed);
    assert_eq!(result.errors, 1);
    assert_eq!(result.warnings, 1);
    assert!(result.report.contains("visible info"));
    assert!(!result.report.contains("hidden info"));
}

// Executor deadlock discipline (MVP spec §3): a task waiting
// forever under an objection times out with a named report.
#[test]
fn deadlock_report_names_task_wait_and_objection() {
    let mut sim = empty_sim();
    let result = run_test(
        "deadlock",
        &mut sim,
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let fifo = TlmFifo::<u64>::new("never_filled");
                let ctx = ctx.clone();
                ctx.clone().spawn("stuck_consumer", async move {
                    let _guard = ctx.raise_objection("waiting forever");
                    let _ = ctx.labeled("fifo get never_filled", fifo.get()).await;
                });
            }),
        },
        RunConfig {
            timeout_cycles: 50,
            ..Default::default()
        },
    );
    assert!(!result.passed);
    let deadlock = result.deadlock.expect("deadlock report present");
    assert!(deadlock.contains("stuck_consumer"), "{deadlock}");
    assert!(deadlock.contains("never_filled"), "{deadlock}");
    assert!(deadlock.contains("waiting forever"), "{deadlock}");
}
