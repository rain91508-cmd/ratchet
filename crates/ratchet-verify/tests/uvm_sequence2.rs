//! Sequence kill + weighted arbitration (tlm.rs).
//!
//! Kill: `Ctx::start_sequence_killable` returns a `SeqHandle`;
//! `kill()` withdraws queued items / arb requests and releases
//! the grab/lock synchronously, and the body is dropped at its
//! next poll, releasing its objection.
//! Weighted: `Sequencer::set_arb_mode_weighted(seed)` grants
//! queued items by weighted-random choice among requesting
//! sequences (per-sequence weights), deterministically per seed.

use std::cell::RefCell;
use std::rc::Rc;

use ratchet::Sim;
use ratchet_verify::prelude::*;
use ratchet_verify::tlm::{SeqArbMode, SeqHandle, SeqOptions, SeqStatus};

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

/// Driver task: pull items forever (no objection; cancelled at
/// end of test), recording each at grant time, optionally taking
/// a cycle per item before `item_done`.
fn spawn_driver(ctx: &Ctx, port: SeqItemPort<u64>, received: Rc<RefCell<Vec<u64>>>, delay: bool) {
    let ctx = ctx.clone();
    ctx.clone().spawn("driver", async move {
        loop {
            let item = port.get_next_item().await;
            received.borrow_mut().push(item.req);
            if delay {
                ctx.next_cycle().await;
            }
            port.item_done_echo(&item);
        }
    });
}

#[test]
fn kill_mid_sequence_stops_items_and_releases_objection() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let log = Rc::new(RefCell::new(Vec::new()));
    let (recv, lg) = (received.clone(), log.clone());
    let result = run_with(
        "kill_mid",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                spawn_driver(ctx, seqr.port(), recv.clone(), true);
                let handle = ctx.start_sequence_killable(
                    "victim",
                    seq_fn(|mut sctx| async move {
                        for i in 0..100u64 {
                            let id = sctx.finish_item(i);
                            let _ = sctx.get_response(id).await;
                        }
                    }),
                    seqr.clone(),
                );
                let lg = lg.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("killer", async move {
                    let _guard = ctx.raise_objection("killer");
                    ctx.wait_cycles(6).await;
                    lg.borrow_mut().push(format!("kill={}", handle.kill()));
                    lg.borrow_mut()
                        .push(format!("status={}", handle.status().name()));
                    let final_status = handle.wait_done().await;
                    lg.borrow_mut()
                        .push(format!("final={}", final_status.name()));
                    // Victim's objection is gone; only the killer's
                    // remains, so the test can end.
                    lg.borrow_mut()
                        .push(format!("objections={}", ctx.objection_count()));
                    lg.borrow_mut()
                        .push(format!("kill_again={}", handle.kill()));
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(result.cycles < 100, "cycles {}", result.cycles);
    let recv = received.borrow();
    assert!(!recv.is_empty() && recv.len() < 100, "received {recv:?}");
    // A strict prefix: items in order, nothing after the kill.
    assert_eq!(*recv, (0..recv.len() as u64).collect::<Vec<_>>());
    assert_eq!(
        *log.borrow(),
        vec![
            "kill=true",
            "status=kill-requested",
            "final=killed",
            "objections=1",
            "kill_again=false",
        ]
    );
}

#[test]
fn kill_releases_arb_lock_to_waiter() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let waiter_done = Rc::new(RefCell::new(false));
    let (recv, wd) = (received.clone(), waiter_done.clone());
    let result = run_with(
        "kill_lock",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                spawn_driver(ctx, seqr.port(), recv.clone(), true);
                let handle = ctx.start_sequence_killable(
                    "victim",
                    seq_fn(|mut sctx| async move {
                        let _guard = sctx.grab().await;
                        for i in 0..100u64 {
                            let id = sctx.finish_item(10 + i);
                            let _ = sctx.get_response(id).await;
                        }
                    }),
                    seqr.clone(),
                );
                let wd = wd.clone();
                ctx.start_sequence(
                    "waiter",
                    seq_fn(move |mut sctx| async move {
                        let _guard = sctx.lock().await;
                        let id = sctx.finish_item(999);
                        let _ = sctx.get_response(id).await;
                        *wd.borrow_mut() = true;
                    }),
                    seqr.clone(),
                );
                let ctx = ctx.clone();
                ctx.clone().spawn("killer", async move {
                    let _guard = ctx.raise_objection("killer");
                    ctx.wait_cycles(4).await;
                    assert!(handle.kill());
                    assert_eq!(handle.wait_done().await, SeqStatus::Killed);
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(*waiter_done.borrow(), "waiter never got the lock");
    let recv = received.borrow();
    assert_eq!(recv.last(), Some(&999), "received {recv:?}");
    assert!(recv.len() < 50, "victim kept sending: {recv:?}");
}

#[test]
fn kill_queued_not_granted_withdraws_item() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let log = Rc::new(RefCell::new(Vec::new()));
    let (recv, lg) = (received.clone(), log.clone());
    let result = run_with(
        "kill_queued",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                spawn_driver(ctx, seqr.port(), recv.clone(), true);
                // Holder grabs the sequencer, so the victim's item
                // stays queued (never granted) until the grab drops.
                ctx.start_sequence(
                    "holder",
                    seq_fn(|mut sctx| async move {
                        let guard = sctx.grab().await;
                        sctx.finish_item(1);
                        sctx.ctx.wait_cycles(10).await;
                        drop(guard);
                        let id = sctx.finish_item(2);
                        let _ = sctx.get_response(id).await;
                    }),
                    seqr.clone(),
                );
                let handle = ctx.start_sequence_killable(
                    "victim",
                    seq_fn(|mut sctx| async move {
                        let id = sctx.finish_item(777);
                        let _ = sctx.get_response(id).await;
                    }),
                    seqr.clone(),
                );
                let lg = lg.clone();
                let seqr2 = seqr.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("killer", async move {
                    let _guard = ctx.raise_objection("killer");
                    ctx.wait_cycles(3).await;
                    lg.borrow_mut()
                        .push(format!("queued_before={}", seqr2.queued()));
                    assert!(handle.kill());
                    lg.borrow_mut()
                        .push(format!("queued_after={}", seqr2.queued()));
                    assert_eq!(handle.wait_done().await, SeqStatus::Killed);
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    // 777 was withdrawn before grant; the driver only ever saw
    // the holder's items, in order.
    assert_eq!(*received.borrow(), vec![1, 2]);
    assert_eq!(*log.borrow(), vec!["queued_before=1", "queued_after=0"]);
}

#[test]
fn self_kill_suppresses_further_items() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let slot: Rc<RefCell<Option<SeqHandle<u64>>>> = Rc::new(RefCell::new(None));
    let (recv, slot2) = (received.clone(), slot.clone());
    let result = run_with(
        "self_kill",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                spawn_driver(ctx, seqr.port(), recv.clone(), false);
                let slot3 = slot2.clone();
                let handle = ctx.start_sequence_killable(
                    "victim",
                    seq_fn(move |mut sctx| async move {
                        let id = sctx.finish_item(1);
                        let _ = sctx.get_response(id).await;
                        let me = slot3.borrow().clone().expect("handle stored");
                        assert!(me.kill());
                        assert!(sctx.kill_requested());
                        // Suppressed: sentinel id, nothing queued.
                        assert_eq!(sctx.finish_item(2), u64::MAX);
                        let _ = sctx.get_response(u64::MAX).await;
                    }),
                    seqr.clone(),
                );
                *slot2.borrow_mut() = Some(handle);
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*received.borrow(), vec![1]);
    let handle = slot.borrow().clone().expect("handle stored");
    assert_eq!(handle.status(), SeqStatus::Killed);
    assert!(!handle.kill());
}

#[test]
fn completed_sequence_status_and_kill_returns_false() {
    let slot: Rc<RefCell<Option<SeqHandle<u64>>>> = Rc::new(RefCell::new(None));
    let slot2 = slot.clone();
    let result = run_with(
        "completed",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                let received = Rc::new(RefCell::new(Vec::new()));
                spawn_driver(ctx, seqr.port(), received, false);
                let handle = ctx.start_sequence_killable(
                    "short",
                    seq_fn(|mut sctx| async move {
                        let id = sctx.finish_item(42);
                        let _ = sctx.get_response(id).await;
                    }),
                    seqr.clone(),
                );
                *slot2.borrow_mut() = Some(handle);
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let handle = slot.borrow().clone().expect("handle stored");
    assert_eq!(handle.status(), SeqStatus::Completed);
    assert_eq!(handle.status().name(), "completed");
    assert!(!handle.kill());
}

/// Two sequences queue 400 items each (A: 1000.., weight 3;
/// B: 2000.., weight 1); the driver grants exactly 400.
/// Returns the granted items in grant order.
fn weighted_grants(arb_seed: u64) -> Vec<u64> {
    let received = Rc::new(RefCell::new(Vec::new()));
    let recv = received.clone();
    let result = run_with(
        "weighted",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                seqr.set_arb_mode_weighted(arb_seed);
                assert_eq!(seqr.arb_mode(), SeqArbMode::Weighted);
                let port = seqr.port();
                let recv = recv.clone();
                let ctx2 = ctx.clone();
                ctx.spawn("driver", async move {
                    let _guard = ctx2.raise_objection("driver");
                    for _ in 0..400 {
                        let item = port.get_next_item().await;
                        recv.borrow_mut().push(item.req);
                        port.item_done_echo(&item);
                    }
                });
                for (name, base, weight) in [("a", 1000u64, 3u64), ("b", 2000, 1)] {
                    ctx.start_sequence_with(
                        name,
                        seq_fn(move |mut sctx| async move {
                            for i in 0..400u64 {
                                sctx.finish_item(base + i);
                            }
                        }),
                        seqr.clone(),
                        SeqOptions::weighted(weight),
                    );
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let grants = received.borrow().clone();
    grants
}

#[test]
fn weighted_arbitration_proportional_and_deterministic() {
    let grants = weighted_grants(0xC0FFEE);
    assert_eq!(grants.len(), 400);
    let a = grants.iter().filter(|r| **r < 2000).count();
    let b = 400 - a;
    // Expected 300/100; sd ~= 8.7, so this band is ~5 sigma.
    assert!((255..=345).contains(&a), "A granted {a}, B granted {b}");
    println!("weighted grants: A={a} B={b} of 400 (weights 3:1)");
    assert!(a > 2 * b, "A granted {a}, B granted {b}");
    // FIFO within each sequence.
    for base in [1000u64, 2000] {
        let mine: Vec<u64> = grants
            .iter()
            .copied()
            .filter(|r| *r >= base && *r < base + 400)
            .collect();
        assert_eq!(mine, (base..base + mine.len() as u64).collect::<Vec<_>>());
    }
    // Same seed: identical grant order. Different seed: different.
    assert_eq!(weighted_grants(0xC0FFEE), grants);
    assert_ne!(weighted_grants(0xBEEF), grants);
}

#[test]
fn weighted_zero_weight_loses_contention() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let recv = received.clone();
    let result = run_with(
        "weighted_zero",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                seqr.set_arb_mode_weighted(7);
                let port = seqr.port();
                let recv = recv.clone();
                let ctx2 = ctx.clone();
                ctx.spawn("driver", async move {
                    let _guard = ctx2.raise_objection("driver");
                    for _ in 0..50 {
                        let item = port.get_next_item().await;
                        recv.borrow_mut().push(item.req);
                        port.item_done_echo(&item);
                    }
                });
                for (name, base, weight) in [("zero", 1000u64, 0u64), ("one", 2000, 1)] {
                    ctx.start_sequence_with(
                        name,
                        seq_fn(move |mut sctx| async move {
                            assert_eq!(sctx.weight(), weight);
                            for i in 0..50u64 {
                                sctx.finish_item(base + i);
                            }
                        }),
                        seqr.clone(),
                        SeqOptions::weighted(weight),
                    );
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(
        received.borrow().iter().all(|r| *r >= 2000),
        "zero-weight sequence won contention: {:?}",
        received.borrow()
    );
}

#[test]
fn priority_mode_unchanged_by_default() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let recv = received.clone();
    let result = run_with(
        "priority_default",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                assert_eq!(seqr.arb_mode(), SeqArbMode::Priority);
                let port = seqr.port();
                let recv = recv.clone();
                let ctx2 = ctx.clone();
                ctx.spawn("driver", async move {
                    let _guard = ctx2.raise_objection("driver");
                    for _ in 0..10 {
                        let item = port.get_next_item().await;
                        recv.borrow_mut().push(item.req);
                        port.item_done_echo(&item);
                    }
                });
                // Low priority queues first; high priority still wins.
                for (name, base, prio) in [("low", 1000u64, -1i32), ("high", 2000, 5)] {
                    ctx.start_sequence(
                        name,
                        seq_fn(move |mut sctx| async move {
                            sctx.set_priority(prio);
                            for i in 0..50u64 {
                                sctx.finish_item(base + i);
                            }
                        }),
                        seqr.clone(),
                    );
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*received.borrow(), (2000..2010).collect::<Vec<_>>());
}
