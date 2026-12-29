//! TaggedScoreboard epoch/timeout + Ctx::send_one tests.

use std::cell::RefCell;
use std::future::Future;
use std::rc::Rc;

use ratchet::Sim;
use ratchet_verify::prelude::*;
use ratchet_verify::tlm::SendOneOptions;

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
    let mut sim = Sim::new();
    sim.elaborate().expect("empty sim elaborates");
    run_test(
        name,
        &mut sim,
        FnComponent { f: Some(f) },
        RunConfig {
            timeout_cycles: 1000,
            ..Default::default()
        },
    )
}

#[test]
fn tagged_flush_epoch_drops_all_keys_and_recovers() {
    let result = run_fn("tagged_flush", |ctx| {
        let mut board = TaggedScoreboard::<u64, u64>::new("mmu");
        // Fence kills queued expectations across tags.
        board.write_expected(ctx, 1, 10);
        board.write_expected(ctx, 2, 20);
        board.write_actual(ctx, 3, 30);
        let report = board.flush_epoch(ctx);
        assert_eq!(report.flushed_epoch, 0);
        assert_eq!(report.new_epoch, 1);
        assert_eq!(report.dropped_expected, 2);
        assert_eq!(report.dropped_actual, 1);
        assert_eq!(board.pending(), (0, 0));
        // Post-fence traffic matches normally, out of order.
        board.write_expected(ctx, 1, 11);
        board.write_expected(ctx, 2, 21);
        board.write_actual(ctx, 2, 21);
        board.write_actual(ctx, 1, 11);
        assert_eq!(board.matched(), 2);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

#[test]
fn tagged_cross_epoch_pair_named_stale_dropped() {
    let result = run_fn("tagged_xepoch", |ctx| {
        let mut board = TaggedScoreboard::<u64, u64>::new("mmu");
        board.write_expected(ctx, 1, 10); // epoch 0
        board.advance_epoch();
        board.write_actual(ctx, 1, 10); // epoch 1 meets stale expected
        assert_eq!(board.cross_epoch(), 1);
        assert_eq!(board.stale_dropped(), 1);
        // Newer actual kept: its epoch-1 expected still matches.
        board.write_expected(ctx, 1, 10);
        assert_eq!(board.matched(), 1);
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(result.report.contains("cross-epoch"), "{}", result.report);
    assert!(result.report.contains("key 1"), "{}", result.report);
}

#[test]
fn tagged_flush_stale_keeps_current_epoch() {
    let result = run_fn("tagged_stale", |ctx| {
        let mut board = TaggedScoreboard::<u64, u64>::new("mmu");
        board.write_expected(ctx, 1, 10);
        board.advance_epoch();
        board.write_expected(ctx, 2, 20);
        let report = board.flush_stale(ctx);
        assert_eq!(report.dropped_expected, 1);
        assert_eq!(report.new_epoch, 1);
        board.write_actual(ctx, 2, 20);
        assert_eq!(board.matched(), 1);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

#[test]
fn tagged_timeout_expires_silent_drop_with_key_and_age() {
    let result = run_fn("tagged_timeout", |ctx| {
        let mut board = TaggedScoreboard::<u64, u64>::new("mmu").with_timeout_cycles(5);
        board.write_expected(ctx, 7, 70);
        board.write_expected(ctx, 8, 80);
        board.write_actual(ctx, 8, 80);
        assert_eq!(board.tick(ctx, 4), 0);
        assert_eq!(board.tick(ctx, 1), 1);
        assert_eq!(board.expired(), 1);
        assert_eq!(board.pending(), (0, 0));
        board.check(ctx);
    });
    assert!(!result.passed);
    assert!(result.report.contains("timeout"), "{}", result.report);
    assert!(result.report.contains("key 7"), "{}", result.report);
    assert!(result.report.contains("age 5"), "{}", result.report);
}

#[test]
fn tagged_no_timeout_no_expiry() {
    let result = run_fn("tagged_notimeout", |ctx| {
        let mut board = TaggedScoreboard::<u64, u64>::new("mmu");
        board.write_expected(ctx, 1, 10);
        assert_eq!(board.advance_to(ctx, 10_000), 0);
        board.write_actual(ctx, 1, 10);
        board.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
}

fn spawn_driver(ctx: &Ctx, port: SeqItemPort<u64>, received: Rc<RefCell<Vec<u64>>>) {
    let ctx = ctx.clone();
    ctx.clone().spawn("driver", async move {
        loop {
            let item = port.get_next_item().await;
            received.borrow_mut().push(item.req);
            ctx.next_cycle().await;
            port.item_done(item.id, item.req + 1000);
        }
    });
}

#[test]
fn send_one_across_sequencers_while_sequence_runs() {
    let received_a = Rc::new(RefCell::new(Vec::new()));
    let received_b = Rc::new(RefCell::new(Vec::new()));
    let log = Rc::new(RefCell::new(Vec::new()));
    let (ra, rb, lg) = (received_a.clone(), received_b.clone(), log.clone());
    let result = run_fn("send_one", move |ctx| {
        let seqr_a = Sequencer::<u64>::new("a");
        let seqr_b = Sequencer::<u64>::new("b");
        spawn_driver(ctx, seqr_a.port(), ra.clone());
        spawn_driver(ctx, seqr_b.port(), rb.clone());
        // Background sequence on A.
        ctx.start_sequence(
            "bg",
            seq_fn(|mut sctx| async move {
                for i in 0..3u64 {
                    let id = sctx.finish_item(i);
                    let _ = sctx.get_response(id).await;
                }
            }),
            seqr_a.clone(),
        );
        // Virtual sequence on A pokes B via SeqCtx::send_one.
        let seqr_b2 = seqr_b.clone();
        let lg2 = lg.clone();
        ctx.start_sequence(
            "virt",
            seq_fn(move |sctx| async move {
                let rsp = sctx.send_one(&seqr_b2, 42).await;
                lg2.borrow_mut().push(rsp);
            }),
            seqr_a.clone(),
        );
        // Bare task pokes A via Ctx::send_one (own objection).
        let ctx2 = ctx.clone();
        let seqr_a2 = seqr_a.clone();
        let lg3 = lg.clone();
        ctx.clone().spawn("poker", async move {
            let rsp = ctx2.send_one(&seqr_a2, 7).await;
            lg3.borrow_mut().push(rsp);
        });
    });
    assert!(result.passed, "{}", result.report);
    assert_eq!(*received_b.borrow(), vec![42]);
    assert!(received_a.borrow().contains(&7));
    let mut log = log.borrow().clone();
    log.sort();
    assert_eq!(log, vec![1007, 1042]);
}

#[test]
fn send_one_priority_jumps_queued() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let recv = received.clone();
    let result = run_fn("send_one_prio", move |ctx| {
        let seqr = Sequencer::<u64>::new("s");
        // Queue two low items before driver starts pulling.
        ctx.start_sequence(
            "bg",
            seq_fn(|mut sctx| async move {
                for i in [1u64, 2] {
                    sctx.finish_item(i);
                }
                sctx.ctx.wait_cycles(20).await;
            }),
            seqr.clone(),
        );
        let ctx2 = ctx.clone();
        let seqr2 = seqr.clone();
        ctx.clone().spawn("poker", async move {
            let _ = ctx2
                .send_one_with(
                    &seqr2,
                    99,
                    SendOneOptions {
                        priority: 10,
                        ..Default::default()
                    },
                )
                .await;
        });
        let port = seqr.port();
        let recv = recv.clone();
        let ctx3 = ctx.clone();
        ctx.clone().spawn("driver", async move {
            ctx3.wait_cycles(3).await;
            loop {
                let item = port.get_next_item().await;
                recv.borrow_mut().push(item.req);
                port.item_done(item.id, item.req);
            }
        });
    });
    assert!(result.passed, "{}", result.report);
    assert_eq!(received.borrow().first(), Some(&99));
}

#[test]
fn send_one_drop_withdraws_queued_item() {
    let received = Rc::new(RefCell::new(Vec::new()));
    let recv = received.clone();
    let result = run_fn("send_one_drop", move |ctx| {
        let seqr = Sequencer::<u64>::new("s");
        spawn_driver(ctx, seqr.port(), recv.clone());
        let ctx2 = ctx.clone();
        let seqr2 = seqr.clone();
        ctx.clone().spawn("dropper", async move {
            let _guard = ctx2.raise_objection("dropper");
            {
                let mut fut = Box::pin(ctx2.send_one(&seqr2, 55));
                // Poll once via a zero-cycle race: use wait with
                // the future in a select-like manual poll is not
                // available; instead spawn and kill by dropping
                // after one cycle through a child task handle is
                // overkill -- queue then drop synchronously after
                // first poll using futures poll_fn equivalent:
                let waker = std::task::Waker::noop();
                let mut cx = std::task::Context::from_waker(waker);
                let _ = fut.as_mut().poll(&mut cx);
            } // dropped here: queued item withdrawn
            ctx2.wait_cycles(3).await;
            let rsp = ctx2.send_one(&seqr2, 56).await;
            assert_eq!(rsp, 1056);
        });
    });
    assert!(result.passed, "{}", result.report);
    assert_eq!(*received.borrow(), vec![56]);
}
