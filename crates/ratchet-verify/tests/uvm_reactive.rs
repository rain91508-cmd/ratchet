//! Reactive responder, backpressure sink, and quiescence tracker
//! (`ratchet_verify::agent`): slave-side ready delay, sink stall
//! patterns, and outstanding-work objections.

use std::cell::RefCell;
use std::rc::Rc;

use ratchet::{bind, cl_component, cl_impl, Caller, Pending, Sim};
use ratchet_verify::agent::{
    spawn_backpressure_sink, spawn_reactive_responder, DelayPattern, QuiescenceTracker,
    ResponderStats, SinkStats, StallPattern,
};
use ratchet_verify::prelude::*;
use ratchet_verify::tlm::{AnalysisPort, TlmFifo};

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

// ---------- delay patterns (unit) ----------

#[test]
fn delay_pattern_fixed_pattern_every_n_burst() {
    let mut rng = Rng::new(1);
    let mut fixed = DelayPattern::fixed(3);
    assert_eq!(
        (0..3)
            .map(|_| fixed.next_delay(&mut rng))
            .collect::<Vec<_>>(),
        vec![3, 3, 3]
    );
    assert_eq!(DelayPattern::none().next_delay(&mut rng), 0);

    let mut pattern = DelayPattern::pattern(vec![1, 0, 2]);
    assert_eq!(
        (0..7)
            .map(|_| pattern.next_delay(&mut rng))
            .collect::<Vec<_>>(),
        vec![1, 0, 2, 1, 0, 2, 1]
    );

    // Stall before every 3rd item.
    let mut every_n = DelayPattern::every_n(3, 4);
    assert_eq!(
        (0..6)
            .map(|_| every_n.next_delay(&mut rng))
            .collect::<Vec<_>>(),
        vec![0, 0, 4, 0, 0, 4]
    );
    // every_n(1, k) stalls before every item.
    let mut every_1 = DelayPattern::every_n(1, 2);
    assert_eq!(every_1.next_delay(&mut rng), 2);

    // Bursts of 2 back-to-back, then a 3-cycle gap.
    let mut burst = DelayPattern::burst(2, 3);
    assert_eq!(
        (0..7)
            .map(|_| burst.next_delay(&mut rng))
            .collect::<Vec<_>>(),
        vec![0, 0, 3, 0, 0, 3, 0]
    );
}

#[test]
fn delay_pattern_random_range_weighted_deterministic() {
    let sample = |seed: u64| {
        let mut rng = Rng::new(seed);
        let mut range = DelayPattern::range(1, 3);
        (0..16)
            .map(|_| range.next_delay(&mut rng))
            .collect::<Vec<_>>()
    };
    let delays = sample(42);
    assert!(delays.iter().all(|d| (1..=3).contains(d)), "{delays:?}");
    assert_eq!(delays, sample(42), "same seed replays the same delays");

    // Weighted distribution; the zero-weight delay never appears.
    let mut rng = Rng::new(7);
    let mut weighted = DelayPattern::weighted(vec![(3, 0), (1, 5), (0, 99)]);
    let delays: Vec<u64> = (0..64).map(|_| weighted.next_delay(&mut rng)).collect();
    assert!(
        delays.iter().all(|d| *d == 0 || *d == 5),
        "zero-weight delay chosen: {delays:?}"
    );
    assert!(delays.contains(&0) && delays.contains(&5), "{delays:?}");
}

#[test]
#[should_panic(expected = "empty delays")]
fn delay_pattern_empty_pattern_panics() {
    let _ = DelayPattern::pattern(vec![]);
}

#[test]
#[should_panic(expected = "empty range")]
fn delay_pattern_empty_range_panics() {
    let _ = DelayPattern::range(3, 1);
}

#[test]
#[should_panic(expected = "zero total weight")]
fn delay_pattern_zero_weight_panics() {
    let _ = DelayPattern::weighted(vec![(0, 1), (0, 2)]);
}

#[test]
#[should_panic(expected = "n must be > 0")]
fn delay_pattern_every_n_zero_panics() {
    let _ = DelayPattern::every_n(0, 1);
}

#[test]
#[should_panic(expected = "accept must be > 0")]
fn delay_pattern_burst_zero_panics() {
    let _ = DelayPattern::burst(0, 1);
}

// ---------- reactive responder ----------

/// Response sink DUT: records every driven response value.
#[cl_component]
pub struct RspSink {
    #[pending]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = [0; 16])]
    pub log: [u64; 16],
}

impl RspSink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl RspSink {
    #[callee]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[commit]
    pub fn up_log(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.log[self.count as usize] = v;
            self.count += 1;
        }
    }
}

struct ResponderEnv {
    ext: ratchet::ExternalId,
    prod: Caller<u64, ()>,
    requests: TlmFifo<u64>,
    delay: DelayPattern,
    reqs: Vec<u64>,
    rsp_base: u64,
    stats: Rc<RefCell<Option<ResponderStats>>>,
    seen: Rc<RefCell<Vec<u64>>>,
    elapsed: Rc<RefCell<u64>>,
}

impl Component for ResponderEnv {
    fn run(&mut self, ctx: &Ctx) {
        let seen = self.seen.clone();
        let mut n = 0u64;
        let base = self.rsp_base;
        let stats = spawn_reactive_responder(
            ctx,
            "responder",
            self.ext,
            self.requests.clone(),
            self.prod.clone(),
            self.delay.clone(),
            move |req: &u64| {
                seen.borrow_mut().push(*req);
                let rsp = req * 10 + base + n;
                n += 1;
                rsp
            },
        );
        *self.stats.borrow_mut() = Some(stats.clone());

        let requests = self.requests.clone();
        let reqs = std::mem::take(&mut self.reqs);
        let elapsed = self.elapsed.clone();
        let ctx = ctx.clone();
        ctx.clone().spawn("requester", async move {
            let _guard = ctx.raise_objection("requesting");
            let start = ctx.cycle();
            for req in reqs {
                requests.put(req).await;
            }
            for _ in 0..500 {
                if stats.responded() >= stats.received() && stats.responded() > 0 {
                    // All queued requests are answered once the
                    // request FIFO is empty and counts balance;
                    // the caller asserts the exact count after.
                    if requests.is_empty() {
                        break;
                    }
                }
                ctx.next_cycle().await;
            }
            *elapsed.borrow_mut() = ctx.cycle() - start;
        });
    }
}

fn run_responder(
    name: &str,
    delay: DelayPattern,
    capacity: Option<usize>,
    reqs: Vec<u64>,
) -> (TestResult, ResponderStats, Vec<u64>, Vec<u64>, u64) {
    let mut sim = Sim::new();
    let sink = sim.add_named("sink", RspSink::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &sink, RspSink::recv_ref());
    let ext = sim.declare_external(&prod);
    sim.elaborate().unwrap();

    let requests = match capacity {
        Some(cap) => TlmFifo::bounded("requests", cap),
        None => TlmFifo::new("requests"),
    };
    let stats = Rc::new(RefCell::new(None));
    let seen = Rc::new(RefCell::new(Vec::new()));
    let elapsed = Rc::new(RefCell::new(0));
    let env = ResponderEnv {
        ext,
        prod,
        requests,
        delay,
        reqs,
        rsp_base: 0,
        stats: stats.clone(),
        seen: seen.clone(),
        elapsed: elapsed.clone(),
    };
    let result = run_test(
        name,
        &mut sim,
        env,
        RunConfig {
            timeout_cycles: 1000,
            drain_cycles: 3,
            ..Default::default()
        },
    );
    let stats = stats.borrow().clone().expect("responder spawned");
    let log = sink.borrow().log[..sink.borrow().count as usize].to_vec();
    let seen = seen.borrow().clone();
    let elapsed = *elapsed.borrow();
    (result, stats, seen, log, elapsed)
}

#[test]
fn reactive_responder_fixed_ready_delay() {
    // Bounded request FIFO: the ready delay backpressures the
    // requester (its third put blocks until a request is consumed).
    let (result, stats, seen, log, elapsed) = run_responder(
        "responder_fixed",
        DelayPattern::fixed(2),
        Some(2),
        vec![1, 2, 3],
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(seen, vec![1, 2, 3]);
    // Stateful closure: rsp = req*10 + response index.
    assert_eq!(log, vec![10, 21, 32]);
    assert_eq!(stats.received(), 3);
    assert_eq!(stats.responded(), 3);
    assert_eq!(stats.ready_delay_cycles(), 6);
    assert_eq!(stats.rdy_stall_cycles(), 0);
    assert!(elapsed >= 5, "ready delays elapsed: {elapsed}");
}

#[test]
fn reactive_responder_random_delay_bounds() {
    let (result, stats, seen, log, _elapsed) = run_responder(
        "responder_random",
        DelayPattern::range(1, 3),
        None,
        vec![1, 2, 3, 4],
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(seen, vec![1, 2, 3, 4]);
    assert_eq!(log, vec![10, 21, 32, 43]);
    assert_eq!(stats.responded(), 4);
    assert!(
        (4..=12).contains(&stats.ready_delay_cycles()),
        "sampled delays in range: {}",
        stats.ready_delay_cycles()
    );
}

#[test]
fn reactive_responder_no_delay_same_cycle_responses() {
    let (result, stats, _seen, log, _elapsed) =
        run_responder("responder_none", DelayPattern::none(), None, vec![5, 6]);
    assert!(result.passed, "{}", result.report);
    assert_eq!(log, vec![50, 61]);
    assert_eq!(stats.ready_delay_cycles(), 0);
    assert_eq!(stats.responded(), 2);
}

// ---------- backpressure sink ----------

fn run_sink(
    name: &str,
    seed: u64,
    stall: StallPattern,
    capacity: Option<usize>,
    items: Vec<u64>,
) -> (TestResult, SinkStats, Vec<u64>, u64) {
    let input = match capacity {
        Some(cap) => TlmFifo::bounded("input", cap),
        None => TlmFifo::new("input"),
    };
    let accepted_log = Rc::new(RefCell::new(Vec::new()));
    let stats_slot = Rc::new(RefCell::new(None));
    let elapsed = Rc::new(RefCell::new(0));

    let log = accepted_log.clone();
    let slot = stats_slot.clone();
    let elapsed2 = elapsed.clone();
    let items = Rc::new(RefCell::new(Some(items)));
    let result = {
        let mut sim = empty_sim();
        run_test(
            name,
            &mut sim,
            FnComponent {
                f: Some(move |ctx: &Ctx| {
                    let items = items.borrow_mut().take().unwrap_or_default();
                    let log = log.clone();
                    let stats = spawn_backpressure_sink(
                        ctx,
                        "sink",
                        input.clone(),
                        stall.clone(),
                        move |item: &u64| log.borrow_mut().push(*item),
                    );
                    *slot.borrow_mut() = Some(stats.clone());
                    let input = input.clone();
                    let elapsed = elapsed2.clone();
                    let ctx = ctx.clone();
                    ctx.clone().spawn("producer", async move {
                        let _guard = ctx.raise_objection("producing");
                        let start = ctx.cycle();
                        let total = items.len() as u64;
                        for item in items {
                            input.put(item).await;
                        }
                        for _ in 0..500 {
                            if stats.accepted() >= total {
                                break;
                            }
                            ctx.next_cycle().await;
                        }
                        *elapsed.borrow_mut() = ctx.cycle() - start;
                    });
                }),
            },
            RunConfig {
                seed,
                timeout_cycles: 1000,
                ..Default::default()
            },
        )
    };
    let stats = stats_slot.borrow().clone().expect("sink spawned");
    let log = accepted_log.borrow().clone();
    let elapsed = *elapsed.borrow();
    (result, stats, log, elapsed)
}

#[test]
fn backpressure_sink_every_n_stalls_and_counts() {
    // Capacity-1 FIFO: each stall blocks the producer's next put.
    let (result, stats, log, elapsed) = run_sink(
        "sink_every_n",
        1,
        StallPattern::every_n(3, 4),
        Some(1),
        vec![0, 1, 2, 3, 4, 5],
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(log, vec![0, 1, 2, 3, 4, 5]);
    assert_eq!(stats.accepted(), 6);
    // Delays [0,0,4,0,0,4].
    assert_eq!(stats.stalled_items(), 2);
    assert_eq!(stats.stall_cycles(), 8);
    assert!(elapsed >= 8, "stalls elapsed: {elapsed}");
}

#[test]
fn backpressure_sink_burst_pattern() {
    let (result, stats, log, _elapsed) = run_sink(
        "sink_burst",
        1,
        StallPattern::burst(2, 3),
        None,
        vec![10, 11, 12, 13, 14],
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(log, vec![10, 11, 12, 13, 14]);
    // Delays [0,0,3,0,0].
    assert_eq!(stats.accepted(), 5);
    assert_eq!(stats.stalled_items(), 1);
    assert_eq!(stats.stall_cycles(), 3);
}

#[test]
fn backpressure_sink_random_stall_replays_by_seed() {
    let items: Vec<u64> = (0..8).collect();
    let (result, stats, log, _elapsed) = run_sink(
        "sink_random",
        42,
        StallPattern::range(0, 3),
        None,
        items.clone(),
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(log, items);
    assert_eq!(stats.accepted(), 8);
    assert!(stats.stall_cycles() <= 24, "{}", stats.stall_cycles());

    let (result2, stats2, _log2, _elapsed2) =
        run_sink("sink_random", 42, StallPattern::range(0, 3), None, items);
    assert!(result2.passed, "{}", result2.report);
    assert_eq!(
        stats.stall_cycles(),
        stats2.stall_cycles(),
        "same seed + same sink name replays the same stalls"
    );
    assert_eq!(stats.stalled_items(), stats2.stalled_items());
}

// ---------- quiescence ----------

#[test]
fn quiescence_objection_holds_phase_until_zero() {
    let tracker = QuiescenceTracker::new("env");
    let outstanding = tracker.counter("mem_rsp");
    // Work issued before attach: attach must raise immediately.
    outstanding.add(2);

    let tracker2 = tracker.clone();
    let result = run_with(
        "quiescence_holds",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                tracker2.attach(ctx);
                // A short sequence that finishes almost at once;
                // without the tracker objection the phase would
                // end here with work still outstanding.
                let ctx2 = ctx.clone();
                ctx.clone().spawn("short_seq", async move {
                    let _guard = ctx2.raise_objection("short");
                    ctx2.next_cycle().await;
                });
                let counter = tracker2.counter("mem_rsp");
                let ctx3 = ctx.clone();
                ctx.clone().spawn("completer", async move {
                    ctx3.wait_cycles(5).await;
                    assert!(
                        ctx3.objection_count() >= 1,
                        "tracker objection still held at cycle {}",
                        ctx3.cycle()
                    );
                    counter.dec();
                    ctx3.wait_cycles(5).await;
                    counter.dec();
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(
        result.cycles >= 9,
        "phase held until outstanding drained: {} cycles",
        result.cycles
    );
    assert!(tracker.is_quiescent());
    assert_eq!(tracker.summary(), "quiescent");
    assert!(tracker.blockers().is_empty());
}

#[test]
fn quiescence_wait_quiescent_success_and_blockers() {
    let tracker = QuiescenceTracker::new("env");
    tracker.counter("mem_rsp").add(2);
    tracker.counter("dma").inc();
    assert_eq!(tracker.total(), 3);
    assert_eq!(
        tracker.blockers(),
        vec![("mem_rsp".to_string(), 2), ("dma".to_string(), 1)]
    );
    assert_eq!(tracker.summary(), "mem_rsp=2, dma=1");
    // Re-registering a name returns the same counter.
    assert_eq!(tracker.counter("mem_rsp").get(), 2);

    let waited = Rc::new(RefCell::new(None));
    let waited2 = waited.clone();
    let tracker2 = tracker.clone();
    let result = run_with(
        "quiescence_wait",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                tracker2.attach(ctx);
                let tracker3 = tracker2.clone();
                let waited = waited2.clone();
                let ctx2 = ctx.clone();
                ctx.clone().spawn("waiter", async move {
                    let _guard = ctx2.raise_objection("waiting");
                    let cycles = tracker3
                        .wait_quiescent(&ctx2, 100)
                        .await
                        .expect("drains within timeout");
                    *waited.borrow_mut() = Some(cycles);
                });
                let mem = tracker2.counter("mem_rsp");
                let dma = tracker2.counter("dma");
                let ctx3 = ctx.clone();
                ctx.clone().spawn("completer", async move {
                    ctx3.wait_cycles(3).await;
                    mem.dec();
                    ctx3.wait_cycles(3).await;
                    mem.dec();
                    dma.dec();
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let waited = waited.borrow().expect("waiter completed");
    assert!(waited >= 5, "waited for drain: {waited} cycles");
    assert!(tracker.is_quiescent());
}

#[test]
fn quiescence_wait_timeout_names_blockers() {
    let tracker = QuiescenceTracker::new("env");
    tracker.counter("mem_rsp").add(3);
    tracker.counter("dma").inc();

    let timeout_msg = Rc::new(RefCell::new(String::new()));
    let msg2 = timeout_msg.clone();
    let tracker2 = tracker.clone();
    let result = run_with(
        "quiescence_timeout",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                tracker2.attach(ctx);
                let tracker3 = tracker2.clone();
                let msg = msg2.clone();
                let ctx2 = ctx.clone();
                ctx.clone().spawn("waiter", async move {
                    let _guard = ctx2.raise_objection("waiting");
                    let err = tracker3
                        .wait_quiescent(&ctx2, 5)
                        .await
                        .expect_err("work never completes");
                    assert_eq!(err.tracker, "env");
                    assert_eq!(err.timeout_cycles, 5);
                    assert_eq!(
                        err.blockers,
                        vec![("mem_rsp".to_string(), 3), ("dma".to_string(), 1)]
                    );
                    *msg.borrow_mut() = err.to_string();
                    // Force-drain so the tracker objection releases
                    // and the phase can end.
                    tracker3.counter("mem_rsp").sub(3);
                    tracker3.counter("dma").dec();
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let msg = timeout_msg.borrow().clone();
    assert!(msg.contains("mem_rsp=3"), "{msg}");
    assert!(msg.contains("dma=1"), "{msg}");
    assert!(msg.contains("after 5 cycles"), "{msg}");
    assert!(tracker.is_quiescent());
}

#[test]
fn quiescence_wait_or_error_reports_blockers() {
    let tracker = QuiescenceTracker::new("env");
    tracker.counter("stuck_chan").add(2);

    let tracker2 = tracker.clone();
    let result = run_with(
        "quiescence_or_error",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                tracker2.attach(ctx);
                let tracker3 = tracker2.clone();
                let ctx2 = ctx.clone();
                ctx.clone().spawn("waiter", async move {
                    let _guard = ctx2.raise_objection("waiting");
                    let ok = tracker3.wait_quiescent_or_error(&ctx2, 4).await;
                    assert!(!ok);
                    tracker3.counter("stuck_chan").sub(2);
                });
            }),
        },
    );
    assert!(!result.passed, "timeout is a test error");
    assert!(
        result.report.contains("stuck_chan=2"),
        "report names the blocker:\n{}",
        result.report
    );
    assert!(tracker.is_quiescent());
}

#[test]
#[should_panic(expected = "underflows outstanding")]
fn quiescence_counter_underflow_panics() {
    let tracker = QuiescenceTracker::new("env");
    tracker.counter("mem_rsp").dec();
}

// ---------- integration: responder + sink + tracker ----------

#[test]
fn reactive_responder_with_quiescence_and_sink() {
    // Requester issues requests (counter inc per request) and
    // finishes; the tracker objection alone keeps the phase alive
    // until every response has been observed by the sink
    // (counter dec per accepted response).
    let mut sim = Sim::new();
    let sink = sim.add_named("sink", RspSink::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &sink, RspSink::recv_ref());
    let ext = sim.declare_external(&prod);
    let tap = sim.tap(&prod, "prod");
    sim.elaborate().unwrap();

    let tracker = QuiescenceTracker::new("env");
    let observed = Rc::new(RefCell::new(Vec::new()));

    struct Env {
        ext: ratchet::ExternalId,
        prod: Caller<u64, ()>,
        tap: Option<ratchet::TapReceiver<u64, ()>>,
        tracker: QuiescenceTracker,
        observed: Rc<RefCell<Vec<u64>>>,
    }
    impl Component for Env {
        fn run(&mut self, ctx: &Ctx) {
            self.tracker.attach(ctx);
            let outstanding = self.tracker.counter("rsp");
            let requests = TlmFifo::<u64>::bounded("requests", 2);
            spawn_reactive_responder(
                ctx,
                "responder",
                self.ext,
                requests.clone(),
                self.prod.clone(),
                DelayPattern::fixed(2),
                |req: &u64| req + 100,
            );
            // Responses observed on the tap feed the sink, which
            // stalls every other item and decrements on accept.
            let responses = TlmFifo::<u64>::new("responses");
            let analysis = AnalysisPort::<u64>::new();
            let rsp_fifo = responses.clone();
            analysis.subscribe(move |v: &u64| {
                let _ = rsp_fifo.try_put(*v);
            });
            spawn_tap_monitor(ctx, "monitor", self.tap.take().unwrap(), analysis, |ev| {
                Some(ev.args)
            });
            let observed = self.observed.clone();
            let dec = outstanding.clone();
            spawn_backpressure_sink(
                ctx,
                "rsp_sink",
                responses,
                StallPattern::every_n(2, 2),
                move |item: &u64| {
                    observed.borrow_mut().push(*item);
                    dec.dec();
                },
            );
            let ctx = ctx.clone();
            ctx.clone().spawn("requester", async move {
                let _guard = ctx.raise_objection("requesting");
                for req in [1u64, 2, 3] {
                    outstanding.inc();
                    requests.put(req).await;
                }
                // Requester done; only the tracker objection keeps
                // the phase alive from here.
            });
        }
    }

    let env = Env {
        ext,
        prod,
        tap: Some(tap),
        tracker: tracker.clone(),
        observed: observed.clone(),
    };
    let result = run_test(
        "reactive_integration",
        &mut sim,
        env,
        RunConfig {
            timeout_cycles: 1000,
            // Quiescence is reached when the last response is
            // observed; the DUT sink commits it one tick later.
            drain_cycles: 2,
            ..Default::default()
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*observed.borrow(), vec![101, 102, 103]);
    assert_eq!(sink.borrow().log[..3], [101, 102, 103]);
    assert!(tracker.is_quiescent());
}
