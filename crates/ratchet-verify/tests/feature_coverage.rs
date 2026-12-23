//! Per-feature unit tests: one (or more) test per public feature
//! of ratchet-verify, so a feature without a test is visible here
//! by its absence.

use std::cell::RefCell;
use std::rc::Rc;

use ratchet::{bind, cl_component, cl_impl, Caller, Pending, Sim};
use ratchet_verify::prelude::*;
use ratchet_verify::tlm::AnalysisPort;
use ratchet_verify::{KnobValue, TaggedScoreboard};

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

// ---------- executor ----------

#[test]
fn executor_spawn_order_is_deterministic() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let log2 = log.clone();
    let result = run_with(
        "spawn_order",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                for i in 0..5 {
                    let log = log2.clone();
                    let ctx = ctx.clone();
                    ctx.clone().spawn(&format!("t{i}"), async move {
                        let _guard = ctx.raise_objection("order");
                        log.borrow_mut().push(i);
                        ctx.next_cycle().await;
                        log.borrow_mut().push(i + 10);
                    });
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*log.borrow(), vec![0, 1, 2, 3, 4, 10, 11, 12, 13, 14]);
}

#[test]
fn executor_drain_cycles_extend_run() {
    let mut sim = empty_sim();
    let result = run_test(
        "drain",
        &mut sim,
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let ctx = ctx.clone();
                ctx.clone().spawn("short", async move {
                    let _guard = ctx.raise_objection("short");
                    ctx.next_cycle().await;
                });
            }),
        },
        RunConfig {
            timeout_cycles: 1000,
            drain_cycles: 10,
            ..Default::default()
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(result.cycles >= 10, "drain respected: {}", result.cycles);
}

#[test]
fn executor_task_panic_is_named_error_not_unwind() {
    let result = run_with(
        "panic",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let ctx = ctx.clone();
                ctx.clone().spawn("boom_task", async move {
                    let _guard = ctx.raise_objection("boom");
                    panic!("deliberate test panic");
                });
            }),
        },
    );
    assert!(!result.passed);
    assert!(result.report.contains("boom_task"), "{}", result.report);
    assert!(
        result.report.contains("deliberate test panic"),
        "{}",
        result.report
    );
}

#[test]
fn executor_wait_cycles_and_cycle_stamps() {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let seen2 = seen.clone();
    let result = run_with(
        "waits",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seen = seen2.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("waiter", async move {
                    let _guard = ctx.raise_objection("waiting");
                    seen.borrow_mut().push(ctx.cycle());
                    ctx.wait_cycles(5).await;
                    seen.borrow_mut().push(ctx.cycle());
                    ctx.next_cycle().await;
                    seen.borrow_mut().push(ctx.cycle());
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let seen = seen.borrow();
    assert_eq!(seen[1] - seen[0], 5);
    assert_eq!(seen[2] - seen[1], 1);
}

// ---------- knobs & report ----------

#[test]
fn knobs_typed_access_defaults_and_mismatch() {
    let mut knobs = Knobs::new();
    knobs.set_int("depth", 4);
    knobs.set_bool("fast", true);
    knobs.set_str("mode", "rr");
    assert_eq!(knobs.get_u64("depth", 1).unwrap(), 4);
    assert!(knobs.get_bool("fast", false).unwrap());
    assert_eq!(knobs.get_str("mode", "x").unwrap(), "rr");
    assert_eq!(knobs.get_u64("missing", 7).unwrap(), 7);
    assert!(knobs.get_bool("depth", false).is_err());
    assert!(knobs.dump().contains("depth"));
    assert!(knobs.dump().contains("(default)"));
}

#[test]
fn report_header_has_seed_knobs_and_verdict() {
    let mut sim = empty_sim();
    let mut knobs = Knobs::new();
    knobs.set("burst", KnobValue::Int(8));
    let result = run_test(
        "header",
        &mut sim,
        FnComponent {
            f: Some(|ctx: &Ctx| {
                assert_eq!(ctx.knob_u64("burst", 1), 8);
                ctx.info("hello");
            }),
        },
        RunConfig {
            seed: 1234,
            knobs,
            ..Default::default()
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(result.report.contains("seed 1234"));
    assert!(result.report.contains("burst"));
    assert!(result.report.contains("PASS"));
}

// ---------- TLM ----------

#[test]
fn tlm_fifo_try_peek_full_empty() {
    let fifo = TlmFifo::<u64>::bounded("f", 2);
    assert!(fifo.is_empty());
    assert_eq!(fifo.try_get(), None);
    fifo.try_put(1).unwrap();
    fifo.try_put(2).unwrap();
    assert!(fifo.is_full());
    assert_eq!(fifo.try_put(3), Err(3));
    assert_eq!(fifo.peek(), Some(1));
    assert_eq!(fifo.try_get(), Some(1));
    assert_eq!(fifo.len(), 1);
}

#[test]
fn analysis_port_subscriber_trait_and_order() {
    struct Sum(Rc<RefCell<u64>>);
    impl Subscriber<u64> for Sum {
        fn write(&mut self, item: &u64) {
            *self.0.borrow_mut() += *item;
        }
    }
    let total = Rc::new(RefCell::new(0u64));
    let port = AnalysisPort::<u64>::new();
    port.subscribe_subscriber(Rc::new(RefCell::new(Sum(total.clone()))));
    assert_eq!(port.subscriber_count(), 1);
    port.write(&3);
    port.write(&4);
    assert_eq!(*total.borrow(), 7);
}

#[test]
fn sequencer_priority_arbitration() {
    let order = Rc::new(RefCell::new(Vec::new()));
    let order2 = order.clone();
    let result = run_with(
        "priority",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                ctx.start_sequence(
                    "low",
                    seq_fn(|mut sctx| async move {
                        sctx.set_priority(-1);
                        sctx.finish_item(1);
                        sctx.finish_item(2);
                    }),
                    seqr.clone(),
                );
                ctx.start_sequence(
                    "high",
                    seq_fn(|mut sctx| async move {
                        sctx.set_priority(10);
                        sctx.finish_item(99);
                    }),
                    seqr.clone(),
                );
                let port = seqr.port();
                let order = order2.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("driver", async move {
                    let _guard = ctx.raise_objection("driving");
                    // Let both sequences queue before pulling.
                    ctx.wait_cycles(2).await;
                    for _ in 0..3 {
                        let item = port.get_next_item().await;
                        order.borrow_mut().push(item.req);
                        port.item_done(item.id, item.req);
                    }
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*order.borrow(), vec![99, 1, 2]);
}

#[test]
fn sequencer_grab_excludes_other_sequences() {
    let order = Rc::new(RefCell::new(Vec::new()));
    let order2 = order.clone();
    let result = run_with(
        "grab",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                ctx.start_sequence(
                    "grabber",
                    seq_fn(|mut sctx| async move {
                        let _guard = sctx.grab().await;
                        sctx.finish_item(1);
                        sctx.ctx.wait_cycles(3).await;
                        let id = sctx.finish_item(2);
                        // Hold the grab until item 2 is pulled.
                        let _ = sctx.get_response(id).await;
                    }),
                    seqr.clone(),
                );
                ctx.start_sequence(
                    "other",
                    seq_fn(|mut sctx| async move {
                        sctx.ctx.wait_cycles(1).await;
                        sctx.finish_item(99);
                    }),
                    seqr.clone(),
                );
                let port = seqr.port();
                let order = order2.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("driver", async move {
                    let _guard = ctx.raise_objection("driving");
                    for _ in 0..3 {
                        let item = port.get_next_item().await;
                        order.borrow_mut().push(item.req);
                        port.item_done(item.id, item.req);
                    }
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    // 99 was queued during the grab but pulled only after release.
    assert_eq!(*order.borrow(), vec![1, 2, 99]);
}

#[test]
fn sequencer_lock_grants_in_request_order_grab_jumps() {
    let grants = Rc::new(RefCell::new(Vec::new()));
    let grants2 = grants.clone();
    let result = run_with(
        "lock_order",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                // Holder first.
                let g = grants2.clone();
                ctx.start_sequence(
                    "holder",
                    seq_fn(move |sctx| async move {
                        let _guard = sctx.lock().await;
                        g.borrow_mut().push("holder");
                        sctx.ctx.wait_cycles(5).await;
                    }),
                    seqr.clone(),
                );
                let g = grants2.clone();
                ctx.start_sequence(
                    "locker",
                    seq_fn(move |sctx| async move {
                        sctx.ctx.wait_cycles(1).await;
                        let _guard = sctx.lock().await;
                        g.borrow_mut().push("locker");
                    }),
                    seqr.clone(),
                );
                let g = grants2.clone();
                ctx.start_sequence(
                    "grabber",
                    seq_fn(move |sctx| async move {
                        sctx.ctx.wait_cycles(2).await;
                        let _guard = sctx.grab().await;
                        g.borrow_mut().push("grabber");
                    }),
                    seqr.clone(),
                );
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    // Grab jumps the queued lock request.
    assert_eq!(*grants.borrow(), vec!["holder", "grabber", "locker"]);
}

#[test]
fn virtual_sequence_drives_multiple_sequencers() {
    let got = Rc::new(RefCell::new(Vec::new()));
    let got2 = got.clone();
    let result = run_with(
        "vseq",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr_a = Sequencer::<u64>::new("a");
                let seqr_b = Sequencer::<u64>::new("b");
                // Virtual sequence: a sequence holding both
                // sequencers, coordinating sub-sequences.
                let (a, b) = (seqr_a.clone(), seqr_b.clone());
                let vctx = ctx.clone();
                ctx.clone().spawn("vseq", async move {
                    let _guard = vctx.raise_objection("vseq");
                    vctx.start_sequence(
                        "sub_a",
                        seq_fn(|mut sctx| async move {
                            sctx.finish_item(10);
                        }),
                        a,
                    );
                    vctx.start_sequence(
                        "sub_b",
                        seq_fn(|mut sctx| async move {
                            sctx.finish_item(20);
                        }),
                        b,
                    );
                });
                for (name, seqr) in [("drv_a", seqr_a), ("drv_b", seqr_b)] {
                    let port = seqr.port();
                    let got = got2.clone();
                    let ctx = ctx.clone();
                    ctx.clone().spawn(name, async move {
                        let _guard = ctx.raise_objection("driving");
                        let item = port.get_next_item().await;
                        got.borrow_mut().push(item.req);
                        port.item_done(item.id, item.req);
                    });
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let mut got = got.borrow().clone();
    got.sort_unstable();
    assert_eq!(got, vec![10, 20]);
}

// ---------- stimulus ----------

#[test]
fn stimulus_primitives_bounds() {
    let mut rng = Rng::new(5);
    for _ in 0..1000 {
        assert!((3..=7).contains(&rng.range_u64(3, 7)));
        assert!((-5..=5).contains(&rng.range_i64(-5, 5)));
        assert!(rng.below(10) < 10);
        assert!([10, 20, 30].contains(rng.pick(&[10, 20, 30])));
        let v = rng.dist_range(&[(1, 0, 9), (1, 100, 109)]);
        assert!(v <= 9 || (100..=109).contains(&v));
    }
    assert!(!rng.bool_pct(0));
    assert!(rng.bool_pct(100));
    let mut xs: Vec<u64> = (0..20).collect();
    rng.shuffle(&mut xs);
    let mut sorted = xs.clone();
    sorted.sort_unstable();
    assert_eq!(sorted, (0..20).collect::<Vec<_>>());
}

// ---------- coverage ----------

#[test]
fn coverage_merge_across_runs_and_shape_errors() {
    let make = || {
        Coverpoint::new("op")
            .bin("a", |v: &u64| *v == 0)
            .bin("b", |v: &u64| *v == 1)
    };
    let mut run1 = make();
    run1.sample(&0).unwrap();
    let mut run2 = make();
    run2.sample(&1).unwrap();
    run1.merge(&run2).unwrap();
    assert_eq!(run1.percent(), 100.0);
    assert_eq!(run1.bin_hits("a"), 1);
    assert_eq!(run1.bin_hits("b"), 1);

    let other = Coverpoint::new("different").bin("a", |v: &u64| *v == 0);
    assert!(run1.merge(&other).is_err());

    // Cross merge.
    let occ = || Coverpoint::new("occ").bin("lo", |v: &u64| *v == 0);
    let (op1, occ1) = (make(), occ());
    let mut cross1 = Cross::new("x", &op1, &occ1);
    cross1.sample(&op1, &0, &occ1, &0);
    let (op2, occ2) = (make(), occ());
    let mut cross2 = Cross::new("x", &op2, &occ2);
    cross2.sample(&op2, &1, &occ2, &0);
    cross1.merge(&cross2).unwrap();
    assert_eq!(cross1.percent(), 100.0);
}

// ---------- scoreboards ----------

#[test]
fn scoreboard_mismatch_and_unmatched_are_errors() {
    let result = run_with(
        "sb_bad",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let mut board = Scoreboard::<u64>::new("sb");
                board.write_expected(ctx, 1);
                board.write_actual(ctx, 2); // mismatch
                board.write_expected(ctx, 3); // never arrives
                board.check(ctx);
            }),
        },
    );
    assert!(!result.passed);
    assert!(result.report.contains("mismatch"), "{}", result.report);
    assert!(result.report.contains("never arrived"), "{}", result.report);
}

#[test]
fn tagged_scoreboard_out_of_order_across_keys() {
    let result = run_with(
        "tagged",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let mut board = TaggedScoreboard::<u64, u64>::new("tagged");
                // Expected per source, actual interleaved reversed.
                for src in 0..3u64 {
                    for seq in 0..3u64 {
                        board.write_expected(ctx, src, seq);
                    }
                }
                for src in (0..3u64).rev() {
                    for seq in 0..3u64 {
                        board.write_actual(ctx, src, seq);
                    }
                }
                assert_eq!(board.matched(), 9);
                board.check(ctx);
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

#[test]
fn tagged_scoreboard_wrong_item_for_key_fails() {
    let result = run_with(
        "tagged_bad",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let mut board = TaggedScoreboard::<u64, u64>::new("tagged");
                board.write_expected(ctx, 1, 10);
                board.write_actual(ctx, 1, 11);
                board.check(ctx);
            }),
        },
    );
    assert!(!result.passed);
    assert!(result.report.contains("key 1"), "{}", result.report);
}

// ---------- temporal ----------

#[test]
fn temporal_always_eventually_implies_pass_and_fail() {
    // Passing forms.
    let result = run_with(
        "temporal_pass",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let flag = Rc::new(RefCell::new(false));
                let f1 = flag.clone();
                assert_always(ctx, "never_bad", move |_| true);
                assert_eventually_within(ctx, "flag_sets", 10, move |cycle| {
                    if cycle >= 3 {
                        *f1.borrow_mut() = true;
                    }
                    *f1.borrow()
                });
                assert_implies_within(ctx, "req_ack", 2, |c| c == 2, |c| c >= 3);
            }),
        },
    );
    assert!(result.passed, "{}", result.report);

    // Failing forms each name the assertion.
    let result = run_with(
        "temporal_fail",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                assert_always(ctx, "bad_always", |c| c < 2);
                assert_eventually_within(ctx, "never", 3, |_| false);
                assert_implies_within(ctx, "no_ack", 2, |c| c == 1, |_| false);
            }),
        },
    );
    assert!(!result.passed);
    for name in ["bad_always", "never", "no_ack"] {
        assert!(result.report.contains(name), "{name} in {}", result.report);
    }
}

// ---------- agent helpers ----------

#[cl_component]
pub struct Sink {
    #[pending]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = [0; 16])]
    pub log: [u64; 16],
}

impl Sink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Sink {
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

#[test]
fn agent_helpers_driver_and_tap_monitor() {
    let mut sim = Sim::new();
    let sink = sim.add_named("sink", Sink::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &sink, Sink::recv_ref());
    let ext = sim.declare_external(&prod);
    let tap = sim.tap(&prod, "prod");
    sim.elaborate().unwrap();

    let observed = Rc::new(RefCell::new(Vec::new()));
    let obs = observed.clone();
    struct Env {
        ext: ratchet::ExternalId,
        prod: Caller<u64, ()>,
        tap: Option<ratchet::TapReceiver<u64, ()>>,
        observed: Rc<RefCell<Vec<u64>>>,
    }
    impl Component for Env {
        fn run(&mut self, ctx: &Ctx) {
            assert!(AgentMode::from_knob(ctx, "mode").is_active());
            let seqr = Sequencer::<u64>::new("seqr");
            spawn_ready_valid_driver(
                ctx,
                "driver",
                self.ext,
                self.prod.clone(),
                seqr.port(),
                |req, _ret| *req,
            );
            let analysis = AnalysisPort::<u64>::new();
            let obs = self.observed.clone();
            analysis.subscribe(move |v: &u64| obs.borrow_mut().push(*v));
            spawn_tap_monitor(ctx, "monitor", self.tap.take().unwrap(), analysis, |ev| {
                Some(ev.args)
            });
            ctx.start_sequence(
                "seq",
                seq_fn(|mut sctx| async move {
                    for v in [5u64, 6, 7] {
                        let id = sctx.finish_item(v);
                        let rsp = sctx.get_response(id).await;
                        assert_eq!(rsp, v);
                    }
                }),
                seqr,
            );
        }
    }
    let env = Env {
        ext,
        prod,
        tap: Some(tap),
        observed: obs,
    };
    let result = run_test(
        "agent_helpers",
        &mut sim,
        env,
        RunConfig {
            drain_cycles: 5,
            ..Default::default()
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*observed.borrow(), vec![5, 6, 7]);
    assert_eq!(sink.borrow().log[..3], [5, 6, 7]);
}

#[cfg(feature = "example")]
#[test]
fn pipeline_example_passes_with_full_opcode_coverage() {
    let result = ratchet_verify::example::run_pipeline(1, Knobs::new());
    assert!(result.passed, "{}", result.report);
    assert!(result.report.contains("opcode: 7/7"), "{}", result.report);
    assert!(
        result.report.contains("retire_trace: 14 matched"),
        "{}",
        result.report
    );
}

// ---------- transaction log ----------

#[test]
fn trlog_records_and_golden_checks() {
    let result = run_with(
        "trlog",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let log = Rc::new(RefCell::new(TrLog::<u64>::new("obs")));
                let port = AnalysisPort::<u64>::new();
                TrLog::attach(&log, ctx, &port);
                for v in [10u64, 20, 30] {
                    port.write(&v);
                }
                assert_eq!(log.borrow().items(), vec![10, 20, 30]);
                assert!(log.borrow().dump().contains("20"));
                log.borrow().check_golden(ctx, &[10, 20, 30]);
            }),
        },
    );
    assert!(result.passed, "{}", result.report);

    let result = run_with(
        "trlog_bad",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let mut log = TrLog::<u64>::new("obs");
                log.record(ctx, 10);
                log.record(ctx, 99);
                log.check_golden(ctx, &[10, 20, 30]);
            }),
        },
    );
    assert!(!result.passed);
    assert!(
        result.report.contains("divergence at index 1"),
        "{}",
        result.report
    );
}

// ---------- sequence library ----------

#[test]
fn seqlib_items_gen_repeat_choice() {
    let got = Rc::new(RefCell::new(Vec::new()));
    let got2 = got.clone();
    let result = run_with(
        "seqlib",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<u64>::new("seqr");
                ctx.start_sequence("items", items_seq(vec![1, 2]), seqr.clone());
                ctx.start_sequence(
                    "gen",
                    gen_seq(3, |rng: &mut Rng| rng.range_u64(100, 100)),
                    seqr.clone(),
                );
                ctx.start_sequence("repeat", repeat_seq(2, || items_seq(vec![7])), seqr.clone());
                ctx.start_sequence(
                    "choice",
                    choice_seq(vec![
                        (
                            0,
                            Box::new(items_seq::<u64, u64>(vec![50])) as Box<dyn Sequence<u64>>,
                        ),
                        (
                            1,
                            Box::new(items_seq::<u64, u64>(vec![60])) as Box<dyn Sequence<u64>>,
                        ),
                    ]),
                    seqr.clone(),
                );
                let port = seqr.port();
                let got = got2.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("driver", async move {
                    let _guard = ctx.raise_objection("driving");
                    for _ in 0..8 {
                        let item = port.get_next_item().await;
                        got.borrow_mut().push(item.req);
                        port.item_done(item.id, item.req);
                    }
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let mut got = got.borrow().clone();
    got.sort_unstable();
    // items 1,2 + gen 100x3 + repeat 7x2 + choice 60 (weight 0 never)
    assert_eq!(got, vec![1, 2, 7, 7, 60, 100, 100, 100]);
}

// ---------- coverage-driven generation ----------

#[test]
fn coverage_driven_closes_holes_by_construction() {
    let cp = Rc::new(RefCell::new(
        Coverpoint::new("op")
            .bin("lo", |v: &u64| *v < 10)
            .bin("mid", |v: &u64| (10..20).contains(v))
            .bin("hi", |v: &u64| *v >= 20),
    ));
    let mut driven = CoverageDriven::new(cp.clone())
        .bin_gen("lo", |rng: &mut Rng| rng.below(10))
        .bin_gen("mid", |rng: &mut Rng| rng.range_u64(10, 19))
        .bin_gen("hi", |rng: &mut Rng| rng.range_u64(20, 99));
    let mut rng = Rng::new(3);
    // Each draw targets an unhit bin: full coverage in <= 3 draws.
    for _ in 0..3 {
        let _ = driven.gen(&mut rng);
    }
    assert_eq!(driven.percent(), 100.0);
    // Further draws still work once full.
    let _ = driven.gen(&mut rng);
    assert_eq!(
        cp.borrow().bin_hits("lo") + cp.borrow().bin_hits("mid") + cp.borrow().bin_hits("hi"),
        4
    );
}

// ---------- event / barrier ----------

#[test]
fn event_trigger_wait_reset() {
    let order = Rc::new(RefCell::new(Vec::new()));
    let order2 = order.clone();
    let result = run_with(
        "event",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let ev = Event::new("go");
                let order = order2.clone();
                let ev2 = ev.clone();
                let ctx2 = ctx.clone();
                ctx.clone().spawn("waiter", async move {
                    let _guard = ctx2.raise_objection("waiting");
                    ev2.wait().await;
                    order.borrow_mut().push("woke");
                });
                let ctx3 = ctx.clone();
                ctx.clone().spawn("trigger", async move {
                    let _guard = ctx3.raise_objection("triggering");
                    ctx3.wait_cycles(3).await;
                    assert!(!ev.is_set());
                    ev.trigger();
                    assert!(ev.is_set());
                    assert_eq!(ev.triggers(), 1);
                    ctx3.next_cycle().await; // let waiter observe
                    ev.reset();
                    assert!(!ev.is_set());
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*order.borrow(), vec!["woke"]);
}

#[test]
fn barrier_releases_all_parties_and_rearms() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let log2 = log.clone();
    let result = run_with(
        "barrier",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let barrier = Barrier::new("sync", 3);
                for i in 0..3u64 {
                    let barrier = barrier.clone();
                    let log = log2.clone();
                    let ctx = ctx.clone();
                    ctx.clone().spawn(&format!("p{i}"), async move {
                        let _guard = ctx.raise_objection("party");
                        ctx.wait_cycles(i).await; // stagger arrival
                        log.borrow_mut().push(format!("arrive{i}"));
                        barrier.wait().await;
                        log.borrow_mut().push(format!("leave{i}"));
                        // Second round re-arms.
                        barrier.wait().await;
                        log.borrow_mut().push(format!("round2-{i}"));
                    });
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    let log = log.borrow();
    let first_leave = log.iter().position(|s| s.starts_with("leave")).unwrap();
    assert_eq!(
        log[..first_leave]
            .iter()
            .filter(|s| s.starts_with("arrive"))
            .count(),
        3,
        "all arrive before any leaves: {log:?}"
    );
    assert_eq!(log.iter().filter(|s| s.starts_with("round2")).count(), 3);
}

// ---------- heartbeat ----------

#[test]
fn heartbeat_fires_on_stall_and_stays_quiet_on_progress() {
    let result = run_with(
        "heartbeat_stall",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let counter = Rc::new(RefCell::new(0u64));
                let c = counter.clone();
                spawn_heartbeat(ctx, "dut", 5, move || *c.borrow());
                let ctx = ctx.clone();
                ctx.clone().spawn("holder", async move {
                    let _guard = ctx.raise_objection("holding");
                    ctx.wait_cycles(12).await;
                });
            }),
        },
    );
    assert!(!result.passed);
    assert!(result.report.contains("heartbeat dut"), "{}", result.report);

    let result = run_with(
        "heartbeat_ok",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let counter = Rc::new(RefCell::new(0u64));
                let c = counter.clone();
                spawn_heartbeat(ctx, "dut", 5, move || *c.borrow());
                let ctx = ctx.clone();
                ctx.clone().spawn("worker", async move {
                    let _guard = ctx.raise_objection("working");
                    for _ in 0..10 {
                        *counter.borrow_mut() += 1;
                        ctx.next_cycle().await;
                    }
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

// ---------- report catcher ----------

#[test]
fn report_catcher_downgrade_suppress_upgrade() {
    let result = run_with(
        "catcher",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                ctx.catch_report("known benign", CatchAction::Downgrade);
                ctx.catch_report("noise", CatchAction::Suppress);
                ctx.error("known benign glitch");
                ctx.error("noise burst");
                ctx.info("real info");
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(result.report.contains("warnings 1"), "{}", result.report);
    assert!(result.report.contains("suppressed 1"), "{}", result.report);
    assert!(!result.report.contains("noise burst"), "{}", result.report);

    let result = run_with(
        "catcher_upgrade",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                ctx.catch_report("suspicious", CatchAction::Upgrade);
                ctx.warning("suspicious behavior");
            }),
        },
    );
    assert!(!result.passed);
}

// ---------- scoped knobs ----------

#[test]
fn scoped_knobs_prefer_component_path() {
    struct Parent;
    impl Component for Parent {
        fn build(&mut self, _ctx: &Ctx, children: &mut Children) {
            children.add("agent0", Agent);
            children.add("agent1", Agent);
        }
    }
    struct Agent;
    impl Component for Agent {
        fn run(&mut self, ctx: &Ctx) {
            let depth = ctx.knob_u64_scoped("depth", 4);
            match ctx.path() {
                "scoped.agent0" => assert_eq!(depth, 16),
                "scoped.agent1" => assert_eq!(depth, 8),
                other => panic!("unexpected path {other}"),
            }
        }
    }
    let mut sim = empty_sim();
    let mut knobs = Knobs::new();
    knobs.set_int("depth", 8);
    knobs.set_int("scoped.agent0.depth", 16);
    let result = run_test(
        "scoped",
        &mut sim,
        Parent,
        RunConfig {
            knobs,
            ..Default::default()
        },
    );
    assert!(result.passed, "{}", result.report);
}

// ---------- blocking transport ----------

#[test]
fn blocking_transport_request_response() {
    let result = run_with(
        "transport",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let port = TransportPort::<u64, u64>::new("reg");
                let provider_ctx = ctx.clone();
                spawn_transport_provider(ctx, "provider", port.clone(), move |req| {
                    let ctx = provider_ctx.clone();
                    async move {
                        ctx.wait_cycles(2).await; // modeled latency
                        req * 10
                    }
                });
                let ctx = ctx.clone();
                ctx.clone().spawn("requester", async move {
                    let _guard = ctx.raise_objection("requesting");
                    assert_eq!(port.transport(3).await, 30);
                    assert_eq!(port.transport(4).await, 40);
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

#[test]
fn blocking_transport_concurrent_callers_varying_latency() {
    // Regression: provider takes request A (2-cycle handler), caller
    // B queues meanwhile (instant handler); B's response must not
    // overwrite A's before A polls.
    let result = run_with(
        "transport_concurrent",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let port = TransportPort::<u64, u64>::new("reg");
                let provider_ctx = ctx.clone();
                spawn_transport_provider(ctx, "provider", port.clone(), move |req| {
                    let ctx = provider_ctx.clone();
                    async move {
                        if req == 3 {
                            ctx.wait_cycles(2).await;
                        }
                        req * 10
                    }
                });
                for (name, req, expected) in [("caller_a", 3u64, 30u64), ("caller_b", 4, 40)] {
                    let port = port.clone();
                    let ctx = ctx.clone();
                    ctx.clone().spawn(name, async move {
                        let _guard = ctx.raise_objection("requesting");
                        assert_eq!(port.transport(req).await, expected);
                    });
                }
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

// ---------- regression runner ----------

#[test]
fn regression_runner_collects_failing_seeds() {
    let result = run_regression("toy", &seed_range(1, 5), |seed| {
        run_with(
            "toy",
            FnComponent {
                f: Some(move |ctx: &Ctx| {
                    if seed == 3 {
                        ctx.error("seed 3 fails");
                    }
                }),
            },
        )
    });
    assert!(!result.passed());
    assert_eq!(result.seeds_run, 5);
    assert_eq!(result.failures.len(), 1);
    assert_eq!(result.failures[0].0, 3);
    assert!(result.summary().contains("4/5 seeds passed"));
    assert!(result.summary().contains("FAIL seed 3"));
}

#[cfg(feature = "example")]
#[test]
fn regression_runner_arbiter_queue_seeds() {
    let result = run_regression("arbiter_queue", &seed_range(1, 4), |seed| {
        ratchet_verify::example::run_arbiter_queue(seed, Knobs::new())
    });
    assert!(result.passed(), "{}", result.summary());
}

// ---------- callbacks + scoreboard hooks/latency ----------

#[test]
fn callbacks_and_scoreboard_hooks_and_latency() {
    let matched = Rc::new(RefCell::new(Vec::new()));
    let mismatched = Rc::new(RefCell::new(Vec::new()));
    let (m1, m2) = (matched.clone(), mismatched.clone());
    let result = run_with(
        "hooks",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                // Standalone callback list.
                let mut list = CallbackList::<u64>::new();
                let seen = Rc::new(RefCell::new(Vec::new()));
                let s = seen.clone();
                list.add(move |v| s.borrow_mut().push(*v));
                list.invoke(&42);
                assert_eq!(*seen.borrow(), vec![42]);

                let mut board = Scoreboard::<u64>::new("sb");
                let m = m1.clone();
                board.on_match(move |v| m.borrow_mut().push(*v));
                let mm = m2.clone();
                board.on_mismatch(move |exp, act| mm.borrow_mut().push((*exp, *act)));
                board.write_expected(ctx, 1);
                board.write_expected(ctx, 2);
                board.write_expected(ctx, 3);
                // Actuals arrive later via a task: latency > 0.
                let board = Rc::new(RefCell::new(board));
                let b = board.clone();
                let ctx2 = ctx.clone();
                ctx.clone().spawn("actuals", async move {
                    let _guard = ctx2.raise_objection("actuals");
                    ctx2.wait_cycles(4).await;
                    b.borrow_mut().write_actual(&ctx2, 1);
                    b.borrow_mut().write_actual(&ctx2, 99); // mismatch
                    b.borrow_mut().write_actual(&ctx2, 3);
                    let stats = b.borrow().latency_stats().expect("matches exist");
                    assert_eq!(stats.count, 2);
                    assert!(stats.min >= 4, "latency {stats:?}");
                    assert_eq!(stats.min, stats.max);
                    b.borrow().check(&ctx2);
                });
            }),
        },
    );
    // One mismatch error expected.
    assert!(!result.passed);
    assert_eq!(*matched.borrow(), vec![1, 3]);
    assert_eq!(*mismatched.borrow(), vec![(2, 99)]);
    assert!(result.report.contains("latency"), "{}", result.report);
}

// ---------- objection trace ----------

#[test]
fn objection_trace_in_report() {
    let result = run_with(
        "objtrace",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                let ctx = ctx.clone();
                ctx.clone().spawn("worker", async move {
                    let _guard = ctx.raise_objection("doing work");
                    ctx.wait_cycles(2).await;
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert!(
        result.report.contains("objection trace:"),
        "{}",
        result.report
    );
    assert!(result.report.contains("raise"), "{}", result.report);
    assert!(result.report.contains("doing work"), "{}", result.report);
    assert!(result.report.contains("drop"), "{}", result.report);
}

// ---------- predictor ----------

#[test]
fn predictor_feeds_scoreboard_expected() {
    let result = run_with(
        "predictor",
        FnComponent {
            f: Some(|ctx: &Ctx| {
                // Toy register model: writes update state, reads
                // predict current value.
                let mut regs = [0u64; 4];
                let predictor = Rc::new(RefCell::new(Predictor::new(
                    move |item: &(bool, usize, u64)| {
                        let (write, addr, data) = *item;
                        if write {
                            regs[addr] = data;
                            Vec::new()
                        } else {
                            vec![regs[addr]]
                        }
                    },
                )));
                let board = Rc::new(RefCell::new(Scoreboard::<u64>::new("reads")));
                let observed = AnalysisPort::<(bool, usize, u64)>::new();
                Predictor::attach_scoreboard(&predictor, ctx, &observed, &board);
                observed.write(&(true, 1, 77));
                observed.write(&(false, 1, 0)); // predicts 77
                observed.write(&(false, 2, 0)); // predicts 0
                board.borrow_mut().write_actual(ctx, 77);
                board.borrow_mut().write_actual(ctx, 0);
                assert_eq!(predictor.borrow().seen(), 3);
                assert_eq!(predictor.borrow().produced(), 2);
                board.borrow().check(ctx);
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

// ---------- config builders ----------

#[test]
fn run_config_and_knobs_builders() {
    let mut sim = empty_sim();
    let result = run_test(
        "builders",
        &mut sim,
        FnComponent {
            f: Some(|ctx: &Ctx| {
                assert_eq!(ctx.seed(), 99);
                assert_eq!(ctx.knob_u64("depth", 0), 16);
                assert!(ctx.knob_bool("fast", false));
                assert_eq!(ctx.knob_str("mode", ""), "rr");
            }),
        },
        RunConfig::new()
            .seed(99)
            .timeout_cycles(500)
            .drain_cycles(2)
            .knob_int("depth", 16)
            .knob_bool("fast", true)
            .knob_str("mode", "rr"),
    );
    assert!(result.passed, "{}", result.report);
    let knobs = Knobs::new()
        .with_int("a", 1)
        .with_bool("b", true)
        .with_str("c", "x");
    assert!(knobs.is_set("a") && knobs.is_set("b") && knobs.is_set("c"));
}

// ---------- traced run ----------

#[test]
fn traced_run_produces_fst_artifact() {
    let mut sim = Sim::new();
    let sink = sim.add_named("sink", Sink::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &sink, Sink::recv_ref());
    let ext = sim.declare_external(&prod);
    sim.elaborate().unwrap();
    struct Env {
        ext: ratchet::ExternalId,
        prod: Caller<u64, ()>,
    }
    impl Component for Env {
        fn run(&mut self, ctx: &Ctx) {
            let prod = self.prod.clone();
            let ctx = ctx.clone();
            ctx.clone().spawn_interface("driver", self.ext, async move {
                let _guard = ctx.raise_objection("driving");
                for v in [1u64, 2, 3] {
                    while !prod.rdy() {
                        ctx.next_cycle().await;
                    }
                    prod.call(v);
                    ctx.next_cycle().await;
                }
            });
        }
    }
    let path = std::env::temp_dir().join("ratchet_verify_traced_test.fst");
    let traced = run_test_traced(
        "traced",
        &mut sim,
        Env { ext, prod },
        RunConfig::new().drain_cycles(3),
        &path,
    )
    .expect("traced run");
    assert!(traced.result.passed, "{}", traced.result.report);
    assert!(traced.trace_bytes > 0, "FST artifact non-empty");
    assert_eq!(sink.borrow().count, 3);
    let _ = std::fs::remove_file(&path);
}

// ---------- declarative CRG stimulus (feature crg) ----------

#[cfg(feature = "crg")]
fn crg_packet_generator(seed: u64) -> CrgGenerator<(u64, u64)> {
    use ratchet_verify::crg::{cmp, implies, Expr, RandVar, Randomizer};
    let mut r = Randomizer::new(seed);
    let a = RandVar::bv_range("a", 8, 0, 15);
    let b = RandVar::bv_range("b", 8, 0, 15);
    r.add_var(a.clone());
    r.add_var(b.clone());
    r.add_hard(
        "sum",
        Expr::ule(
            Expr::add(Expr::bv_var("a", 8), Expr::bv_var("b", 8)),
            Expr::bv(20, 8),
        ),
    );
    r.add_hard("impl", implies(cmp(&a, ">=", 10), cmp(&b, ">=", 4)));
    CrgGenerator::new(r, |sample| (sample["a"] as u64, sample["b"] as u64))
}

#[cfg(feature = "crg")]
#[test]
fn crg_generator_constraints_hold_and_replay() {
    if !ratchet_formal::solver_gate("crg_generator") {
        return;
    }
    let mut g1 = crg_packet_generator(42);
    let mut g2 = crg_packet_generator(42);
    let mut rng = Rng::new(1);
    for _ in 0..50 {
        let (a, b) = g1.gen(&mut rng);
        assert_eq!((a, b), g2.gen(&mut rng), "same seed replays");
        assert!(a + b <= 20, "hard constraint: {a}+{b}");
        if a >= 10 {
            assert!(b >= 4, "implication constraint");
        }
    }
}

#[cfg(feature = "crg")]
#[test]
fn crg_generator_inline_constraints_and_sequence() {
    if !ratchet_formal::solver_gate("crg_inline_sequence") {
        return;
    }
    use ratchet_verify::crg::{cmp, RandVar};
    let a = RandVar::bv_range("a", 8, 0, 15);
    let mut gen = Some(crg_packet_generator(7).with_inline("small_a", cmp(&a, "<=", 3)));
    let got = Rc::new(RefCell::new(Vec::new()));
    let got2 = got.clone();
    let result = run_with(
        "crg_seq",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let seqr = Sequencer::<(u64, u64)>::new("seqr");
                let mut gen = gen.take().expect("run once");
                ctx.start_sequence(
                    "crg_items",
                    gen_seq(10, move |rng: &mut Rng| gen.gen(rng)),
                    seqr.clone(),
                );
                let port = seqr.port();
                let got = got2.clone();
                let ctx = ctx.clone();
                ctx.clone().spawn("driver", async move {
                    let _guard = ctx.raise_objection("driving");
                    for _ in 0..10 {
                        let item = port.get_next_item().await;
                        got.borrow_mut().push(item.req);
                        port.item_done(item.id, item.req);
                    }
                });
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(got.borrow().len(), 10);
    assert!(
        got.borrow().iter().all(|(a, b)| *a <= 3 && a + b <= 20),
        "inline + hard constraints: {:?}",
        got.borrow()
    );
}

#[cfg(feature = "crg")]
#[test]
fn crg_generator_unsat_is_named_error() {
    if !ratchet_formal::solver_gate("crg_unsat") {
        return;
    }
    use ratchet_verify::crg::{cmp, RandVar, Randomizer};
    let mut r = Randomizer::new(1);
    let a = RandVar::bv_range("a", 8, 0, 15);
    r.add_var(a.clone());
    r.add_hard("too_big", cmp(&a, ">", 100));
    let mut gen = CrgGenerator::new(r, |sample| sample["a"]);
    let err = gen.try_gen().expect_err("contradiction must error");
    assert!(!format!("{err}").is_empty());
}

// ---------- RAL ----------

fn ral_test_block() -> RegBlock {
    RegBlock::new("top", 0x1000)
        .reg(Register::new(
            "CTRL",
            0x00,
            vec![
                Field::new("enable", 0, 1, Access::Rw, 0),
                Field::new("mode", 1, 2, Access::Rw, 1),
                Field::new("busy", 3, 1, Access::Ro, 0),
                Field::new("kick", 4, 1, Access::Wo, 0),
            ],
        ))
        .reg(Register::new(
            "STATUS",
            0x04,
            vec![
                Field::new("irq", 0, 1, Access::W1c, 0).no_check(),
                Field::new("sticky", 1, 1, Access::Rc, 0),
            ],
        ))
        .block(RegBlock::new("sub", 0x100).reg(Register::new(
            "SCRATCH",
            0x00,
            vec![Field::new("data", 0, 32, Access::Rw, 0xdead)],
        )))
}

#[test]
fn ral_model_paths_desired_mirrored() {
    let mut block = ral_test_block();
    assert_eq!(
        block.register_map(),
        vec![
            ("CTRL".to_string(), 0x1000),
            ("STATUS".to_string(), 0x1004),
            ("sub.SCRATCH".to_string(), 0x1100),
        ]
    );
    let (reg, addr) = block.find_mut("CTRL").unwrap();
    assert_eq!(addr, 0x1000);
    assert_eq!(reg.reset_value(), 0b010);
    reg.set_field("enable", 1);
    assert_eq!(reg.get_field("enable"), 1);
    assert_ne!(reg.desired(), reg.mirrored());
    let (reg, _) = block.find_mut("sub.SCRATCH").unwrap();
    assert_eq!(reg.mirrored(), 0xdead);
}

#[test]
fn ral_access_semantics_predict() {
    let mut block = ral_test_block();
    let (ctrl, _) = block.find_mut("CTRL").unwrap();
    // Write enable=1, mode=3, busy=1 (RO ignored), kick=1 (WO).
    ctrl.predict_write(0b11111, 0xff);
    assert_eq!(ctrl.mirrored_field("enable"), 1);
    assert_eq!(ctrl.mirrored_field("mode"), 3);
    assert_eq!(ctrl.mirrored_field("busy"), 0, "RO write ignored");
    assert_eq!(ctrl.mirrored_field("kick"), 1);
    // Read: busy hw=1 updates mirror, kick reads 0, rest match.
    let errors = ctrl.predict_read(0b01111);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(ctrl.mirrored_field("busy"), 1);
    // Mismatch named per field.
    let errors = ctrl.predict_read(0b01001);
    assert_eq!(errors.len(), 1);
    assert!(errors[0].contains("CTRL.mode"), "{errors:?}");

    let (status, _) = block.find_mut("STATUS").unwrap();
    status.predict_read(0b11); // irq hw-set (no_check), sticky set
    assert_eq!(status.mirrored_field("sticky"), 0, "RC clears after read");
    assert_eq!(status.mirrored_field("irq"), 1, "no_check follows hw");
    status.predict_write(0b01, 0xff); // W1C irq (already 0 in mirror)
    status.predict_read(0b01);
    assert_eq!(status.mirrored_field("irq"), 1, "no_check follows hw");
    status.predict_write(0b01, 0xff);
    assert_eq!(status.mirrored_field("irq"), 0, "W1C clears");
    status.predict_write(0b00, 0xff);
    assert_eq!(status.mirrored_field("irq"), 0);
}

#[test]
fn ral_predictor_and_backdoor() {
    let block = Rc::new(RefCell::new(ral_test_block()));
    let predictor = Rc::new(RefCell::new(RalPredictor::new(block.clone())));
    let result = run_with(
        "ral_predictor",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let port = AnalysisPort::<(BusAccess, BusRsp)>::new();
                RalPredictor::attach(&predictor, ctx, &port);
                port.write(&(BusAccess::write(0x1000, 0b101), BusRsp::ok(0)));
                port.write(&(BusAccess::read(0x1000), BusRsp::ok(0b101)));
                assert_eq!(predictor.borrow().accesses, 2);
                assert_eq!(predictor.borrow().read_errors, 0);
                // Backdoor peek matches mirror; poke updates it.
                let mut hw = std::collections::BTreeMap::from([
                    (0x1000u64, 0b101u64),
                    (0x1004, 0),
                    (0x1100, 0xdead),
                ]);
                let errors = block
                    .borrow()
                    .check_backdoor(ctx, &mut |a| *hw.get(&a).unwrap_or(&0));
                assert_eq!(errors, 0);
                block.borrow_mut().poke("sub.SCRATCH", 0x1234, &mut |a, v| {
                    hw.insert(a, v);
                });
                assert_eq!(hw[&0x1100], 0x1234);
                assert_eq!(
                    block.borrow().find("sub.SCRATCH").unwrap().0.mirrored(),
                    0x1234
                );
            }),
        },
    );
    assert!(result.passed, "{}", result.report);
}

#[test]
fn ral_randomize_desired_respects_access() {
    let mut block = ral_test_block();
    let mut rng = Rng::new(9);
    for _ in 0..50 {
        block.randomize_desired(&mut rng);
        let (ctrl, _) = block.find("CTRL").unwrap();
        assert_eq!(ctrl.get_field("busy"), 0, "RO not randomized");
    }
}

#[test]
fn ral_predictor_read_mismatch_fails() {
    let block = Rc::new(RefCell::new(ral_test_block()));
    let predictor = Rc::new(RefCell::new(RalPredictor::new(block)));
    let result = run_with(
        "ral_predictor_bad",
        FnComponent {
            f: Some(move |ctx: &Ctx| {
                let port = AnalysisPort::<(BusAccess, BusRsp)>::new();
                RalPredictor::attach(&predictor, ctx, &port);
                // CTRL mirrored mode=1 (reset); read mode=0.
                port.write(&(BusAccess::read(0x1000), BusRsp::ok(0)));
                assert_eq!(predictor.borrow().read_errors, 1);
            }),
        },
    );
    assert!(!result.passed, "{}", result.report);
    assert!(result.report.contains("CTRL.mode"), "{}", result.report);
}

#[test]
#[should_panic(expected = "overlaps")]
fn ral_overlapping_fields_rejected_even_with_zero_reset() {
    let _ = Register::new(
        "R",
        0,
        vec![
            Field::new("a", 0, 4, Access::Rw, 0),
            Field::new("b", 2, 4, Access::Rw, 0),
        ],
    );
}

#[test]
fn ral_w1c_write_preserves_pending_desired_and_write_value_sanitizes() {
    // Mixed register: RW config + W1C irq in the same register.
    let mut reg = Register::new(
        "MIX",
        0,
        vec![
            Field::new("mode", 0, 2, Access::Rw, 0),
            Field::new("irq", 2, 1, Access::W1c, 0).no_check(),
        ],
    );
    reg.predict_read(0b100); // hw sets irq
    assert_eq!(reg.mirrored_field("irq"), 1);
    reg.set_field("mode", 3); // pending desired, not yet updated
    // A desired write must not carry the mirrored irq bit back
    // as a W1C clear.
    assert_eq!(reg.write_value(), 0b011);
    reg.predict_write(0b100, 0xff); // explicit W1C clear
    assert_eq!(reg.mirrored_field("irq"), 0);
    assert_eq!(reg.get_field("mode"), 3, "pending desired preserved");
}

// ---------- runtime sub-phases + jump ----------

#[test]
fn runtime_subphases_run_in_uvm_order() {
    struct Order(Rc<RefCell<Vec<&'static str>>>);
    impl Component for Order {
        fn runtime_phase(&mut self, ctx: &Ctx, phase: RuntimePhase) {
            assert_eq!(ctx.phase(), phase);
            self.0.borrow_mut().push(phase.name());
        }
        fn run(&mut self, _ctx: &Ctx) {
            self.0.borrow_mut().push("main");
        }
    }
    let seen = Rc::new(RefCell::new(Vec::new()));
    let mut sim = empty_sim();
    let result = run_test(
        "phase_order",
        &mut sim,
        Order(seen.clone()),
        RunConfig::default(),
    );
    assert!(result.passed, "{}", result.report);
    let names: Vec<&str> = RuntimePhase::ALL.iter().map(|p| p.name()).collect();
    assert_eq!(*seen.borrow(), names);
}

#[test]
fn phase_waits_for_its_own_objections() {
    struct Env(Rc<RefCell<Vec<&'static str>>>);
    impl Component for Env {
        fn runtime_phase(&mut self, ctx: &Ctx, phase: RuntimePhase) {
            self.0.borrow_mut().push(phase.name());
            if phase == RuntimePhase::Configure {
                let seen = self.0.clone();
                let ctx2 = ctx.clone();
                ctx.spawn("cfg", async move {
                    let _g = ctx2.raise_objection("cfg seq");
                    ctx2.next_cycle().await;
                    ctx2.next_cycle().await;
                    seen.borrow_mut().push("cfg_done");
                });
            }
        }
        fn run(&mut self, _ctx: &Ctx) {
            self.0.borrow_mut().push("main");
        }
    }
    let seen = Rc::new(RefCell::new(Vec::new()));
    let mut sim = empty_sim();
    let result = run_test("phase_obj", &mut sim, Env(seen.clone()), RunConfig::default());
    assert!(result.passed, "{}", result.report);
    let v = seen.borrow();
    let cfg_done = v.iter().position(|x| *x == "cfg_done").unwrap();
    let post = v.iter().position(|x| *x == "post_configure").unwrap();
    assert!(cfg_done < post, "configure drained before post_configure: {v:?}");
}

#[test]
fn phase_jump_back_reruns_reset_and_main() {
    // hw_reset_test shape: first Main jumps back to Reset;
    // second Main completes. run() must be called again.
    struct Env {
        seen: Rc<RefCell<Vec<&'static str>>>,
        mains: Rc<RefCell<usize>>,
    }
    impl Component for Env {
        fn runtime_phase(&mut self, _ctx: &Ctx, phase: RuntimePhase) {
            self.seen.borrow_mut().push(phase.name());
        }
        fn run(&mut self, ctx: &Ctx) {
            *self.mains.borrow_mut() += 1;
            self.seen.borrow_mut().push("main");
            if *self.mains.borrow() == 1 {
                let ctx2 = ctx.clone();
                ctx.spawn("jumper", async move {
                    let _g = ctx2.raise_objection("before jump");
                    ctx2.next_cycle().await;
                    ctx2.jump_to(RuntimePhase::Reset);
                });
            }
        }
    }
    let seen = Rc::new(RefCell::new(Vec::new()));
    let mains = Rc::new(RefCell::new(0));
    let mut sim = empty_sim();
    let result = run_test(
        "jump_back",
        &mut sim,
        Env {
            seen: seen.clone(),
            mains: mains.clone(),
        },
        RunConfig::default(),
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*mains.borrow(), 2);
    let v = seen.borrow();
    assert_eq!(v.iter().filter(|x| **x == "reset").count(), 2, "{v:?}");
    assert!(result.report.contains("phase jump: main -> reset"), "{}", result.report);
}

#[test]
fn phase_jump_forward_skips_and_limit_errors() {
    struct Skip;
    impl Component for Skip {
        fn runtime_phase(&mut self, ctx: &Ctx, phase: RuntimePhase) {
            if phase == RuntimePhase::Configure {
                ctx.jump_to(RuntimePhase::Shutdown);
            }
        }
        fn run(&mut self, ctx: &Ctx) {
            ctx.error("main must be skipped");
        }
    }
    let mut sim = empty_sim();
    let result = run_test("jump_fwd", &mut sim, Skip, RunConfig::default());
    assert!(result.passed, "{}", result.report);

    struct Loop;
    impl Component for Loop {
        fn run(&mut self, ctx: &Ctx) {
            ctx.jump_to(RuntimePhase::Main);
        }
    }
    let mut sim = empty_sim();
    let result = run_test(
        "jump_loop",
        &mut sim,
        Loop,
        RunConfig::new().max_phase_jumps(3),
    );
    assert!(!result.passed, "{}", result.report);
    assert!(
        result.report.contains("phase jump limit exceeded"),
        "{}",
        result.report
    );
}
