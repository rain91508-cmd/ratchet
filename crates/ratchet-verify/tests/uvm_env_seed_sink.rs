//! Env composition, seed discipline, capped-sink truncation.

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
fn run_fn(name: &str, f: impl FnMut(&Ctx) + 'static) -> TestResult {
    let mut sim = empty_sim();
    run_test(
        name,
        &mut sim,
        FnComponent { f: Some(f) },
        RunConfig::new().timeout_cycles(1000),
    )
}

// ---------- env composition ----------

#[derive(Default)]
struct PhaseLog {
    entries: Rc<RefCell<Vec<String>>>,
}
impl Component for PhaseLog {
    fn build(&mut self, ctx: &Ctx, _children: &mut Children) {
        self.entries
            .borrow_mut()
            .push(format!("build {}", ctx.path()));
    }
    fn connect(&mut self, ctx: &Ctx) {
        self.entries
            .borrow_mut()
            .push(format!("connect {}", ctx.path()));
    }
    fn run(&mut self, ctx: &Ctx) {
        self.entries
            .borrow_mut()
            .push(format!("run {}", ctx.path()));
    }
    fn check(&mut self, ctx: &Ctx) {
        self.entries
            .borrow_mut()
            .push(format!("check {}", ctx.path()));
    }
}

#[test]
fn env_composes_subenvs_with_paths_and_phases() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mk = || PhaseLog {
        entries: log.clone(),
    };
    // Nested Env + indexed family: 4 sub-envs, all real Components.
    let env = Env::new().add("dtlb", mk()).add(
        "mem",
        Env::new()
            .add("l1d", mk())
            .add_indexed("lane", [mk(), mk()]),
    );
    assert_eq!(env.names(), vec!["dtlb", "mem"]);
    let mut sim = empty_sim();
    let result = run_test("top", &mut sim, env, RunConfig::new().timeout_cycles(100));
    assert!(result.passed, "{}", result.report);
    let entries = log.borrow();
    for path in ["top.dtlb", "top.mem.l1d", "top.mem.lane0", "top.mem.lane1"] {
        for phase in ["build", "connect", "run", "check"] {
            assert!(
                entries.contains(&format!("{phase} {path}")),
                "missing {phase} {path}: {entries:?}"
            );
        }
    }
    // connect/check bottom-up: children before... leaves recorded.
    let pos = |s: &str| entries.iter().position(|e| e == s).unwrap();
    assert!(pos("build top.dtlb") < pos("run top.dtlb"));
}

#[test]
fn env_duplicate_and_dotted_names_named_error() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mk = || PhaseLog {
        entries: log.clone(),
    };
    let env = Env::new()
        .add("agent", mk())
        .add("agent", mk())
        .add("bad.name", mk());
    let mut sim = empty_sim();
    let result = run_test("dup", &mut sim, env, RunConfig::new().timeout_cycles(100));
    assert!(!result.passed);
    assert!(
        result.report.contains("duplicate child name \"agent\""),
        "{}",
        result.report
    );
    assert!(result.report.contains("dot-free"), "{}", result.report);
    // First registration still ran; duplicates skipped, not aliased.
    let runs = log
        .borrow()
        .iter()
        .filter(|e| e.as_str() == "run dup.agent")
        .count();
    assert_eq!(runs, 1);
}

#[test]
fn scoped_rng_independent_per_subenv_stable_under_siblings() {
    // Same stream name, different sub-env paths: independent.
    // Same path+stream: replay-identical. Adding a sibling does
    // not reshuffle (fork is by name, not draw order).
    let mk = |draws: Rc<RefCell<Vec<(String, u64)>>>| FnComponent {
        f: Some(move |ctx: &Ctx| {
            let v = ctx.rng_scoped("stim").next_u64();
            draws.borrow_mut().push((ctx.path().to_string(), v));
        }),
    };
    let run = |extra: bool| {
        let draws = Rc::new(RefCell::new(Vec::new()));
        let mut env = Env::new()
            .add("a", mk(draws.clone()))
            .add("b", mk(draws.clone()));
        if extra {
            env = env.add("c", mk(draws.clone()));
        }
        let mut sim = empty_sim();
        let r = run_test(
            "scoped",
            &mut sim,
            env,
            RunConfig::new().seed(7).timeout_cycles(100),
        );
        assert!(r.passed, "{}", r.report);
        let v = draws.borrow().clone();
        v
    };
    let two = run(false);
    let three = run(true);
    assert_ne!(two[0].1, two[1].1, "sub-env streams must differ");
    assert_eq!(two, three[..2], "sibling addition reshuffled streams");
    // Unscoped rng() is the legacy identical stream (documented).
    let result = run_fn("unscoped", |ctx| {
        assert_eq!(
            ctx.child("x").rng("s").next_u64(),
            ctx.child("y").rng("s").next_u64()
        );
        assert_ne!(
            ctx.child("x").rng_scoped("s").next_u64(),
            ctx.child("y").rng_scoped("s").next_u64()
        );
    });
    assert!(result.passed, "{}", result.report);
}

#[test]
fn scoped_knob_per_subenv() {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let mk = |seen: Rc<RefCell<Vec<u64>>>| FnComponent {
        f: Some(move |ctx: &Ctx| {
            seen.borrow_mut().push(ctx.knob_u64_scoped("depth", 4));
        }),
    };
    let env = Env::new()
        .add("a", mk(seen.clone()))
        .add("b", mk(seen.clone()));
    let mut sim = empty_sim();
    let result = run_test(
        "knobs",
        &mut sim,
        env,
        RunConfig::new()
            .timeout_cycles(100)
            .knob_int("knobs.a.depth", 16),
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(*seen.borrow(), vec![16, 4]);
}

// ---------- seed discipline ----------

#[test]
fn seed_in_result_and_replay_line() {
    let mut sim = empty_sim();
    let result = run_test(
        "seeded",
        &mut sim,
        FnComponent {
            f: Some(|_: &Ctx| {}),
        },
        RunConfig::new().seed(0xC0FFEE).timeout_cycles(100),
    );
    assert!(result.passed, "{}", result.report);
    assert_eq!(result.seed, 0xC0FFEE);
    assert!(
        result
            .report
            .contains("replay: RATCHET_VERIFY_SEED=12648430"),
        "{}",
        result.report
    );
}

#[test]
fn seed_cli_and_env_override_parse() {
    let args: Vec<String> = ["--seed=0x2a", "--knob", "x=1"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert_eq!(parse_seed_cli(&args).unwrap(), Some(42));
    let args: Vec<String> = ["--seed", "7"].iter().map(|s| s.to_string()).collect();
    assert_eq!(parse_seed_cli(&args).unwrap(), Some(7));
    assert_eq!(parse_seed_cli(&[]).unwrap(), None);
    let bad: Vec<String> = vec!["--seed=banana".to_string()];
    assert!(parse_seed_cli(&bad).unwrap_err().contains("banana"));
    let dup: Vec<String> = ["--seed=1", "--seed=2"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert!(parse_seed_cli(&dup).unwrap_err().contains("more than once"));
    let cfg = RunConfig::new().seed(1).seed_from_cli(&args).unwrap();
    assert_eq!(cfg.seed, 7);
    // Env override: set, apply, restore. Malformed is named.
    std::env::set_var("RATCHET_VERIFY_SEED", "0x63");
    assert_eq!(seed_override_from_env().unwrap(), Some(99));
    assert_eq!(RunConfig::new().seed(1).seed_from_env().unwrap().seed, 99);
    std::env::set_var("RATCHET_VERIFY_SEED", "nope");
    assert!(seed_override_from_env().unwrap_err().contains("nope"));
    std::env::remove_var("RATCHET_VERIFY_SEED");
    assert_eq!(seed_override_from_env().unwrap(), None);
}

#[test]
fn same_seed_replays_same_stimulus() {
    let run = |seed: u64| {
        let out = Rc::new(RefCell::new(Vec::new()));
        let o = out.clone();
        let mut sim = empty_sim();
        let r = run_test(
            "replay",
            &mut sim,
            FnComponent {
                f: Some(move |ctx: &Ctx| {
                    let mut rng = ctx.rng_scoped("stim");
                    for _ in 0..8 {
                        o.borrow_mut().push(rng.below(1000));
                    }
                }),
            },
            RunConfig::new().seed(seed).timeout_cycles(100),
        );
        assert!(r.passed, "{}", r.report);
        let v = out.borrow().clone();
        v
    };
    assert_eq!(run(42), run(42));
    assert_ne!(run(42), run(43));
}

// ---------- capped sink ----------

#[test]
fn capped_sink_overflow_named_error_not_silent() {
    let result = run_fn("capped", |ctx| {
        let sink = CappedSink::<u64>::new("vec_load", 3);
        sink.bind_ctx(ctx);
        for i in 0..5 {
            sink.push(i);
        }
        assert_eq!(sink.items(), vec![0, 1, 2]);
        assert_eq!(sink.seen(), 5);
        assert_eq!(sink.dropped(), 2);
        assert!(sink.overflowed());
        sink.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result
            .report
            .contains("capped sink vec_load overflow: cap 3 exceeded at item #4"),
        "{}",
        result.report
    );
    assert!(result.report.contains("truncated"), "{}", result.report);
}

#[test]
fn capped_sink_unbound_reports_at_check() {
    let result = run_fn("capped_unbound", |ctx| {
        let sink = CappedSink::<u64>::new("vrf_partial_write", 2);
        for i in 0..4 {
            assert_eq!(sink.push(i), i < 2);
        }
        sink.check(ctx);
    });
    assert!(!result.passed);
    assert!(
        result
            .report
            .contains("capped sink vrf_partial_write truncated: cap 2, 4 seen, 2 dropped"),
        "{}",
        result.report
    );
}

#[test]
fn capped_sink_drop_policies_count_and_warn() {
    let result = run_fn("capped_drop", |ctx| {
        let newest = CappedSink::<u64>::new("newest", 2).with_policy(OverflowPolicy::DropNewest);
        let oldest = CappedSink::<u64>::new("oldest", 2).with_policy(OverflowPolicy::DropOldest);
        for i in 0..4 {
            newest.push(i);
            assert!(oldest.push(i));
        }
        assert_eq!(newest.items(), vec![0, 1]);
        assert_eq!(oldest.items(), vec![2, 3]);
        assert_eq!(newest.dropped(), 2);
        assert_eq!(oldest.dropped(), 2);
        newest.check(ctx);
        oldest.check(ctx);
    });
    // Warnings, not errors: test passes but truncation is named.
    assert!(result.passed, "{}", result.report);
    assert_eq!(result.warnings, 2);
    assert!(result.report.contains("capped sink newest truncated"));
    assert!(result.report.contains("capped sink oldest truncated"));
}

#[test]
fn capped_sink_under_cap_clean_and_attach() {
    let result = run_fn("capped_ok", |ctx| {
        let sink = CappedSink::<u64>::new("ok", 8);
        let port = AnalysisPort::<u64>::new();
        sink.attach(&port);
        for i in 0..3 {
            port.write(&i);
        }
        assert_eq!(sink.items(), vec![0, 1, 2]);
        assert!(!sink.overflowed());
        sink.check(ctx);
    });
    assert!(result.passed, "{}", result.report);
    assert!(result.report.contains("cap 8 not reached"));
}

#[test]
fn spawn_capped_sink_monitors_overflow() {
    let result = run_fn("spawn_capped", |ctx| {
        let fifo = TlmFifo::<u64>::new("in");
        for i in 0..5 {
            fifo.try_put(i).unwrap();
        }
        let (stats, sink) = spawn_capped_sink(ctx, "collect", fifo, DelayPattern::none(), 3);
        let ctx2 = ctx.clone();
        ctx.clone().spawn("waiter", async move {
            let _g = ctx2.raise_objection("wait collect");
            for _ in 0..10 {
                ctx2.next_cycle().await;
                if stats.accepted() >= 5 {
                    break;
                }
            }
            assert_eq!(sink.items(), vec![0, 1, 2]);
            assert_eq!(sink.dropped(), 2);
            sink.check(&ctx2);
        });
    });
    assert!(!result.passed);
    assert!(
        result.report.contains("capped sink collect overflow"),
        "{}",
        result.report
    );
}
