//! Portfolio parallelism gates: concurrent engine legs and
//! batch queries under a bounded worker budget, verdict
//! semantics identical to sequential discharge.
//!
//! Overlap is proven by barrier fake solvers (a leg answers
//! SAT only when its peers are simultaneously in flight),
//! not by wall-clock speedup. The budget bound is proven by
//! a concurrency counter inside the fake solver.

use ratchet_formal::smt::{Expr, Query};
use ratchet_formal::{
    solver_gate, AgreementPolicy, EngineConfig, EngineKind, ProofCache, SolverConfig,
};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ratchet-portfolio-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

/// Fake SMT-LIB solver. Capability probes answer by shape.
/// Real queries follow MODE:
/// - `barrier<N>w<secs>`: write an arrival marker, answer
///   SAT only if N arrivals coexist within the wait (the
///   first observer releases the rest), else Unknown and
///   the marker is withdrawn.
///   Sequential discharge can never satisfy N > 1.
/// - `sat` / `unsat` / `unknown`: scripted verdict, optional
///   `sleep<secs>` prefix delay.
/// - `track`: record max concurrent invocations in DIR/max,
///   sleep briefly, answer SAT.
fn write_fake_solver(dir: &PathBuf, name: &str, mode: &str) -> PathBuf {
    let path = dir.join(name);
    let script = format!(
        r#"#!/usr/bin/env python3
import fcntl, os, re, sys, time
MODE = {mode:?}
DIR = {dir:?}
if "--version" in sys.argv:
    print("fake 1.0")
    sys.exit(0)
text = sys.stdin.read()
def sat(value=3):
    print("sat")
    print("(")
    print(f"(define-fun x () (_ BitVec 8) (_ bv{{value}} 8))")
    print(")")
def unsat():
    print("unsat")
if "FloatingPoint" in text:
    unsat() if "+zero" in text else sat()
elif "probe_is_" in text:
    unsat()
elif "ProbeList" in text:
    unsat() if "bv8" in text else sat()
elif "probe_j" in text:
    sat()
elif "probe_i" in text:
    unsat()
elif "probe_x" in text or "probe_y" in text:
    unsat() if ("bv4" in text or "< probe_y" in text) else sat()
else:
    m = re.search(r"bv(\d+) 8", text)
    value = int(m.group(1)) if m else 3
    mode = MODE
    if mode.startswith("sleep"):
        secs, mode = mode[5:].split(":", 1)
        time.sleep(float(secs))
    if mode.startswith("barrier"):
        # barrier<N>w<secs>: SAT only if N arrivals coexist.
        # The first to observe N creates the release file so
        # peers still polling also pass; a lone arrival
        # removes its marker on timeout, so a later
        # sequential leg cannot count it.
        need_s, wait_s = mode[7:].split("w", 1)
        need, wait = int(need_s), float(wait_s)
        marker = os.path.join(DIR, f"arrive-{{os.getpid()}}")
        release = os.path.join(DIR, "release")
        open(marker, "w").close()
        deadline = time.time() + wait
        ok = False
        while time.time() < deadline:
            if os.path.exists(release):
                ok = True
                break
            if len([f for f in os.listdir(DIR) if f.startswith("arrive-")]) >= need:
                open(release, "w").close()
                ok = True
                break
            time.sleep(0.02)
        if not ok:
            os.remove(marker)
        sat(value) if ok else print("unknown")
    elif mode == "track":
        lock = open(os.path.join(DIR, "lock"), "a+")
        def bump(delta):
            fcntl.flock(lock, fcntl.LOCK_EX)
            cur = 0
            p = os.path.join(DIR, "cur")
            if os.path.exists(p):
                cur = int(open(p).read() or 0)
            cur += delta
            open(p, "w").write(str(cur))
            if delta > 0:
                mp = os.path.join(DIR, "max")
                prev = int(open(mp).read() or 0) if os.path.exists(mp) else 0
                open(mp, "w").write(str(max(prev, cur)))
            fcntl.flock(lock, fcntl.LOCK_UN)
        bump(1)
        time.sleep(0.4)
        bump(-1)
        sat(value)
    elif mode == "sat":
        sat(value)
    elif mode == "unsat":
        unsat()
    else:
        print("unknown")
"#,
        dir = dir.to_string_lossy().to_string()
    );
    std::fs::write(&path, script).expect("fake solver");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))
            .expect("chmod fake solver");
    }
    path
}

fn cfg(engines: Vec<(EngineKind, &PathBuf)>, workers: usize) -> SolverConfig {
    let policy = if engines.len() == 1 {
        AgreementPolicy::SingleEngine
    } else {
        AgreementPolicy::PairRequired
    };
    SolverConfig {
        engines: engines
            .into_iter()
            .map(|(kind, program)| {
                EngineConfig::with_program(kind, program.to_string_lossy().to_string())
            })
            .collect(),
        timeout: Duration::from_secs(30),
        policy,
        proof_cache: None,
        portfolio_workers: workers,
    }
}

fn bv_query(value: u128) -> Query {
    let mut q = Query::new();
    q.assert(Expr::eq(Expr::bv_var("x", 8), Expr::bv(value, 8)));
    q
}

#[test]
fn portfolio_env_parse_and_refusals() {
    let from = |pairs: &[(&str, &str)]| {
        let map: BTreeMap<String, String> = pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        SolverConfig::from_env_map(&|k| map.get(k).cloned())
    };
    assert_eq!(from(&[]).expect("default").portfolio_workers, 1);
    let c = from(&[("RATCHET_FORMAL_PORTFOLIO_WORKERS", "4")]).expect("workers");
    assert_eq!(c.portfolio_workers, 4);
    assert!(c.describe().contains("portfolio 4 workers"), "{}", c.describe());
    for bad in ["0", "65", "many", "-1"] {
        let e = from(&[("RATCHET_FORMAL_PORTFOLIO_WORKERS", bad)]).unwrap_err();
        assert!(e.contains("portfolio") || e.contains("PORTFOLIO"), "{bad}: {e}");
    }
    // Hand-built zero budget refuses at discharge shape check.
    let e = SolverConfig::default_pair()
        .with_portfolio_workers(0)
        .check(&bv_query(3))
        .unwrap_err();
    assert!(e.contains("portfolio workers 0"), "{e}");
}

#[test]
fn portfolio_legs_actually_overlap_and_match_sequential() {
    // Barrier-2 fake pair: SAT only if both legs in flight.
    let dir = temp_dir("legs");
    let a = write_fake_solver(&dir, "fake-z3", "barrier2w60");
    let b = write_fake_solver(&dir, "fake-cvc5", "barrier2w60");
    let parallel = cfg(
        vec![(EngineKind::Z3, &a), (EngineKind::Cvc5, &b)],
        2,
    );
    let rs = parallel.check(&bv_query(3)).expect("parallel discharge");
    assert_eq!(rs.len(), 2);
    assert!(rs.iter().all(|r| r.is_sat()), "legs overlapped: {rs:?}");
    assert_eq!(rs[0].solver, "z3");
    assert_eq!(rs[1].solver, "cvc5");
    assert_eq!(SolverConfig::agreed_verdict(&rs), Some(true));

    // Mutation control: the same barrier under sequential
    // discharge can never be satisfied -- legs time out of
    // the barrier wait as Unknown, never a counted verdict.
    let dir2 = temp_dir("legs-seq");
    let a2 = write_fake_solver(&dir2, "fake-z3", "barrier2w2");
    let b2 = write_fake_solver(&dir2, "fake-cvc5", "barrier2w2");
    let sequential = cfg(
        vec![(EngineKind::Z3, &a2), (EngineKind::Cvc5, &b2)],
        1,
    );
    let rs = sequential.check(&bv_query(3)).expect("sequential discharge");
    assert!(rs.iter().all(|r| !r.is_sat() && !r.is_unsat()), "{rs:?}");
    assert_eq!(SolverConfig::agreed_verdict(&rs), None);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir2);
}

#[test]
fn portfolio_awaits_all_legs_disagreement_still_hard_fails() {
    // Two fast SAT legs + one slow UNSAT leg: an early-cancel
    // portfolio would count the agreeing pair and never see
    // the disagreement. Await-all must hard-fail, exactly as
    // sequential does.
    let dir = temp_dir("disagree");
    let a = write_fake_solver(&dir, "fake-z3", "sat");
    let b = write_fake_solver(&dir, "fake-cvc5", "sat");
    let c = write_fake_solver(&dir, "fake-bitwuzla", "sleep0.5:unsat");
    for workers in [1, 3] {
        let config = cfg(
            vec![
                (EngineKind::Z3, &a),
                (EngineKind::Cvc5, &b),
                (EngineKind::Bitwuzla, &c),
            ],
            workers,
        );
        let e = config.check(&bv_query(3)).unwrap_err();
        assert!(e.contains("disagreement"), "workers={workers}: {e}");
    }
    // Unknown leg neither counts nor vetoes, in parallel too.
    let u = write_fake_solver(&dir, "fake-yices", "unknown");
    let config = cfg(
        vec![
            (EngineKind::Z3, &a),
            (EngineKind::Cvc5, &b),
            (EngineKind::Yices, &u),
        ],
        3,
    );
    let rs = config.check(&bv_query(3)).expect("unknown leg");
    assert_eq!(SolverConfig::agreed_verdict(&rs), Some(true), "{rs:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn portfolio_batch_queries_overlap_bounded_and_ordered() {
    // Barrier-3 across batch queries, single engine.
    let dir = temp_dir("batch");
    let a = write_fake_solver(&dir, "fake-z3", "barrier3w60");
    let queries: Vec<Query> = (0..3).map(|i| bv_query(10 + i)).collect();
    let parallel = cfg(vec![(EngineKind::Z3, &a)], 3);
    let out = parallel.check_many(&queries).expect("batch");
    assert_eq!(out.len(), 3);
    for (i, rs) in out.iter().enumerate() {
        assert!(rs[0].is_sat(), "query {i} overlapped: {rs:?}");
        // Model value proves result i answers query i,
        // regardless of completion order.
        assert_eq!(rs[0].model().and_then(|m| m.get("x")), Some(&(10 + i as u128)));
    }
    // Sequential batch: barrier unsatisfiable, all Unknown.
    let dir2 = temp_dir("batch-seq");
    let a2 = write_fake_solver(&dir2, "fake-z3", "barrier3w2");
    let sequential = cfg(vec![(EngineKind::Z3, &a2)], 1);
    let out = sequential.check_many(&queries).expect("seq batch");
    assert!(out.iter().all(|rs| !rs[0].is_sat()), "{out:?}");

    // Budget bound: 6 queries, 2 workers, concurrency
    // counter inside the solver reaches exactly 2.
    let dir3 = temp_dir("bound");
    let a3 = write_fake_solver(&dir3, "fake-z3", "track");
    let queries: Vec<Query> = (0..6).map(|i| bv_query(i)).collect();
    let bounded = cfg(vec![(EngineKind::Z3, &a3)], 2);
    let out = bounded.check_many(&queries).expect("bounded batch");
    assert!(out.iter().all(|rs| rs[0].is_sat()), "{out:?}");
    let max: usize = std::fs::read_to_string(dir3.join("max"))
        .expect("max counter")
        .trim()
        .parse()
        .expect("max number");
    assert_eq!(max, 2, "budget respected and used");
    // Empty batch is empty, not an error.
    assert!(bounded.check_many(&[]).expect("empty").is_empty());
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir2);
    let _ = std::fs::remove_dir_all(&dir3);
}

#[test]
fn portfolio_with_proof_cache_and_real_pair_differential() {
    // Cache legs stay cached under portfolio; fresh legs
    // store definite verdicts for the next discharge.
    let dir = temp_dir("cache");
    let a = write_fake_solver(&dir, "fake-z3", "sat");
    let b = write_fake_solver(&dir, "fake-cvc5", "sat");
    let config = cfg(vec![(EngineKind::Z3, &a), (EngineKind::Cvc5, &b)], 2)
        .with_proof_cache(ProofCache::memory_only());
    let rs = config.check(&bv_query(3)).expect("fresh");
    assert!(rs.iter().all(|r| r.is_sat() && !r.cached), "{rs:?}");
    let rs = config.check(&bv_query(3)).expect("cached");
    assert!(rs.iter().all(|r| r.is_sat() && r.cached), "{rs:?}");
    let _ = std::fs::remove_dir_all(&dir);

    if !solver_gate("portfolio_real_pair") {
        return;
    }
    // Differential: real pair, sequential vs portfolio,
    // verdicts and order identical on SAT/UNSAT/LIA/batch.
    let seq = SolverConfig::from_env().expect("env config");
    let par = seq.clone().with_portfolio_workers(2);
    let mut unsat = Query::new();
    unsat.assert(Expr::eq(Expr::bv_var("x", 8), Expr::bv(3, 8)));
    unsat.assert(Expr::eq(Expr::bv_var("x", 8), Expr::bv(4, 8)));
    let mut lia = Query::new();
    lia.assert(Expr::ugt(Expr::int_var("y"), Expr::int(3)));
    for q in [bv_query(3), unsat, lia] {
        let a = seq.check(&q).expect("sequential");
        let b = par.check(&q).expect("portfolio");
        assert_eq!(a.len(), b.len());
        for (x, y) in a.iter().zip(&b) {
            assert_eq!(x.solver, y.solver);
            assert_eq!(x.is_sat(), y.is_sat(), "{x:?} vs {y:?}");
            assert_eq!(x.is_unsat(), y.is_unsat(), "{x:?} vs {y:?}");
        }
        assert_eq!(
            SolverConfig::agreed_verdict(&a),
            SolverConfig::agreed_verdict(&b)
        );
    }
    let queries: Vec<Query> = (0..4).map(|i| bv_query(20 + i)).collect();
    let out = par.check_many(&queries).expect("real batch");
    assert!(out.iter().all(|rs| SolverConfig::agreed_verdict(rs) == Some(true)));
}
