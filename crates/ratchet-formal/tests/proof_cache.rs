//! Proof cache gates: definite per-engine verdicts reused
//! for the exact query text, Unknown never cached, pair
//! discipline unchanged, corrupt/stale entries are misses.
//!
//! Most legs run a fake solver script (counts query
//! invocations, scripted verdict + version) so cache hits
//! are proven by non-invocation, not by timing. One leg is
//! a differential against the real configured pair.

use ratchet_formal::smt::{Expr, Query, Verdict};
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
        "ratchet-proof-cache-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

/// Fake SMT-LIB solver: answers capability probes by shape,
/// otherwise returns the scripted mode and counts the
/// invocation. `--version` prints the scripted version.
fn write_fake_solver(dir: &PathBuf, name: &str, version: &str, mode: &str) -> PathBuf {
    let path = dir.join(name);
    let count = dir.join(format!("{name}.count"));
    let script = format!(
        r#"#!/usr/bin/env python3
import sys
VERSION = {version:?}
MODE = {mode:?}
COUNT = {count:?}
if "--version" in sys.argv:
    print(VERSION)
    sys.exit(0)
text = sys.stdin.read()
def sat():
    print("sat")
    print("(")
    print("(define-fun x () (_ BitVec 8) (_ bv3 8))")
    print(")")
def unsat():
    print("unsat")
if "FloatingPoint" in text:
    # FP capability probe (crate::float): SAT commutativity
    # leg, UNSAT signed-zero leg.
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
    with open(COUNT, "a") as f:
        f.write("q\n")
    if MODE == "sat":
        sat()
    elif MODE == "unsat":
        unsat()
    else:
        print("unknown")
"#,
        count = count.to_string_lossy().to_string()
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

fn invocations(dir: &PathBuf, name: &str) -> usize {
    std::fs::read_to_string(dir.join(format!("{name}.count")))
        .map(|s| s.lines().count())
        .unwrap_or(0)
}

fn bv_query(value: u128) -> Query {
    let mut q = Query::new();
    q.assert(Expr::eq(Expr::bv_var("x", 8), Expr::bv(value, 8)));
    q
}

fn single_cfg(program: &PathBuf, cache: ProofCache) -> SolverConfig {
    SolverConfig {
        engines: vec![EngineConfig::with_program(
            EngineKind::Z3,
            program.to_string_lossy().to_string(),
        )],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::SingleEngine,
        proof_cache: Some(cache),
        portfolio_workers: 1,
    }
}

#[test]
fn proof_cache_hit_skips_solver_and_changed_query_misses() {
    let dir = temp_dir("hit");
    let solver = write_fake_solver(&dir, "fake-z3", "fake 1.0", "sat");
    let cache = ProofCache::new(dir.join("cache"));
    let cfg = single_cfg(&solver, cache.clone());

    let rs = cfg.check(&bv_query(3)).expect("first discharge");
    assert!(rs[0].is_sat() && !rs[0].cached, "{rs:?}");
    assert_eq!(rs[0].model().and_then(|m| m.get("x")), Some(&3));
    assert_eq!(invocations(&dir, "fake-z3"), 1);

    // Same query: memory hit, solver not invoked, model
    // round-trips exactly.
    let rs = cfg.check(&bv_query(3)).expect("cached discharge");
    assert!(rs[0].is_sat() && rs[0].cached, "{rs:?}");
    assert_eq!(rs[0].model().and_then(|m| m.get("x")), Some(&3));
    assert_eq!(invocations(&dir, "fake-z3"), 1);

    // Fresh cache object over the same directory: disk hit.
    let cfg2 = single_cfg(&solver, ProofCache::new(dir.join("cache")));
    let rs = cfg2.check(&bv_query(3)).expect("disk discharge");
    assert!(rs[0].is_sat() && rs[0].cached, "{rs:?}");
    assert_eq!(invocations(&dir, "fake-z3"), 1);
    assert_eq!(cfg2.proof_cache.as_ref().unwrap().stats().disk_hits, 1);

    // Changed query text: miss, solver invoked again.
    let rs = cfg.check(&bv_query(4)).expect("changed query");
    assert!(rs[0].is_sat() && !rs[0].cached, "{rs:?}");
    assert_eq!(invocations(&dir, "fake-z3"), 2);

    // Timeout is not in the key: a definite verdict
    // discharges at any budget.
    let cfg3 = single_cfg(&solver, ProofCache::new(dir.join("cache")))
        .with_timeout(Duration::from_secs(1));
    let rs = cfg3.check(&bv_query(3)).expect("other budget");
    assert!(rs[0].cached, "{rs:?}");
    assert_eq!(invocations(&dir, "fake-z3"), 2);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn proof_cache_unknown_never_cached() {
    let dir = temp_dir("unknown");
    let solver = write_fake_solver(&dir, "fake-z3", "fake 1.0", "unknown");
    let cache = ProofCache::new(dir.join("cache"));
    let cfg = single_cfg(&solver, cache.clone());
    for _ in 0..2 {
        let rs = cfg.check(&bv_query(3)).expect("unknown discharge");
        assert!(
            !rs[0].is_sat() && !rs[0].is_unsat() && !rs[0].cached,
            "{rs:?}"
        );
    }
    assert_eq!(invocations(&dir, "fake-z3"), 2, "unknown re-discharges");
    assert_eq!(cache.inspect().entries, 0);
    // Direct store of Unknown is refused and counted.
    let engine = EngineConfig::new(EngineKind::Z3);
    let stored = cache
        .store(&engine, "v", "query", &Verdict::Unknown("timeout".into()))
        .expect("store unknown");
    assert!(!stored);
    assert_eq!(cache.stats().unknown_skipped, 1);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn proof_cache_corrupt_and_stale_entries_are_misses() {
    let dir = temp_dir("corrupt");
    let solver = write_fake_solver(&dir, "fake-z3", "fake 1.0", "unsat");
    let cache_dir = dir.join("cache");
    let cfg = single_cfg(&solver, ProofCache::new(&cache_dir));
    let rs = cfg.check(&bv_query(3)).expect("first");
    assert!(rs[0].is_unsat() && !rs[0].cached);
    assert_eq!(invocations(&dir, "fake-z3"), 1);

    // Mutation: flip the stored verdict. Checksum mismatch
    // must make it a counted miss, never a SAT verdict.
    let entry = find_entry(&cache_dir);
    let text = std::fs::read_to_string(&entry).unwrap();
    assert!(text.contains("verdict: unsat"), "{text}");
    std::fs::write(&entry, text.replace("verdict: unsat", "verdict: sat")).unwrap();
    let cache2 = ProofCache::new(&cache_dir);
    let cfg2 = single_cfg(&solver, cache2.clone());
    let rs = cfg2.check(&bv_query(3)).expect("corrupt entry");
    assert!(rs[0].is_unsat() && !rs[0].cached, "{rs:?}");
    assert_eq!(invocations(&dir, "fake-z3"), 2);
    assert_eq!(cache2.stats().corrupt, 1);

    // Mutation: truncate the entry.
    std::fs::write(&entry, "ratchet.proof-cache/1\nverdict: sat\n").unwrap();
    let cache3 = ProofCache::new(&cache_dir);
    let cfg3 = single_cfg(&solver, cache3.clone());
    let rs = cfg3.check(&bv_query(3)).expect("truncated entry");
    assert!(rs[0].is_unsat() && !rs[0].cached, "{rs:?}");
    assert_eq!(cache3.stats().corrupt, 1);
    assert_eq!(cache3.inspect().corrupt, 0, "store overwrote the entry");

    // Solver upgraded (version bump) with a different
    // verdict: stale miss, fresh verdict wins.
    write_fake_solver(&dir, "fake-z3", "fake 2.0", "sat");
    let cache4 = ProofCache::new(&cache_dir);
    let cfg4 = single_cfg(&solver, cache4.clone());
    let rs = cfg4.check(&bv_query(3)).expect("stale version");
    assert!(rs[0].is_sat() && !rs[0].cached, "{rs:?}");
    assert_eq!(cache4.stats().stale_version, 1);

    // Same version, verdict script changed under it: the
    // cache answers (that is its contract) and names it.
    write_fake_solver(&dir, "fake-z3", "fake 2.0", "unsat");
    let before = invocations(&dir, "fake-z3");
    let cfg5 = single_cfg(&solver, ProofCache::new(&cache_dir));
    let rs = cfg5.check(&bv_query(3)).expect("same version");
    assert!(rs[0].is_sat() && rs[0].cached, "{rs:?}");
    assert_eq!(invocations(&dir, "fake-z3"), before);
    let _ = std::fs::remove_dir_all(&dir);
}

fn find_entry(cache_dir: &PathBuf) -> PathBuf {
    let mut found = Vec::new();
    for sub in std::fs::read_dir(cache_dir).unwrap().flatten() {
        if sub.path().is_dir() {
            for e in std::fs::read_dir(sub.path()).unwrap().flatten() {
                if e.path().extension().is_some_and(|x| x == "entry") {
                    found.push(e.path());
                }
            }
        }
    }
    assert_eq!(found.len(), 1, "{found:?}");
    found.pop().unwrap()
}

#[test]
fn proof_cache_absent_engine_restore_and_pair_discipline() {
    let dir = temp_dir("pair");
    let z3 = write_fake_solver(&dir, "fake-z3", "fake 1.0", "sat");
    let cvc5 = write_fake_solver(&dir, "fake-cvc5", "fake 1.0", "unsat");
    let cache_dir = dir.join("cache");
    let pair = SolverConfig {
        engines: vec![
            EngineConfig::with_program(EngineKind::Z3, z3.to_string_lossy().to_string()),
            EngineConfig::with_program(EngineKind::Cvc5, cvc5.to_string_lossy().to_string()),
        ],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::PairRequired,
        proof_cache: Some(ProofCache::new(&cache_dir)),
        portfolio_workers: 1,
    };
    // Definite disagreement is a hard failure, fresh...
    let e = pair.check(&bv_query(3)).unwrap_err();
    assert!(e.contains("disagreement"), "{e}");
    assert_eq!(invocations(&dir, "fake-z3"), 1);
    assert_eq!(invocations(&dir, "fake-cvc5"), 1);
    // ...and from cache, without re-invoking either engine.
    let pair2 = SolverConfig {
        proof_cache: Some(ProofCache::new(&cache_dir)),
        portfolio_workers: 1,
        ..pair.clone()
    };
    let e = pair2.check(&bv_query(3)).unwrap_err();
    assert!(e.contains("disagreement"), "{e}");
    assert_eq!(invocations(&dir, "fake-z3"), 1);
    assert_eq!(invocations(&dir, "fake-cvc5"), 1);

    // Absent engine, warm cache: the leg discharges as
    // cached (CI-restore case), named on the result.
    let absent = SolverConfig {
        engines: vec![EngineConfig::with_program(
            EngineKind::Z3,
            dir.join("no-such-solver").to_string_lossy().to_string(),
        )],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::SingleEngine,
        proof_cache: Some(ProofCache::new(&cache_dir)),
        portfolio_workers: 1,
    };
    let rs = absent.check(&bv_query(3)).expect("absent restore");
    assert!(rs[0].is_sat() && rs[0].cached, "{rs:?}");

    // Absent engine, cold cache: skip discipline unchanged.
    let cold = SolverConfig {
        proof_cache: Some(ProofCache::new(dir.join("cold"))),
        portfolio_workers: 1,
        ..absent.clone()
    };
    let rs = cold.check(&bv_query(3)).expect("absent cold");
    assert!(
        !rs[0].is_sat() && !rs[0].is_unsat() && !rs[0].cached,
        "{rs:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn proof_cache_env_config_and_admin() {
    let cfg_from = |pairs: &[(&str, &str)]| {
        let map: BTreeMap<String, String> = pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        SolverConfig::from_env_map(&|k| map.get(k).cloned())
    };
    let cfg = cfg_from(&[]).expect("default");
    assert!(cfg.proof_cache.is_none(), "default is uncached");
    let cfg = cfg_from(&[("RATCHET_FORMAL_PROOF_CACHE", "/tmp/pc")]).expect("dir");
    assert!(
        cfg.describe().contains("proof cache /tmp/pc"),
        "{}",
        cfg.describe()
    );
    let cfg = cfg_from(&[("RATCHET_FORMAL_PROOF_CACHE", "memory")]).expect("memory");
    assert!(cfg.describe().contains("proof cache memory"));
    let cfg = cfg_from(&[("RATCHET_FORMAL_PROOF_CACHE", "off")]).expect("off");
    assert!(cfg.proof_cache.is_none());
    let e = cfg_from(&[("RATCHET_FORMAL_PROOF_CACHE", "")]).unwrap_err();
    assert!(e.contains("RATCHET_FORMAL_PROOF_CACHE"), "{e}");

    // Admin: inspect / prune / clear over direct stores,
    // including a model name needing escaping.
    let dir = temp_dir("admin");
    let cache = ProofCache::new(dir.join("cache"));
    let engine = EngineConfig::new(EngineKind::Z3);
    let mut model = BTreeMap::new();
    model.insert("a;b=c%d".to_string(), 7u128);
    for i in 0..3 {
        let verdict = if i == 0 {
            Verdict::Sat(model.clone())
        } else {
            Verdict::Unsat
        };
        cache
            .store(&engine, "v1", &format!("(check-sat) ; {i}"), &verdict)
            .expect("store");
    }
    let hit = cache.lookup(&engine, Some("v1"), "(check-sat) ; 0");
    assert_eq!(
        hit.and_then(|v| match v {
            Verdict::Sat(m) => m.get("a;b=c%d").copied(),
            _ => None,
        }),
        Some(7)
    );
    let inspect = cache.inspect();
    assert_eq!(inspect.entries, 3);
    assert_eq!(inspect.corrupt, 0);
    assert!(inspect.bytes > 0);
    let (removed, remaining) = cache.prune_to_bytes(0).expect("prune");
    assert_eq!(removed, 3);
    assert_eq!(remaining, 0);
    assert!(cache
        .lookup(&engine, Some("v1"), "(check-sat) ; 0")
        .is_none());
    cache
        .store(&engine, "v1", "(check-sat) ; 9", &Verdict::Unsat)
        .expect("store again");
    assert_eq!(cache.clear().expect("clear"), 1);
    assert_eq!(cache.inspect().entries, 0);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn proof_cache_memory_only_memoizes_within_process() {
    let dir = temp_dir("memory");
    let solver = write_fake_solver(&dir, "fake-z3", "fake 1.0", "unsat");
    let cache = ProofCache::memory_only();
    let cfg = single_cfg(&solver, cache.clone());
    let rs = cfg.check(&bv_query(3)).expect("first");
    assert!(rs[0].is_unsat() && !rs[0].cached);
    let rs = cfg.check(&bv_query(3)).expect("memo");
    assert!(rs[0].is_unsat() && rs[0].cached);
    assert_eq!(invocations(&dir, "fake-z3"), 1);
    assert_eq!(cache.stats().memory_hits, 1);
    // A fresh memory cache knows nothing.
    let cfg2 = single_cfg(&solver, ProofCache::memory_only());
    let rs = cfg2.check(&bv_query(3)).expect("fresh memo");
    assert!(!rs[0].cached);
    assert_eq!(invocations(&dir, "fake-z3"), 2);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Differential against the real configured pair: cached
/// verdicts and models equal fresh ones, per leg.
#[test]
fn proof_cache_real_pair_differential() {
    if !solver_gate("proof_cache_real_pair_differential") {
        return;
    }
    let dir = temp_dir("real");
    let cache_dir = dir.join("cache");
    let fresh = SolverConfig::from_env()
        .expect("env config")
        .with_proof_cache(ProofCache::new(&cache_dir));
    let mut unsat_q = Query::new();
    let x = Expr::bv_var("x", 8);
    unsat_q.assert(Expr::eq(x.clone(), Expr::bv(3, 8)));
    unsat_q.assert(Expr::eq(x, Expr::bv(4, 8)));
    for q in [bv_query(3), unsat_q] {
        let first = fresh.check(&q).expect("fresh pair");
        assert!(first.iter().all(|r| !r.cached), "{first:?}");
        let restored = SolverConfig::from_env()
            .expect("env config")
            .with_proof_cache(ProofCache::new(&cache_dir));
        let second = restored.check(&q).expect("cached pair");
        assert!(second.iter().all(|r| r.cached), "{second:?}");
        for (a, b) in first.iter().zip(second.iter()) {
            assert_eq!(a.solver, b.solver);
            assert_eq!(a.is_sat(), b.is_sat());
            assert_eq!(a.is_unsat(), b.is_unsat());
            assert_eq!(a.model(), b.model());
        }
        assert_eq!(
            SolverConfig::agreed_verdict(&first),
            SolverConfig::agreed_verdict(&second)
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
