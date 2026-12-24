//! Parallel-execution measurement harness (TODO 3).
//!
//! Synthetic wide model: `N` independent worker components, each with
//! one `#[once]` action doing `iters` rounds of dependent wrapping
//! mul/xor/shift/add on its accumulator, written back through a
//! `#[next]` field. No inter-worker edges, so every tick is one wide
//! batch of `N` independent actions — the best case for parallel ONCE
//! execution, and (at small `iters`) a probe of the granularity
//! crossover where synchronization costs more than the work.
//!
//! Grid: N x iters x threads, best of `reps`, each timed run
//! calibrated to at least `target_ms` (default 200 ms). A separate
//! fixed-length run per cell asserts the final accumulator checksum
//! is identical across thread counts.
//!
//! Grid cells force `set_parallel_min_actions(1)`: with the default
//! threshold (32) the N=8 cells would stay serial by design. The
//! small-model section below measures exactly that default-threshold
//! behavior (plus the forced-parallel overhead) on an 8-action model.
//!
//! Usage (all optional, `key=value`):
//!   parallel_bench [n=8,64,256] [iters=10,200,2000]
//!                  [threads=0,2,4,8] [target_ms=200] [reps=3]
//!                  [small=1]
//! Defaults run the full grid plus the small-model section.

use std::time::{Duration, Instant};

use ratchet::{cl_component, cl_impl, CompHandle, Next, Sim};

// ============================ worker ============================

#[cl_component]
pub struct WorkerCL {
    #[state(default = 0x9E3779B97F4A7C15)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    /// Per-instance distinctness: xored into the accumulator each
    /// tick, so workers never converge to the same value.
    pub seed: u64,
    /// Dependent-arithmetic rounds per tick (the work knob).
    pub iters: u64,
}

impl WorkerCL {
    pub fn construct(seed: u64, iters: u64) -> Self {
        Self::cl_new(seed, iters)
    }
}

#[cl_impl]
impl WorkerCL {
    #[once]
    pub fn up_work(&mut self) {
        // Dependent chain (mul -> xor-shift -> add -> xor-shift):
        // cannot be vectorized or reordered away, and the result
        // lands in acc_next, so the work is observable every tick.
        let mut x = self.acc ^ self.seed;
        let mut i = 0u64;
        while i < self.iters {
            x = x.wrapping_mul(0xBF58476D1CE4E5B9);
            x ^= x >> 29;
            x = x.wrapping_add(0x94D049BB133111EB);
            x ^= x << 13;
            i += 1;
        }
        self.acc_next.set(x);
    }
    // No #[commit]: acc := acc_next auto-commits.
}

// ============================ model ============================

fn build(
    n: usize,
    iters: u64,
    threads: usize,
    min_actions: Option<usize>,
) -> (Sim, Vec<CompHandle<WorkerCL>>) {
    let mut sim = Sim::new();
    let mut handles = Vec::with_capacity(n);
    for i in 0..n {
        // Odd, well-spread seeds.
        let seed = 0x2545F4914F6CDD1Du64.wrapping_mul(i as u64 + 1) | 1;
        handles.push(sim.add(WorkerCL::construct(seed, iters)));
    }
    sim.elaborate().expect("elaborate worker model");
    if let Some(m) = min_actions {
        sim.set_parallel_min_actions(m);
    }
    sim.set_parallel_threads(threads);
    let expect = if threads <= 1 { 0 } else { threads };
    assert_eq!(
        sim.parallel_threads(),
        expect,
        "parallel_threads() after set"
    );
    (sim, handles)
}

fn checksum(handles: &[CompHandle<WorkerCL>]) -> u64 {
    let mut h = 0xCBF29CE484222325u64;
    for (i, w) in handles.iter().enumerate() {
        let acc = w.borrow().acc;
        h ^= acc.wrapping_add(i as u64);
        h = h.wrapping_mul(0x100000001B3);
        h ^= h >> 32;
    }
    h
}

/// Fixed-length checksum run (untimed), for cross-thread-count
/// equality assertion.
fn checksum_run(n: usize, iters: u64, threads: usize, min_actions: Option<usize>) -> u64 {
    let (mut sim, handles) = build(n, iters, threads, min_actions);
    for _ in 0..41 {
        sim.tick();
    }
    checksum(&handles)
}

/// One timed run on a fresh model: warmup ticks (pool spawn, caches)
/// excluded, then `ticks` ticks timed. Model construction and
/// elaboration are never timed.
fn timed_run(
    n: usize,
    iters: u64,
    threads: usize,
    min_actions: Option<usize>,
    ticks: u64,
) -> Duration {
    let (mut sim, handles) = build(n, iters, threads, min_actions);
    for _ in 0..5 {
        sim.tick();
    }
    let t0 = Instant::now();
    for _ in 0..ticks {
        sim.tick();
    }
    let elapsed = t0.elapsed();
    // Keep the final state observable so nothing is optimized away.
    std::hint::black_box(checksum(&handles));
    elapsed
}

/// Pick a tick count whose timed run lands near the target: a short
/// (~5 ms) probe run measures the true per-tick cost (work-based
/// guesses badly underestimate parallel synchronization cost), then
/// scale linearly, aiming 30% above target so the best rep still
/// clears the floor.
fn calibrate(
    n: usize,
    iters: u64,
    threads: usize,
    min_actions: Option<usize>,
    target: Duration,
) -> u64 {
    let est_ns = (n as f64 * (iters as f64 * 1.5 + 80.0) + 200.0) / threads.max(1) as f64;
    let mut probe = ((5_000_000.0 / est_ns) as u64).clamp(3, 1_000_000);
    loop {
        let elapsed = timed_run(n, iters, threads, min_actions, probe);
        if elapsed >= Duration::from_millis(2) || probe >= 10_000_000 {
            let ns_per_tick = elapsed.as_nanos() as f64 / probe as f64;
            let ticks = (target.as_nanos() as f64 * 1.3 / ns_per_tick) as u64;
            return ticks.clamp(5, 50_000_000);
        }
        probe *= 10;
    }
}

/// Best-of-`reps` ns/tick at a calibrated tick count.
fn measure(
    n: usize,
    iters: u64,
    threads: usize,
    min_actions: Option<usize>,
    target: Duration,
    reps: usize,
) -> (u64, f64) {
    let ticks = calibrate(n, iters, threads, min_actions, target);
    let mut best = Duration::MAX;
    for _ in 0..reps {
        best = best.min(timed_run(n, iters, threads, min_actions, ticks));
    }
    (ticks, best.as_nanos() as f64 / ticks as f64)
}

// ============================ main ============================

struct Cfg {
    ns: Vec<usize>,
    iters: Vec<u64>,
    threads: Vec<usize>,
    target_ms: u64,
    reps: usize,
    small: bool,
}

fn parse_list<T: std::str::FromStr>(v: &str) -> Vec<T>
where
    T::Err: std::fmt::Debug,
{
    v.split(',')
        .filter(|s| !s.is_empty())
        .map(|s| s.parse().expect("bad list value"))
        .collect()
}

fn parse_args() -> Cfg {
    let mut cfg = Cfg {
        ns: vec![8, 64, 256],
        iters: vec![10, 200, 2000],
        threads: vec![0, 2, 4, 8],
        target_ms: 200,
        reps: 3,
        small: true,
    };
    for arg in std::env::args().skip(1) {
        let (k, v) = arg.split_once('=').unwrap_or_else(|| {
            eprintln!(
                "usage: parallel_bench [n=8,64,256] [iters=10,200,2000] \
                 [threads=0,2,4,8] [target_ms=200] [reps=3] [small=1]"
            );
            std::process::exit(2);
        });
        match k {
            "n" => cfg.ns = parse_list(v),
            "iters" => cfg.iters = parse_list(v),
            "threads" => cfg.threads = parse_list(v),
            "target_ms" => cfg.target_ms = v.parse().expect("target_ms"),
            "reps" => cfg.reps = v.parse().expect("reps"),
            "small" => cfg.small = v != "0",
            _ => {
                eprintln!("unknown key {k:?}");
                std::process::exit(2);
            }
        }
    }
    cfg
}

fn main() {
    let cfg = parse_args();
    let target = Duration::from_millis(cfg.target_ms);
    let cores = std::thread::available_parallelism()
        .map(|v| v.get())
        .unwrap_or(0);

    // Exercise set_parallel on/off once (API smoke check).
    {
        let (mut sim, _h) = build(2, 1, 0, None);
        sim.set_parallel(true);
        assert!(sim.parallel_threads() >= 2, "set_parallel(true)");
        sim.set_parallel(false);
        assert_eq!(sim.parallel_threads(), 0, "set_parallel(false)");
    }

    println!("parallel_bench: available_parallelism = {cores}");
    println!(
        "grid: best of {} reps, each run calibrated to >= {} ms; \
         parallel cells force min_actions=1",
        cfg.reps, cfg.target_ms
    );
    println!(
        "{:>5} {:>6} {:>8} {:>10} {:>12} {:>8}  {}",
        "N", "iters", "threads", "ticks", "ns/tick", "speedup", "checksum"
    );

    for &n in &cfg.ns {
        for &iters in &cfg.iters {
            // Checksum identity across thread counts (asserted).
            let reference = checksum_run(n, iters, 0, None);
            let mut serial_ns: Option<f64> = None;
            for &threads in &cfg.threads {
                let min_actions = if threads > 1 { Some(1) } else { None };
                let sum = checksum_run(n, iters, threads, min_actions);
                assert_eq!(
                    sum, reference,
                    "checksum mismatch: N={n} iters={iters} threads={threads}"
                );
                let (ticks, ns) = measure(n, iters, threads, min_actions, target, cfg.reps);
                if threads <= 1 {
                    serial_ns = Some(ns);
                }
                let speedup = match serial_ns {
                    Some(s) => format!("{:.2}x", s / ns),
                    None => "-".to_string(),
                };
                println!(
                    "{n:>5} {iters:>6} {threads:>8} {ticks:>10} {ns:>12.1} {speedup:>8}  {sum:016x}"
                );
            }
        }
    }

    if cfg.small {
        // Small-model overhead: 8 actions, light compute.
        let (n, iters) = (8usize, 10u64);
        println!();
        println!("small model: N={n} iters={iters} (8 actions/tick)");
        println!(
            "{:<38} {:>12} {:>18}",
            "config", "ns/tick", "overhead vs serial"
        );
        let reference = checksum_run(n, iters, 0, None);
        let cases: [(&str, usize, Option<usize>); 3] = [
            ("serial (threads=0)", 0, None),
            ("parallel 8 thr, default min_actions=32", 8, None),
            ("parallel 8 thr, forced min_actions=1", 8, Some(1)),
        ];
        let mut serial_ns: Option<f64> = None;
        for (label, threads, min_actions) in cases {
            let sum = checksum_run(n, iters, threads, min_actions);
            assert_eq!(sum, reference, "small-model checksum mismatch: {label}");
            let (_ticks, ns) = measure(n, iters, threads, min_actions, target, cfg.reps);
            let overhead = match serial_ns {
                None => {
                    serial_ns = Some(ns);
                    "-".to_string()
                }
                Some(s) => format!("{:+.1} ns ({:+.1}%)", ns - s, 100.0 * (ns - s) / s),
            };
            println!("{label:<38} {ns:>12.1} {overhead:>18}");
        }
    }
}
