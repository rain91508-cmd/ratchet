//! Multi-seed regression runner: run the same test across seeds,
//! collect failures with their seed (the reproduction key), and
//! summarize. Coverage merge across seeds is [`Coverpoint::merge`]
//! applied by the caller, who owns the coverpoints.
//!
//! [`Coverpoint::merge`]: crate::coverage::Coverpoint::merge

use crate::executor::TestResult;

pub struct RegressionResult {
    pub name: String,
    pub seeds_run: usize,
    pub failures: Vec<(u64, TestResult)>,
}

impl RegressionResult {
    pub fn passed(&self) -> bool {
        self.failures.is_empty()
    }

    pub fn summary(&self) -> String {
        let mut out = format!(
            "regression {}: {}/{} seeds passed",
            self.name,
            self.seeds_run - self.failures.len(),
            self.seeds_run
        );
        for (seed, result) in &self.failures {
            out.push_str(&format!(
                "\n  FAIL seed {seed} ({} errors, {} cycles)",
                result.errors, result.cycles
            ));
        }
        out
    }
}

/// Run `make(seed)` for each seed. Every seed runs even after a
/// failure, so one regression reports all failing seeds at once.
pub fn run_regression(
    name: &str,
    seeds: &[u64],
    mut make: impl FnMut(u64) -> TestResult,
) -> RegressionResult {
    let mut failures = Vec::new();
    for &seed in seeds {
        let result = make(seed);
        if !result.passed {
            failures.push((seed, result));
        }
    }
    RegressionResult {
        name: name.to_string(),
        seeds_run: seeds.len(),
        failures,
    }
}

/// Seed list helper: `seed_range(1, 100)` is 1..=100.
pub fn seed_range(first: u64, count: u64) -> Vec<u64> {
    (first..first + count).collect()
}
