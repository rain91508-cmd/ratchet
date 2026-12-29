//! Env-latency fixture: Nova
//! `CacheHierConfig::env_latency` shape —
//! `std::env::var(var).ok().and_then(|s| s.parse::<usize>().ok())
//! .unwrap_or(default).max(1)` — must compile through the
//! `__cl_host_env_var` host import (stub shim native, C
//! host NO_STUB, JS host wasm), with `Result::ok`,
//! `Option::and_then`, and inline integer `parse` lowering.
//! The plain-method object must exist (compiled, not a
//! rustc fallback body, which would also pass the test).
use ratchet::{cl_component, cl_impl};

pub struct Config {
    pub ic_mem_latency: usize,
    pub pl2_mem_latency: usize,
}

impl Config {
    fn env_latency(var: &str, default: usize) -> usize {
        std::env::var(var)
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(default)
            .max(1)
    }

    pub fn from_env() -> Self {
        Self {
            ic_mem_latency: Self::env_latency("RATCHET_FIXTURE_IC_LAT", 20),
            pl2_mem_latency: Self::env_latency("RATCHET_FIXTURE_PL2_LAT", 30),
        }
    }

    /// Parse-semantics probe: encoded result so one call
    /// covers sign, empty, invalid digit, and overflow.
    pub fn parse_i64(s: &str) -> i64 {
        s.parse::<i64>().ok().unwrap_or(-999)
    }

    pub fn parse_u8(s: &str) -> u64 {
        match s.parse::<u8>() {
            Ok(v) => v as u64,
            Err(_) => 1000,
        }
    }
}

#[cl_component]
pub struct ProbeCL {
    #[state(default = 0)]
    pub total: u64,
}

impl ProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProbeCL {
    #[callee(vis = bypass)]
    pub fn probe(&mut self) -> u64 {
        // Trivial action: the env chain lives in the plain
        // Config methods above (a CL body may not call
        // them, and ok/and_then/parse are not whitelisted
        // in CL bodies); the stub test drives those.
        self.total = self.total.wrapping_add(1);
        self.total
    }

    #[once]
    pub fn up(&mut self) {}
}
