// Env/parse probe (not stdlib): exercises the
// __cl_host_env_var host import, Result::ok,
// Option::and_then, and inline integer parse in both the
// native objects and the wasm module. run.py sets
// RATCHET_WASM_DIFF_LAT=41 for both drivers and leaves
// RATCHET_WASM_DIFF_ABSENT unset. The chain lives in the
// plain construct method (the Nova CacheHierConfig
// shape): ok/and_then/parse are not whitelisted in CL or
// #[cl_pure] bodies.
use ratchet::{cl_component, cl_impl};

#[cl_component]
pub struct EnvProbeCL {
    #[state(default = 0)]
    pub total: u64,
}

impl EnvProbeCL {
    fn env_latency(var: &str, default: usize) -> usize {
        std::env::var(var)
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(default)
            .max(1)
    }

    fn parse_case(idx: u64) -> i64 {
        match idx {
            0 => "+42".parse::<i64>().ok().unwrap_or(-999),
            1 => "-9223372036854775808".parse::<i64>().ok().unwrap_or(-999),
            2 => "9223372036854775808".parse::<i64>().ok().unwrap_or(-999),
            3 => "".parse::<i64>().ok().unwrap_or(-999),
            4 => "12x".parse::<i64>().ok().unwrap_or(-999),
            5 => "-".parse::<i64>().ok().unwrap_or(-999),
            6 => "0007".parse::<i64>().ok().unwrap_or(-999),
            _ => "-1".parse::<u64>().ok().map(|v| v as i64).unwrap_or(-999),
        }
    }

    pub fn construct() -> Self {
        let lat = Self::env_latency("RATCHET_WASM_DIFF_LAT", 20);
        let absent = Self::env_latency("RATCHET_WASM_DIFF_ABSENT", 7);
        let mut total = (lat * 100 + absent) as u64;
        let mut idx = 0u64;
        while idx < 9 {
            total = total.wrapping_add(Self::parse_case(idx) as u64);
            idx += 1;
        }
        let mut s = Self::cl_new();
        s.total = total;
        s
    }
}

#[cl_impl]
impl EnvProbeCL {
    #[callee(vis = bypass)]
    pub fn probe(&mut self, v: u64) -> u64 {
        self.total = self.total.wrapping_add(v);
        self.total
    }

    #[once]
    pub fn up(&mut self) {}
}
