//! Latency-annotated FPU example (spec latency): the same pure
//! compute functions simulate cycle-exact in CL (tick-boundary
//! advance) and declare the contract a synth substitution
//! (pipelined / iterative FP unit) must meet. E-class ready:
//! accept ready is registered queue state, resp held until
//! consumed. Float compute is non-synth: SV emission of this
//! component refuses by name until an FP substitution source
//! is supplied; the latency queue/countdown itself emits.

use ratchet::{cl_component, cl_impl};

#[cl_component]
pub struct FpuLatencyCL {
    #[state(default = 0)]
    pub dummy: u64,
}

impl FpuLatencyCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FpuLatencyCL {
    /// Pipelined divide: accept every cycle, resp +10.
    #[latency(10, pipelined)]
    pub fn div(&self, a: f64, b: f64) -> f64 {
        a / b
    }
    /// Multicycle sqrt: busy 20 cycles, one at a time.
    #[latency(20, multicycle)]
    pub fn sqrt(&self, a: f64) -> f64 {
        a.sqrt()
    }
}
