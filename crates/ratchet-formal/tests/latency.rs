//! Latency units: formal named exclusion (queue/countdown
//! contract not encoded, no same-cycle approximation).

use ratchet_formal::{encode, EncodeConfig};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl};
#[cl_component]
pub struct MulCL {
    #[state(default = 0)]
    pub dummy: u64,
}
impl MulCL { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl MulCL {
    #[latency(3, pipelined)]
    pub fn mul(&self, a: u64, b: u64) -> u64 { a.wrapping_mul(b) }
}
"#;

#[test]
fn latency_formal_named_exclusion() {
    let err = match encode(&[SRC], &EncodeConfig::new("MulCL")) {
        Ok(_) => panic!("latency must refuse by name"),
        Err(e) => e,
    };
    assert!(err.contains("named exclusion"), "{err}");
    assert!(err.contains("latency"), "{err}");
}
