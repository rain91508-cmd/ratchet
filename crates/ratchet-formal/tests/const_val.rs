//! `Const<T>` formal encoding (spec §1): a config field read as
//! `Const<T>` encodes as the config constant it was minted from —
//! no state variable, no schedule touch. The same component with
//! the plain-field spelling encodes to the same transition system
//! shape.

use ratchet_formal::{encode, EncodeConfig};

const SRC_CONST: &str = r#"
use ratchet::{cl_component, cl_impl, const_lit, Const, Next, Pending};

#[cl_component]
pub struct ShiftCL {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    pub shift: u64,
    pub stored: Const<u64>,
}
impl ShiftCL {
    pub fn construct() -> Self { Self::cl_new(3, const_lit!(1u64)) }
}
#[cl_impl]
impl ShiftCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let k = self.cfg_shift() + self.cfg_stored();
            self.val_next.set(v.wrapping_shl(k.get() as u32));
        }
    }
}
"#;

#[test]
fn const_config_read_encodes_as_config_constant() {
    let cfg = EncodeConfig::new("ShiftCL")
        .config_value("shift", "3")
        .config_value("stored", "1");
    let enc = encode(&[SRC_CONST], &cfg).expect("encode ShiftCL with Const config read");
    // The config fields are constants, not state variables.
    assert!(
        enc.ts
            .state
            .iter()
            .all(|v| !v.name.contains("shift") && !v.name.contains("stored")),
        "config fields must not be state: {:?}",
        enc.ts.state.iter().map(|v| &v.name).collect::<Vec<_>>()
    );
    assert!(
        enc.ts.state.iter().any(|v| v.name.contains("val")),
        "val is state: {:?}",
        enc.ts.state.iter().map(|v| &v.name).collect::<Vec<_>>()
    );
}
