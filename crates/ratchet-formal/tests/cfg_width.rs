//! Cfg type-position lift formal encoding (spec §1): encodes per
//! specialization through EncodeConfig const parameters.
use ratchet_formal::{encode, EncodeConfig};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Bits, Pending};
#[cl_component]
pub struct CfgReg {
    pub width: usize,
    #[pending(vis = bypass)]
    pub req: Pending<Bits<{cfg.width}>>,
    #[state(default = Bits::ZERO)]
    pub data: Bits<{cfg.width}>,
}
impl<const WIDTH: usize> CfgReg<WIDTH> {
    pub fn construct(width: usize) -> Self { Self::cl_new(width) }
}
#[cl_impl]
impl<const WIDTH: usize> CfgReg<WIDTH> {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<WIDTH>) { self.req.set(v); }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() { self.data = self.req.consume(); }
    }
}
"#;

#[test]
fn formal_encodes_per_specialization() {
    let cfg = EncodeConfig::new("CfgReg")
        .const_param("WIDTH", 13)
        .config_value("width", "13");
    let enc = encode(&[SRC], &cfg).expect("encode specialization");
    let text = format!("{:?}", enc.ts.state);
    assert!(text.contains("13"), "{text}");
}
