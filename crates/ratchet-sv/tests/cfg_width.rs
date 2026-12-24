//! Cfg type-position lift SV emission (spec §1): source
//! `Bits<{cfg.width}>` / `[u64; cfg.depth]` resolves through
//! EmitConfig const_params per specialization.
use ratchet_sv::{emit, EmitConfig, SourceFile};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Bits, Pending};
#[cl_component(synth)]
pub struct CfgReg {
    pub width: usize,
    pub depth: usize,
    #[pending(vis = bypass)]
    pub req: Pending<Bits<{cfg.width}>>,
    #[state(default = Bits::ZERO)]
    pub data: Bits<{cfg.width}>,
    #[state(default = [0u64; cfg.depth])]
    pub entries: [u64; cfg.depth],
}
impl<const WIDTH: usize, const DEPTH: usize> CfgReg<WIDTH, DEPTH> {
    pub fn construct(width: usize, depth: usize) -> Self { Self::cl_new(width, depth) }
}
#[cl_impl]
impl<const WIDTH: usize, const DEPTH: usize> CfgReg<WIDTH, DEPTH> {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<WIDTH>) { self.req.set(v); }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() { self.data = self.req.consume(); }
    }
}
"#;

#[test]
fn sv_emits_per_specialization() {
    for (w, range) in [(8, "[7:0]"), (13, "[12:0]")] {
        let sources = vec![SourceFile::new("cfg_width.rs", SRC)];
        let cfg = EmitConfig::new("CfgReg")
            .const_param("WIDTH", w)
            .const_param("DEPTH", 4)
            .config_value("width", &w.to_string())
            .config_value("depth", "4");
        let out = emit(&sources, &cfg).expect("emit specialization");
        assert!(out.sv.contains(range), "width {w}: {}", out.sv);
    }
}
