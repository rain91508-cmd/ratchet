//! API/impl SV emission (§3, ruled Q1): contract-typed caller
//! resolves arg/ret from the interface declaration; only the chosen
//! impl emits.

use ratchet_sv::{emit_design, DesignConfig, SourceFile};

const SRC: &str = r#"
use ratchet::{
    bind_contract, cl_component, cl_impl, cl_interface, CompHandle, ContractCaller,
    Pending, Sim,
};

#[cl_interface]
pub trait PutIfc {
    #[callee(vis = bypass, sets = 1, calls = 0)]
    fn put(&mut self, v: u64);
}

#[cl_component(synth)]
pub struct SinkX {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub last: u64,
}
impl SinkX {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl(implements = PutIfc)]
impl SinkX {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.req.set(v); }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.last = v;
        }
    }
}

#[cl_component(synth)]
pub struct ProdX {
    #[caller]
    pub out: ContractCaller<PutIfcPut>,
}
impl ProdX {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl ProdX {
    #[once]
    pub fn up(&mut self) {
        let _ = self.out.try_call(1);
    }
}

#[cl_component(synth)]
pub struct TopX {
    pub prod: CompHandle<ProdX>,
    pub sink: CompHandle<SinkX>,
}
impl TopX {
    pub fn construct(sim: &mut Sim) -> CompHandle<TopX> {
        let prod = sim.add_named("prod", ProdX::construct());
        let sink = sim.add_named("sink", SinkX::construct());
        bind_contract(&mut prod.borrow_mut().out, &sink, SinkX::put_ref());
        sim.add_named("top", TopX::cl_new(prod.clone(), sink.clone()))
    }
}
#[cl_impl]
impl TopX {}
"#;

#[test]
fn contract_caller_emits_chosen_impl() {
    let sources = vec![SourceFile::new("interface.rs", SRC)];
    let cfg = DesignConfig::new("TopX");
    let design = emit_design(&sources, &cfg).expect("contract caller design must emit");
    let sv = &design.sv;
    assert!(sv.contains("module"), "{sv}");
    assert!(sv.contains("SinkX") || sv.contains("sink"), "{sv}");
}

#[test]
fn missing_interface_declaration_is_named_error() {
    // Same design without the #[cl_interface] declaration: marker
    // cannot resolve, named error (never silent width guess).
    let src = SRC.replace(
        "#[cl_interface]\npub trait PutIfc {\n    #[callee(vis = bypass, sets = 1, calls = 0)]\n    fn put(&mut self, v: u64);\n}",
        "",
    );
    let sources = vec![SourceFile::new("interface.rs", &src)];
    let cfg = DesignConfig::new("TopX");
    match emit_design(&sources, &cfg) {
        Ok(_) => panic!("must not emit without interface declaration"),
        Err(e) => assert!(
            e.to_string().contains("cl_interface") || e.to_string().contains("PutIfc"),
            "{e}"
        ),
    }
}
