//! `Const<T>` SV tests (spec §1, ruled 2026-12-22 Q4/Q5): the
//! topology helpers (`sim.add_if` / `present_if` / `bind_if` /
//! `sim.add_count`) take `Const<bool>` / `Const<usize>` conditions
//! and elaborate exactly as construct execution decides them —
//! present config instantiates and binds, absent config has no
//! instance, module, ports, or stub. A `cfg_<field>()` const read
//! in a synth action body folds to the config value.

use ratchet_sv::{emit_design, DesignConfig, EmitConfig, SourceFile};

const SRC: &str = r#"
use ratchet::{
    bind, bind_if, cl_component, cl_impl, const_lit, present_if, Caller, CompHandle, Next,
    Pending, Sim,
};

#[cl_component(synth)]
pub struct SinkX {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl SinkX {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl SinkX {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() { self.req.consume(); }
    }
}

#[cl_component(synth)]
pub struct ProdX {
    #[caller]
    pub out: Caller<u64, ()>,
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

// Optional child + conditional bind via Const topology helpers,
// condition minted from the const generic.
#[cl_component(synth)]
pub struct ConstTop<const ENABLE: usize> {
    pub prod: CompHandle<ProdX>,
    pub sink: Option<CompHandle<SinkX>>,
}
impl<const ENABLE: usize> ConstTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<ConstTop<ENABLE>> {
        let prod = sim.add_named("prod", ProdX::construct());
        let sink = sim.add_named_if("sink", const_lit!(ENABLE != 0), || SinkX::construct());
        if let Some(sink) = &sink {
            let sink = sink.clone();
            bind_if(const_lit!(ENABLE != 0), || {
                bind(&mut prod.borrow_mut().out, &sink, SinkX::recv_ref());
            });
        }
        sim.add_named("top", ConstTop::cl_new(prod.clone(), sink))
    }
}
#[cl_impl]
impl<const ENABLE: usize> ConstTop<ENABLE> {}

// present_if spelling of the same optional child.
#[cl_component(synth)]
pub struct PresentTop<const ENABLE: usize> {
    pub sink: Option<CompHandle<SinkX>>,
}
impl<const ENABLE: usize> PresentTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<PresentTop<ENABLE>> {
        let sink = present_if(const_lit!(ENABLE != 0), || {
            sim.add_named("sink", SinkX::construct())
        });
        sim.add_named("top", PresentTop::cl_new(sink))
    }
}
#[cl_impl]
impl<const ENABLE: usize> PresentTop<ENABLE> {}

// Replication count as Const<usize> from a config field.
#[cl_component(synth)]
pub struct CountTop {
    pub sinks: Vec<CompHandle<SinkX>>,
    pub n_sink: usize,
}
impl CountTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<CountTop> {
        let mut top = CountTop::cl_new(Vec::new(), 2);
        top.sinks = sim.add_count(top.cfg_n_sink(), |_| SinkX::construct());
        sim.add_named("top", top)
    }
}
#[cl_impl]
impl CountTop {}

// Config field read as Const in a synth body: folds to the
// captured config value.
#[cl_component(synth)]
pub struct ShiftX {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    pub shift: u64,
}
impl ShiftX {
    pub fn construct() -> Self { Self::cl_new(3) }
}
#[cl_impl]
impl ShiftX {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let k = self.cfg_shift() + const_lit!(1u64);
            self.val_next.set(v.wrapping_shl(k.get() as u32));
        }
    }
}
"#;

fn sources() -> Vec<SourceFile> {
    vec![SourceFile::new("const_topology.rs", SRC)]
}

fn cfg(top: &str, enable: Option<i64>) -> DesignConfig {
    let mut c = DesignConfig::new(top);
    if let Some(v) = enable {
        c.top = EmitConfig::new(top).const_param("ENABLE", v);
    }
    c
}

#[test]
fn add_if_present_config_instantiates_and_binds() {
    let design =
        emit_design(&sources(), &cfg("ConstTop", Some(1))).expect("present config must emit");
    assert!(
        design.instances.iter().any(|i| i.component == "SinkX"),
        "present config instantiates the child: {:?}",
        design.instances.iter().map(|i| &i.path).collect::<Vec<_>>()
    );
}

#[test]
fn add_if_absent_config_has_no_child() {
    let design =
        emit_design(&sources(), &cfg("ConstTop", Some(0))).expect("absent config must emit");
    assert!(
        design.instances.iter().all(|i| i.component != "SinkX"),
        "absent child must not be instantiated: {:?}",
        design.instances.iter().map(|i| &i.path).collect::<Vec<_>>()
    );
    assert!(
        !design.modules.iter().any(|m| m.contains("SinkX")),
        "absent child module must not be emitted: {:?}",
        design.modules
    );
}

#[test]
fn present_if_both_configs() {
    let present =
        emit_design(&sources(), &cfg("PresentTop", Some(1))).expect("present config must emit");
    assert!(present.instances.iter().any(|i| i.component == "SinkX"));
    let absent =
        emit_design(&sources(), &cfg("PresentTop", Some(0))).expect("absent config must emit");
    assert!(absent.instances.iter().all(|i| i.component != "SinkX"));
}

#[test]
fn add_count_from_config_field() {
    let design =
        emit_design(&sources(), &cfg("CountTop", None)).expect("add_count config must emit");
    let sinks = design
        .instances
        .iter()
        .filter(|i| i.component == "SinkX")
        .count();
    assert_eq!(
        sinks,
        2,
        "add_count(cfg_n_sink()=2): {:?}",
        design.instances.iter().map(|i| &i.path).collect::<Vec<_>>()
    );
}

#[test]
fn cfg_accessor_in_synth_body_folds() {
    let mut c = DesignConfig::new("ShiftX");
    c.top = EmitConfig::new("ShiftX").config_value("shift", "3");
    let design = emit_design(&sources(), &c).expect("cfg_shift() in synth body must emit");
    assert!(
        design.sv.contains("cfg_shift = 64'h3"),
        "config value folded as localparam:\n{}",
        design.sv
    );
}
