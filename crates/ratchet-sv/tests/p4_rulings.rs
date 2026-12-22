//! Ruling behavior tests for SV P4 stream C: topology is config
//! (user rulings 2026-12-22, both option (a); spec v0.13 §3
//! "Topology is config", §11 item 1).
//!
//! 1. `Option<CompHandle<T>>` is design-time specialization: an
//!    absent (`None`) child and its binds do not exist in the
//!    elaborated design. There is no runtime tied-off semantics.
//!    A caller site / bind targeting the absent child is an
//!    elaboration/emission error naming the absent child. Two
//!    configs (present vs absent) are two different designs.
//! 2. Conditional wiring in `construct` is decided by an
//!    elaboration-constant condition only. A non-constant
//!    condition guarding wiring is a spec-stated named error
//!    (ruled spec, not a hole).
//!
//! These tests assert the ruled behavior. Where the emitter does
//! not yet implement a ruling, the test fails on purpose and the
//! failure message states the gap; integration fixes the emitter,
//! not the test.

use ratchet_sv::{emit_design, DesignConfig, EmitConfig, SourceFile};

const SRC: &str = r#"
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Pending, Sim};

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

// Absent optional child, no binds, no caller sites to it.
#[cl_component(synth)]
pub struct OptNoneTop {
    pub sink: Option<CompHandle<SinkX>>,
}
impl OptNoneTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<OptNoneTop> {
        sim.add_named("top", OptNoneTop::cl_new(None))
    }
}
#[cl_impl]
impl OptNoneTop {}

// Optional child present iff ENABLE: design-time specialization.
#[cl_component(synth)]
pub struct OptCfgTop<const ENABLE: usize> {
    pub sink: Option<CompHandle<SinkX>>,
}
impl<const ENABLE: usize> OptCfgTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<OptCfgTop<ENABLE>> {
        let sink = if ENABLE > 0 {
            Some(sim.add_named("sink", SinkX::construct()))
        } else {
            None
        };
        sim.add_named("top", OptCfgTop::cl_new(sink))
    }
}
#[cl_impl]
impl<const ENABLE: usize> OptCfgTop<ENABLE> {}

// Caller bound to the optional child unconditionally: with
// ENABLE = 0 the bind targets an absent child.
#[cl_component(synth)]
pub struct CallAbsentTop<const ENABLE: usize> {
    pub prod: CompHandle<ProdX>,
    pub sink: Option<CompHandle<SinkX>>,
}
impl<const ENABLE: usize> CallAbsentTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<CallAbsentTop<ENABLE>> {
        let prod = sim.add_named("prod", ProdX::construct());
        let sink = if ENABLE > 0 {
            Some(sim.add_named("sink", SinkX::construct()))
        } else {
            None
        };
        bind(
            &mut prod.borrow_mut().out,
            &sink.clone().unwrap(),
            SinkX::recv_ref(),
        );
        sim.add_named("top", CallAbsentTop::cl_new(prod.clone(), sink))
    }
}
#[cl_impl]
impl<const ENABLE: usize> CallAbsentTop<ENABLE> {}

// Producer + optional child, no construct bind: the bind is
// supplied explicitly (DesignConfig) in the test.
#[cl_component(synth)]
pub struct ProdOptTop<const ENABLE: usize> {
    pub prod: CompHandle<ProdX>,
    pub sink: Option<CompHandle<SinkX>>,
}
impl<const ENABLE: usize> ProdOptTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<ProdOptTop<ENABLE>> {
        let prod = sim.add_named("prod", ProdX::construct());
        let sink = if ENABLE > 0 {
            Some(sim.add_named("sink", SinkX::construct()))
        } else {
            None
        };
        sim.add_named("top", ProdOptTop::cl_new(prod.clone(), sink))
    }
}
#[cl_impl]
impl<const ENABLE: usize> ProdOptTop<ENABLE> {}

// Child always present; the bind itself is conditional on an
// elaboration constant.
#[cl_component(synth)]
pub struct CondBindTop<const ENABLE: usize> {
    #[caller]
    pub out: Caller<u64, ()>,
    pub sink: CompHandle<SinkX>,
}
impl<const ENABLE: usize> CondBindTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<CondBindTop<ENABLE>> {
        let sink = sim.add_named("sink", SinkX::construct());
        let top = sim.add_named("top", CondBindTop::cl_new(sink.clone()));
        if ENABLE > 0 {
            bind(&mut top.borrow_mut().out, &sink, SinkX::recv_ref());
        }
        top
    }
}
#[cl_impl]
impl<const ENABLE: usize> CondBindTop<ENABLE> {}

// Wiring guarded by a construct parameter that is not an
// elaboration constant.
#[cl_component(synth)]
pub struct NonConstTop {
    #[caller]
    pub out: Caller<u64, ()>,
    pub sink: CompHandle<SinkX>,
}
impl NonConstTop {
    pub fn construct(sim: &mut Sim, enable: bool) -> CompHandle<NonConstTop> {
        let sink = sim.add_named("sink", SinkX::construct());
        let top = sim.add_named("top", NonConstTop::cl_new(sink.clone()));
        if enable {
            bind(&mut top.borrow_mut().out, &sink, SinkX::recv_ref());
        }
        top
    }
}
#[cl_impl]
impl NonConstTop {}

// Optional-child presence guarded by a non-constant condition.
#[cl_component(synth)]
pub struct NonConstOptTop {
    pub sink: Option<CompHandle<SinkX>>,
}
impl NonConstOptTop {
    pub fn construct(sim: &mut Sim, enable: bool) -> CompHandle<NonConstOptTop> {
        let sink = if enable {
            Some(sim.add_named("sink", SinkX::construct()))
        } else {
            None
        };
        sim.add_named("top", NonConstOptTop::cl_new(sink))
    }
}
#[cl_impl]
impl NonConstOptTop {}
"#;

fn sources() -> Vec<SourceFile> {
    vec![SourceFile::new("p4_rulings.rs", SRC)]
}

fn cfg(top: &str, enable: Option<i64>) -> DesignConfig {
    let mut c = DesignConfig::new(top);
    if let Some(v) = enable {
        c.top = EmitConfig::new(top).const_param("ENABLE", v);
    }
    c
}

fn prefixes(design: &ratchet_sv::EmittedDesign) -> Vec<&str> {
    design.ports.iter().map(|p| p.prefix.as_str()).collect()
}

/// Ruling 1: absent `Option<CompHandle>` with no binds emits a
/// design in which the child does not exist — no instance, no
/// module, no ports, no tied-off stub.
#[test]
fn absent_option_child_no_binds_emits_without_child() {
    let design = emit_design(&sources(), &cfg("OptNoneTop", None))
        .expect("absent Option child with no binds must emit (topology is config)");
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
    assert_eq!(prefixes(&design), Vec::<&str>::new(), "no ports for absent child");
    assert!(
        !design.sv.contains("SinkX") && !design.sv.contains("sink_recv"),
        "no tied-off absent-child stub in SV:\n{}",
        design.sv
    );
}

/// Ruling 1: a caller site bound to an absent optional child is
/// an emission error naming the absent child — in `construct`
/// spelling and as an explicit bind spec. The present config is
/// the control and must emit.
#[test]
fn caller_bound_to_absent_option_child_is_named_error() {
    // Absent child: the unconditional construct bind targets a
    // child that does not exist in this config.
    let e = emit_design(&sources(), &cfg("CallAbsentTop", Some(0))).unwrap_err();
    assert!(
        e.0.contains("sink"),
        "error must name the absent child `sink`: {e}"
    );

    // Same ruling through an explicit bind spec onto the absent
    // child's path.
    let c = cfg("ProdOptTop", Some(0)).bind("prod.out", "sink.recv");
    let e = emit_design(&sources(), &c).unwrap_err();
    assert!(
        e.0.contains("sink"),
        "explicit-bind error must name the absent child `sink`: {e}"
    );

    // Control: present child, construct unwrap() bind target
    // resolves and emits wired.
    let design = emit_design(&sources(), &cfg("CallAbsentTop", Some(1)))
        .expect("present optional child, unwrap() bind target resolves");
    assert!(design.instances.iter().any(|i| i.component == "SinkX"));
    assert_eq!(prefixes(&design), Vec::<&str>::new(), "prod.out wired via unwrap bind");

    // Control: present child, same explicit bind, emits wired.
    let c = cfg("ProdOptTop", Some(1)).bind("prod.out", "sink.recv");
    let design = emit_design(&sources(), &c)
        .expect("present optional child with bind must emit");
    assert!(
        design.instances.iter().any(|i| i.component == "SinkX"),
        "present child instantiated"
    );
    assert_eq!(prefixes(&design), Vec::<&str>::new(), "prod.out wired to sink.recv");
}

/// Ruling 2, constant side: an elaboration-constant condition
/// decides conditional wiring at elaboration, both branches.
#[test]
fn const_condition_wiring_both_branches() {
    // ENABLE = 1: bind taken, `out` forwards to sink.recv.
    let d1 = emit_design(&sources(), &cfg("CondBindTop", Some(1)))
        .expect("const-condition wiring, taken branch");
    assert_eq!(prefixes(&d1), vec!["out"], "enabled: forwarded out only");

    // ENABLE = 0: bind not taken; the child still exists (its
    // callee is an unbound top port) and the forwarded caller is
    // tied ready-low. This is the untaken-branch design, not a
    // runtime mux.
    let d0 = emit_design(&sources(), &cfg("CondBindTop", Some(0)))
        .expect("const-condition wiring, untaken branch");
    assert_eq!(
        prefixes(&d0),
        vec!["out", "sink_recv"],
        "disabled: sink unbound + out tied low"
    );
    assert!(d0.sv.contains("assign out_ready = 1'b0;"), "{}", d0.sv);
    assert!(
        d0.instances.iter().any(|i| i.component == "SinkX"),
        "child exists in both branches of a conditional bind"
    );
}

/// Ruling 2, non-constant side: wiring (bind or optional-child
/// creation) under a condition that is not an elaboration
/// constant is a named error mentioning the elaboration-constant
/// requirement. Ruled spec, not a hole.
#[test]
fn non_const_condition_wiring_is_named_error() {
    for top in ["NonConstTop", "NonConstOptTop"] {
        let e = emit_design(&sources(), &cfg(top, None)).unwrap_err();
        let normalized = e.0.replace('-', " ");
        assert!(
            normalized.contains("elaboration constant"),
            "{top}: error must mention the elaboration-constant requirement: {e}"
        );
    }
}

/// Ruling 1: two configs of one optional-child design are two
/// different designs — present config instantiates and ports the
/// child, absent config has neither; no shared tied-off shape.
#[test]
fn two_config_option_specialization() {
    let present = emit_design(&sources(), &cfg("OptCfgTop", Some(1)))
        .expect("present config emits");
    assert!(
        present.instances.iter().any(|i| i.component == "SinkX"),
        "present config instantiates the child"
    );
    assert_eq!(prefixes(&present), vec!["sink_recv"], "present config ports");

    let absent = emit_design(&sources(), &cfg("OptCfgTop", Some(0)))
        .expect("absent config emits as its own design (topology is config)");
    assert!(
        absent.instances.iter().all(|i| i.component != "SinkX"),
        "absent config has no child instance"
    );
    assert_eq!(prefixes(&absent), Vec::<&str>::new(), "absent config ports");
    assert_ne!(present.sv, absent.sv, "two configs are two designs");
    assert_ne!(present.modules, absent.modules, "module sets differ per config");
}
