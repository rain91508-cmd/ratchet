//! Probe layers (spec §1, ruled 2026-12-22 Q6–Q9): separate
//! computed probe fields, typed handles sampled end-of-tick, flat
//! layer registry + toggle, snapshot export, and the checked-code
//! read ban (macro const-assert + elaboration backstop).

use ratchet::{bind, cl_component, cl_impl, Caller, Next, Pending, Probe, Sim};

#[cl_component]
pub struct Fetch {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    /// Computed probe (Q6): expression over settled fields,
    /// evaluated end-of-tick when layer `debug` is enabled.
    #[probe(layer = "debug", expr = self.pc + self.base)]
    pub pc_probe: Probe<u64>,
    #[probe(layer = "perf", expr = self.pc.wrapping_mul(2))]
    pub pc_x2: Probe<u64>,
}

impl Fetch {
    pub fn construct(base: u64) -> Self {
        Self::cl_new(base)
    }
}

#[cl_impl]
impl Fetch {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) {
        self.redir.set(v);
    }

    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}

fn fetch_sim() -> (Sim, Caller<u64, ()>) {
    let mut sim = Sim::new();
    let f = sim.add_named("fetch", Fetch::construct(0x1000));
    let mut prod = Caller::unbound();
    bind(&mut prod, &f, Fetch::redirect_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    (sim, prod)
}

#[test]
fn computed_probe_sampled_end_of_tick() {
    let (mut sim, mut prod) = fetch_sim();
    let pc = sim.probe::<u64>("fetch.pc_probe");
    assert_eq!(pc.path(), "fetch.pc_probe");
    assert_eq!(pc.layer(), "debug");
    assert_eq!(pc.sample(), None, "no tick yet");
    sim.tick_reset();
    assert_eq!(pc.sample(), Some(0x1000), "reset tick samples pc=0 + base");
    sim.tick(); // step sets pc_next=4; pc commits next tick
    assert_eq!(pc.sample(), Some(0x1000));
    sim.tick(); // COMMIT pc=4, step sets pc_next=8
    assert_eq!(pc.sample(), Some(0x1004));
    sim.tick_with(|| {
        assert!(prod.try_call(0x200).is_some());
    });
    sim.tick(); // redir consumed, pc_next=0x200
    sim.tick(); // pc=0x200 committed, step advances pc_next
    assert_eq!(pc.sample(), Some(0x1204));
}

#[test]
fn layer_registry_and_toggle() {
    let (mut sim, _prod) = fetch_sim();
    assert_eq!(sim.layers(), vec!["debug".to_string(), "perf".to_string()]);
    assert!(sim.layer_enabled("debug"));
    assert!(!sim.layer_enabled("nope"));
    let pc = sim.probe::<u64>("fetch.pc_probe");
    let x2 = sim.probe::<u64>("fetch.pc_x2");
    sim.tick_reset();
    sim.tick();
    sim.tick(); // pc=4 committed
    assert_eq!(pc.sample(), Some(0x1004));
    assert_eq!(x2.sample(), Some(8));
    sim.set_layer("debug", false);
    assert!(!sim.layer_enabled("debug"));
    sim.tick();
    sim.tick(); // pc advances; debug stale, perf live
    assert_eq!(pc.sample(), Some(0x1004), "disabled layer: stale, not cleared");
    assert_eq!(x2.sample(), Some(24));
    sim.set_layer("debug", true);
    sim.tick();
    assert_eq!(pc.sample(), Some(0x1010));
}

#[test]
#[should_panic(expected = "names no declared probe layer")]
fn set_layer_unknown_is_named_error() {
    let (mut sim, _prod) = fetch_sim();
    sim.set_layer("debg", false);
}

#[test]
#[should_panic(expected = "no probe at `fetch.nope`")]
fn probe_unknown_path_is_named_error() {
    let (sim, _prod) = fetch_sim();
    let _ = sim.probe::<u64>("fetch.nope");
}

#[test]
#[should_panic(expected = "has type u64, not u32")]
fn probe_type_mismatch_is_named_error() {
    let (sim, _prod) = fetch_sim();
    let _ = sim.probe::<u32>("fetch.pc_probe");
}

#[test]
fn snapshot_exports_probes_and_layers() {
    let (sim, _prod) = fetch_sim();
    let snap = sim.design_snapshot();
    assert_eq!(snap.layers, vec!["debug".to_string(), "perf".to_string()]);
    assert_eq!(snap.probes.len(), 2);
    let p = &snap.probes[0];
    assert_eq!(p.path, "fetch.pc_probe");
    assert_eq!(p.layer, "debug");
    assert_eq!(p.leaves.len(), 1);
    assert_eq!(p.leaves[0].path, vec!["fetch", "pc_probe"]);
    assert_eq!(p.leaves[0].width, 64);
    // Probe fields are not FST signals; design signals are.
    assert!(snap
        .trace_signals
        .iter()
        .all(|d| d.path.last().map(|s| s.as_str()) != Some("pc_probe")));
    assert!(snap
        .trace_signals
        .iter()
        .any(|d| d.path == vec!["fetch", "pc"]));
    // Field record carries class + layer.
    let f = snap.components[0]
        .fields
        .iter()
        .find(|f| f.info.name == "pc_probe")
        .expect("probe field in snapshot");
    assert_eq!(f.info.class, ratchet::FieldClass::Probe);
    assert_eq!(f.info.probe_layer.as_deref(), Some("debug"));
    assert!(f.trace_defs.is_empty());
}
