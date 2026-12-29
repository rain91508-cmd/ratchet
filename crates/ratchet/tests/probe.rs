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

// ---------- force/release (Q7) ----------

use ratchet::Poison;

#[cl_component]
pub struct ForceFetch {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    #[state(uninit)]
    pub secret: Poison<u64>,
    #[state(default = [0; 4])]
    pub regs: [u64; 4],
    #[next]
    pub regs_next: Next<[u64; 4]>,
    #[probe(rw, layer = "debug", target = self.pc)]
    pub pc_force: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.redir)]
    pub redir_force: Probe<u64>,
    #[probe(rw, layer = "perf", target = self.pc_next)]
    pub next_force: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.secret)]
    pub secret_force: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.regs[2])]
    pub reg_force: Probe<u64>,
    #[probe(layer = "debug", expr = self.pc + 1)]
    pub pc_plus: Probe<u64>,
}

impl ForceFetch {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ForceFetch {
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
        let mut r = self.regs;
        r[2] = r[2] + 1;
        self.regs_next.set(r);
    }
}

fn force_sim() -> Sim {
    let mut sim = Sim::new();
    sim.add_named("fetch", ForceFetch::construct());
    sim.elaborate().expect("elaborate");
    sim
}

#[test]
fn state_force_held_across_commit_then_release_retains() {
    let mut sim = force_sim();
    let pc = sim.probe::<u64>("fetch.pc_force");
    assert!(pc.is_rw());
    assert_eq!(pc.target(), Some("fetch.pc"));
    assert_eq!(pc.forced(), None);
    sim.tick_reset();
    sim.tick();
    sim.tick(); // pc=4 committed, pc_next=8 pending
    assert_eq!(pc.sample(), Some(4));
    pc.force(0x100);
    assert_eq!(pc.forced(), Some(0x100));
    assert_eq!(pc.sample(), Some(0x100), "force shows immediately");
    sim.tick(); // COMMIT would load pc=8; held force reapplies after COMMIT
    assert_eq!(pc.sample(), Some(0x100), "held across commit overwrite");
    sim.tick(); // ONCE computed pc_next=0x104; commit loads it, force reapplies
    assert_eq!(pc.sample(), Some(0x100));
    pc.release();
    assert_eq!(pc.forced(), None);
    sim.tick(); // pc_next=0x104 (computed from forced pc) commits: retained
    assert_eq!(pc.sample(), Some(0x104), "release retains, no restore");
    sim.tick();
    assert_eq!(pc.sample(), Some(0x108));
}

#[test]
fn pending_force_injects_and_reinjects_while_held() {
    let mut sim = force_sim();
    let redir = sim.probe::<u64>("fetch.redir_force");
    let pc = sim.probe::<u64>("fetch.pc_force");
    sim.tick_reset();
    assert_eq!(redir.sample(), None, "invalid slot samples None");
    redir.force(0x200);
    assert_eq!(redir.sample(), Some(0x200));
    sim.tick(); // step consumes forced redir -> pc_next=0x200
    sim.tick(); // pc=0x200; held force re-injects after COMMIT clear
    assert_eq!(pc.sample(), Some(0x200));
    sim.tick(); // consumed again -> pc_next=0x200 again (not pc+4)
    sim.tick();
    assert_eq!(pc.sample(), Some(0x200), "held pending force re-injects");
    redir.release();
    sim.tick(); // no injection: pc_next = pc+4
    sim.tick();
    assert_eq!(pc.sample(), Some(0x204));
    assert_eq!(redir.sample(), None, "released + consumed: invalid again");
}

#[test]
fn next_force_overrides_design_write_at_end_of_once() {
    let mut sim = force_sim();
    let next = sim.probe::<u64>("fetch.next_force");
    let pc = sim.probe::<u64>("fetch.pc_force");
    sim.tick_reset();
    sim.tick(); // pc_next=4
    assert_eq!(next.sample(), Some(4));
    next.force(0x300);
    sim.tick(); // COMMIT pc=4; ONCE sets pc_next=8; force overrides to 0x300
    assert_eq!(next.sample(), Some(0x300));
    sim.tick(); // COMMIT pc=0x300; ONCE sets 0x304; override again
    assert_eq!(pc.sample(), Some(0x300));
    assert_eq!(next.sample(), Some(0x300), "held next force pins pc");
    next.release();
    sim.tick(); // COMMIT pc=0x300 (retained next), ONCE sets 0x304
    sim.tick();
    assert_eq!(pc.sample(), Some(0x304));
}

#[test]
fn poison_and_array_element_force() {
    let mut sim = force_sim();
    let secret = sim.probe::<u64>("fetch.secret_force");
    let reg = sim.probe::<u64>("fetch.reg_force");
    assert_eq!(reg.target(), Some("fetch.regs[2]"));
    sim.tick_reset();
    assert_eq!(secret.sample(), None, "uninit Poison samples None");
    secret.force(42);
    assert_eq!(secret.sample(), Some(42), "force initializes Poison");
    sim.tick();
    assert_eq!(secret.sample(), Some(42));
    secret.release();
    reg.force(1000);
    sim.tick(); // step increments regs[2] in ONCE; held force reapplies after COMMIT
    assert_eq!(reg.sample(), Some(1000), "held array-element force");
    reg.release();
    sim.tick(); // increments from retained 1000
    assert_eq!(reg.sample(), Some(1001));
}

#[test]
fn reset_clears_held_force() {
    let mut sim = force_sim();
    let pc = sim.probe::<u64>("fetch.pc_force");
    sim.tick_reset();
    pc.force(0x100);
    sim.tick();
    assert_eq!(pc.sample(), Some(0x100));
    sim.tick_reset();
    assert_eq!(pc.forced(), None, "reset clears held forces");
    assert_eq!(pc.sample(), Some(0));
    sim.tick();
    sim.tick();
    assert_eq!(pc.sample(), Some(4), "no reapply after reset");
}

#[test]
#[should_panic(expected = "force on read-only probe")]
fn force_read_only_probe_is_named_error() {
    let sim = force_sim();
    sim.probe::<u64>("fetch.pc_plus").force(1);
}

#[test]
#[should_panic(expected = "release on read-only probe")]
fn release_read_only_probe_is_named_error() {
    let sim = force_sim();
    sim.probe::<u64>("fetch.pc_plus").release();
}

#[test]
#[should_panic(expected = "while layer \"debug\" is disabled")]
fn force_disabled_layer_is_named_error() {
    let mut sim = force_sim();
    let pc = sim.probe::<u64>("fetch.pc_force");
    sim.set_layer("debug", false);
    pc.force(1);
}

#[test]
#[should_panic(expected = "with held probe force")]
fn disable_layer_with_held_force_is_named_error() {
    let mut sim = force_sim();
    let pc = sim.probe::<u64>("fetch.pc_force");
    pc.force(1);
    sim.set_layer("debug", false);
}

#[test]
fn force_during_tick_is_named_error() {
    let mut sim = Sim::new();
    let f = sim.add_named("fetch", ForceFetch::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &f, ForceFetch::redirect_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_reset();
    let pc = sim.probe::<u64>("fetch.pc_force");
    let pc2 = pc.clone();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        sim.tick_with(|| {
            pc2.force(1);
        });
    }));
    let err = result.expect_err("force during tick must panic");
    let msg = err
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| err.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default();
    assert!(msg.contains("during a tick"), "{msg}");
    assert_eq!(pc.forced(), None, "rejected force did not apply");
    // Between ticks the same handle forces fine (ticking guard
    // cleared even though the tick panicked).
    pc.force(7);
    assert_eq!(pc.forced(), Some(7));
}

#[test]
fn snapshot_exports_rw_target() {
    let sim = force_sim();
    let snap = sim.design_snapshot();
    let p = snap
        .probes
        .iter()
        .find(|p| p.path == "fetch.pc_force")
        .expect("rw probe in snapshot");
    assert_eq!(p.target.as_deref(), Some("fetch.pc"));
    let ro = snap
        .probes
        .iter()
        .find(|p| p.path == "fetch.pc_plus")
        .expect("read probe in snapshot");
    assert_eq!(ro.target, None);
    let f = snap.components[0]
        .fields
        .iter()
        .find(|f| f.info.name == "pc_force")
        .expect("probe field");
    assert_eq!(f.info.probe_target.as_deref(), Some("pc"));
    // Forced target traces under its own FST name; probe field
    // itself is not an FST signal.
    assert!(snap
        .trace_signals
        .iter()
        .any(|d| d.path == vec!["fetch", "pc"]));
    assert!(snap
        .trace_signals
        .iter()
        .all(|d| d.path.last().map(|s| s.as_str()) != Some("pc_force")));
}

// ---- Stateful probes (accumulators) ----
//
// `#[probe(state, layer, default)] ProbeState<T>`: written only
// through `probe!(self.x <op> expr)` in checked code, read only
// from the testbench (handle sample / borrow get), excluded
// from SV/formal/FST/KDB signals. A disabled layer skips the
// update whole, RHS included.

use ratchet::{probe, FieldClass, ProbeState};

#[cl_component]
pub struct Perf {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    pub divisor: u64,
    #[probe(state, layer = "perf", default = 0)]
    pub cycles: ProbeState<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub peak: ProbeState<u64>,
    #[probe(state, layer = "perf", default = 100)]
    pub budget: ProbeState<u64>,
    #[probe(state, layer = "perf", default = 1)]
    pub scale: ProbeState<u64>,
    #[probe(state, layer = "debug", default = 0)]
    pub ratio: ProbeState<u64>,
    #[probe(layer = "perf", expr = self.pc)]
    pub pc_probe: Probe<u64>,
}

impl Perf {
    pub fn construct(divisor: u64) -> Self {
        Self::cl_new(divisor)
    }
}

#[cl_impl]
impl Perf {
    #[callee(vis = bypass)]
    pub fn bump(&mut self, v: u64) {
        probe!(self.peak = self.peak.max(v));
        probe!(self.budget -= 1);
        probe!(self.scale *= 3);
    }

    #[once]
    pub fn step(&mut self) {
        probe!(self.cycles += 1);
        probe!(self.ratio += 100 / self.divisor);
        self.pc_next.set(self.pc + 4);
    }

    #[commit]
    pub fn commit_pc(&mut self) {
        // Commit-phase updates run at the commit program point.
        probe!(self.cycles += 10);
    }
}

fn perf_sim(divisor: u64) -> (Sim, ratchet::CompHandle<Perf>, Caller<u64, ()>) {
    let mut sim = Sim::new();
    let p = sim.add_named("perf", Perf::construct(divisor));
    let mut bump = Caller::unbound();
    bind(&mut bump, &p, Perf::bump_ref());
    sim.declare_external(&bump);
    sim.elaborate().expect("elaborate");
    (sim, p, bump)
}

#[test]
fn stateful_probe_accumulates_and_reads_from_testbench() {
    let (mut sim, perf, mut bump) = perf_sim(4);
    let cycles = sim.probe::<u64>("perf.cycles");
    assert!(cycles.is_state());
    assert!(!cycles.is_rw());
    assert_eq!(cycles.target(), None);
    assert_eq!(cycles.layer(), "perf");
    // Always Some: the accumulator exists before any tick.
    assert_eq!(cycles.sample(), Some(0));
    assert_eq!(perf.borrow().cycles.get(), 0);
    assert_eq!(perf.borrow().budget.get(), 100);
    assert_eq!(perf.borrow().scale.sample(), Some(1));

    sim.tick_reset();
    // Reset tick: accumulator at default (commit/once updates
    // do not run on the reset tick).
    assert_eq!(cycles.sample(), Some(0));
    sim.tick();
    // once += 1, commit += 10.
    assert_eq!(cycles.sample(), Some(11));
    assert_eq!(perf.borrow().ratio.get(), 25);
    sim.tick_with(|| assert!(bump.try_call(7).is_some()));
    assert_eq!(perf.borrow().peak.get(), 7);
    assert_eq!(perf.borrow().budget.get(), 99);
    assert_eq!(perf.borrow().scale.get(), 3);
    sim.tick_with(|| assert!(bump.try_call(3).is_some()));
    assert_eq!(perf.borrow().peak.get(), 7, "max accumulation keeps peak");
    assert_eq!(perf.borrow().budget.get(), 98);
    assert_eq!(perf.borrow().scale.get(), 9);
    // cycles: 11 per tick, 3 ticks since reset.
    assert_eq!(cycles.sample(), Some(33));
    // Computed probe on the same layer still samples end-of-tick.
    let pc_probe = sim.probe::<u64>("perf.pc_probe");
    assert!(!pc_probe.is_state());
    assert_eq!(pc_probe.sample(), Some(perf.borrow().pc));
}

#[test]
fn stateful_probe_layer_toggle_skips_updates_and_rhs() {
    // divisor = 0: the ratio RHS would divide by zero if
    // evaluated. With `debug` disabled the update is skipped
    // whole, RHS included, so ticks run clean.
    let (mut sim, perf, _bump) = perf_sim(0);
    sim.set_layer("debug", false);
    sim.tick_reset();
    sim.tick();
    sim.tick();
    assert_eq!(perf.borrow().ratio.get(), 0);
    // The perf layer is unaffected.
    assert_eq!(perf.borrow().cycles.get(), 22);

    // Disabling perf retains the accumulated value; updates
    // resume from it on re-enable.
    sim.set_layer("perf", false);
    sim.tick();
    sim.tick();
    assert_eq!(perf.borrow().cycles.get(), 22, "disabled: retained, not cleared");
    sim.set_layer("perf", true);
    sim.tick();
    assert_eq!(perf.borrow().cycles.get(), 33);
}

#[test]
fn stateful_probe_reset_restores_default_even_disabled() {
    let (mut sim, perf, mut bump) = perf_sim(2);
    sim.tick_reset();
    sim.tick_with(|| assert!(bump.try_call(9).is_some()));
    assert_eq!(perf.borrow().peak.get(), 9);
    assert_eq!(perf.borrow().budget.get(), 99);
    sim.set_layer("perf", false);
    sim.tick_reset();
    assert_eq!(perf.borrow().peak.get(), 0, "reset restarts the accumulator");
    assert_eq!(perf.borrow().budget.get(), 100);
    assert_eq!(perf.borrow().cycles.get(), 0);
    // Still disabled: updates stay skipped after reset.
    sim.tick();
    assert_eq!(perf.borrow().cycles.get(), 0);
    sim.set_layer("perf", true);
    sim.tick();
    assert_eq!(perf.borrow().cycles.get(), 11);
}

#[test]
fn stateful_probe_snapshot_and_trace_exclusion() {
    let (sim, _perf, _bump) = perf_sim(1);
    let snap = sim.design_snapshot();
    let p = snap
        .probes
        .iter()
        .find(|p| p.path == "perf.cycles")
        .expect("cycles probe snapshot");
    assert!(p.state);
    assert_eq!(p.layer, "perf");
    assert_eq!(p.target, None);
    assert_eq!(p.leaves.len(), 1);
    assert_eq!(p.leaves[0].width, 64);
    let computed = snap
        .probes
        .iter()
        .find(|p| p.path == "perf.pc_probe")
        .expect("pc_probe snapshot");
    assert!(!computed.state);
    // No FST signal for the accumulator; field info names it.
    assert!(snap
        .trace_signals
        .iter()
        .all(|d| !d.path.iter().any(|seg| seg == "cycles")));
    let f = snap.components[0]
        .fields
        .iter()
        .find(|f| f.info.name == "cycles")
        .expect("cycles snapshot field");
    assert_eq!(f.info.class, FieldClass::Probe);
    assert!(f.info.probe_state);
    assert_eq!(f.info.probe_layer.as_deref(), Some("perf"));
    assert!(f.trace_defs.is_empty());
}

#[test]
#[should_panic(expected = "force on stateful probe")]
fn force_stateful_probe_is_named_error() {
    let (sim, _perf, _bump) = perf_sim(1);
    let cycles = sim.probe::<u64>("perf.cycles");
    cycles.force(5);
}

#[test]
#[should_panic(expected = "release on stateful probe")]
fn release_stateful_probe_is_named_error() {
    let (sim, _perf, _bump) = perf_sim(1);
    let cycles = sim.probe::<u64>("perf.cycles");
    cycles.release();
}

// ---- Probe payload values (ProbeVal<T>) ----
//
// `ProbeVal<T>` rides inside ordinary payload/state/next data:
// design code stamps, propagates, and transforms it
// (wrapping_add/wrapping_sub) but cannot read it back
// (.probe_value() is banned in checked bodies, macro scan);
// the testbench reads it via probe_value(). Zero-width in
// layout/FST/KDB: the tag leaf never appears.

use ratchet::{ClTrace, ProbeVal, SvLayout};

#[derive(Clone, Copy, Debug, ClTrace)]
pub struct TaggedEntry {
    pub data: u64,
    pub tag: ProbeVal<u64>,
}

#[derive(Clone, Copy, Debug, ClTrace)]
pub struct TaggedDelta {
    pub seqnum: ProbeVal<u64>,
    pub value: u64,
}

#[cl_component]
pub struct TagPipe {
    // Probe payload as a #[state] counter (Nova seq_ctr shape).
    #[state(default = ProbeVal::new(0))]
    pub seq_ctr: ProbeVal<u64>,
    #[next]
    pub seq_ctr_next: Next<ProbeVal<u64>>,
    // Array of probe payload state (per-entry seqnums).
    #[state(default = [ProbeVal::new(0); 4])]
    pub entry_seqnum: [ProbeVal<u64>; 4],
    #[next]
    pub entry_seqnum_next: Next<[ProbeVal<u64>; 4]>,
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<TaggedEntry>,
    #[pending(vis = bypass)]
    pub delta: Pending<TaggedDelta>,
    #[caller]
    pub send: Caller<TaggedEntry, ()>,
}

impl TagPipe {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TagPipe {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, data: u64) {
        // Stamp from the counter (advance in step, below).
        let entry = TaggedEntry { data, tag: self.seq_ctr };
        self.req.set(entry);
    }

    #[callee(vis = bypass)]
    pub fn recv_delta(&mut self, d: TaggedDelta) {
        self.delta.set(d);
    }

    #[once]
    pub fn step(&mut self) {
        if self.req.valid() {
            let entry = self.req.consume();
            // Offset transform without read (decode shape), and
            // record into the seqnum array state via next.
            let mut seqs = self.entry_seqnum;
            seqs[1] = entry.tag.wrapping_add(16);
            seqs[2] = entry.tag.wrapping_sub(1);
            self.entry_seqnum_next.set(seqs);
            // Advance the counter transform-only.
            self.seq_ctr_next.set(entry.tag.wrapping_add(1));
            self.acc_next.set(self.acc + entry.data);
            let _ = self.send.try_call(entry);
        }
        if self.delta.valid() {
            let d = self.delta.consume();
            let mut seqs = self.entry_seqnum;
            seqs[3] = d.seqnum;
            self.entry_seqnum_next.set(seqs);
        }
    }
}

#[cl_component]
pub struct TagSink {
    #[pending]
    pub req: Pending<TaggedEntry>,
    #[state(default = 0)]
    pub seen: u64,
}

impl TagSink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TagSink {
    #[callee]
    pub fn recv(&mut self, e: TaggedEntry) {
        self.req.set(e);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let e = self.req.consume();
            self.seen = self.seen + e.data;
        }
    }
}

#[test]
fn probe_val_propagates_and_reads_from_testbench() {
    // Value surface: new/From/Default, opaque Debug, wrapping.
    assert_eq!(ProbeVal::new(7u64).probe_value(), 7);
    assert_eq!(ProbeVal::<u64>::from(8).probe_value(), 8);
    assert_eq!(ProbeVal::<u64>::default().probe_value(), 0);
    assert_eq!(ProbeVal::new(u64::MAX).wrapping_add(1).probe_value(), 0);
    assert_eq!(ProbeVal::new(0u64).wrapping_sub(1).probe_value(), u64::MAX);
    assert_eq!(ProbeVal::new(3usize).wrapping_add(2).probe_value(), 5);
    assert_eq!(ProbeVal::new(-1i64).wrapping_sub(1).probe_value(), -2);
    assert_eq!(format!("{:?}", ProbeVal::new(42u64)), "ProbeVal(..)");
    let entry_dbg = format!(
        "{:?}",
        TaggedEntry { data: 1, tag: ProbeVal::new(42) }
    );
    assert!(entry_dbg.contains("ProbeVal(..)"), "{entry_dbg}");
    assert!(!entry_dbg.contains("42"), "tag must not leak: {entry_dbg}");

    // Layout: tag is zero-width; entry packs as data alone.
    let layout = TaggedEntry::sv_layout().expect("entry layout");
    assert_eq!(layout.width, 64);
    assert_eq!(
        layout.describe(),
        "struct TaggedEntry<64>{data:u64@0,tag:probe-val<0>(u64)@64}"
    );
    assert_eq!(
        <[ProbeVal<u64>; 4] as SvLayout>::sv_layout().unwrap().width,
        0
    );

    let mut sim = Sim::new();
    let pipe = sim.add_named("pipe", TagPipe::construct());
    let sink = sim.add_named("sink", TagSink::construct());
    bind(&mut pipe.borrow_mut().send, &sink, TagSink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &pipe, TagPipe::recv_ref());
    let mut dprod = Caller::unbound();
    bind(&mut dprod, &pipe, TagPipe::recv_delta_ref());
    sim.declare_external(&prod);
    sim.declare_external(&dprod);
    sim.elaborate().expect("elaborate");

    // FST/KDB trace leaves exclude every probe payload leaf:
    // no tag/seqnum/seq_ctr/entry_seqnum signal, data present.
    let snap = sim.design_snapshot();
    for seg in ["tag", "seqnum", "seq_ctr", "entry_seqnum"] {
        assert!(
            snap.trace_signals
                .iter()
                .all(|d| !d.path.iter().any(|s| s == seg || s.starts_with(&format!("{seg}[")))),
            "probe payload leaf {seg} in trace signals: {:?}",
            snap.trace_signals.iter().map(|d| d.dotted()).collect::<Vec<_>>()
        );
    }
    assert!(snap
        .trace_signals
        .iter()
        .any(|d| d.path == vec!["pipe", "req", "payload", "data"]));

    sim.tick_reset();
    assert_eq!(pipe.borrow().seq_ctr.probe_value(), 0);
    // Stamp tag 0, counter advances to 1 (next commits next tick).
    sim.tick_with(|| assert!(prod.try_call(10).is_some()));
    sim.tick(); // req consumed in step; entry forwarded to sink
    sim.tick(); // next values committed
    assert_eq!(pipe.borrow().seq_ctr.probe_value(), 1);
    assert_eq!(pipe.borrow().entry_seqnum[1].probe_value(), 16, "tag 0 + 16");
    assert_eq!(pipe.borrow().entry_seqnum[2].probe_value(), u64::MAX, "tag 0 - 1 wraps");
    assert_eq!(pipe.borrow().acc, 10);
    // Delta payload propagates its seqnum into array state.
    sim.tick_with(|| {
        assert!(dprod
            .try_call(TaggedDelta { seqnum: ProbeVal::new(99), value: 5 })
            .is_some())
    });
    sim.tick();
    sim.tick();
    assert_eq!(pipe.borrow().entry_seqnum[3].probe_value(), 99);
    // Second entry stamps tag 1.
    sim.tick_with(|| assert!(prod.try_call(20).is_some()));
    sim.tick();
    sim.tick();
    assert_eq!(pipe.borrow().entry_seqnum[1].probe_value(), 17, "tag 1 + 16");
    assert_eq!(pipe.borrow().seq_ctr.probe_value(), 2);
}
