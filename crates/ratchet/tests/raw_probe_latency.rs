//! Raw probe/latency trampoline substitution (batch
//! 10b): descriptor sample/apply/clear-force and
//! advance/clear trampolines replace the typed
//! closures at elaborate.

use ratchet::{
    cl_component, cl_impl, LatencyCaller, LatencyState, Probe, RawCompDesc, RawMethodDesc,
    RawProbeDesc, Sim,
};

#[cl_component]
pub struct Unit {
    #[state(default = 0)]
    pub val: u64,
    #[probe(layer = "debug", expr = self.val + 1)]
    pub val_probe: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.val)]
    pub val_force: Probe<u64>,
}

impl Unit {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Unit {
    #[latency(2, pipelined)]
    pub fn compute(&self, x: u64) -> u64 {
        x * 10
    }
    #[commit]
    pub fn bump(&mut self) {
        self.val += 1;
    }
}

#[cl_component]
pub struct Driver {
    #[caller]
    pub unit: LatencyCaller<u64, u64>,
}

impl Driver {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Driver {
    #[once]
    pub fn drive(&mut self) {
        if self.unit.rdy() {
            self.unit.call(3);
        }
        if self.unit.resp_valid() {
            let _ = self.unit.resp();
        }
    }
}

unsafe extern "C" fn raw_sample(instance: u64, _desc: u64) -> i32 {
    let c = &*(instance as *const Unit);
    c.val_probe.__cl_store(c.val + 1000);
    0
}
unsafe extern "C" fn raw_sample_force(instance: u64, _desc: u64) -> i32 {
    let c = &*(instance as *const Unit);
    c.val_force.__cl_store_opt(Some(c.val + 2000));
    0
}
unsafe extern "C" fn raw_apply(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Unit);
    if let Some(v) = c.val_force.forced() {
        c.val = v + 500;
    }
    0
}
unsafe extern "C" fn raw_clear_force(instance: u64, _desc: u64) -> i32 {
    let c = &*(instance as *const Unit);
    c.val_force.__cl_forced_cell().set(None);
    c.val_probe.__cl_store(777);
    0
}
unsafe extern "C" fn raw_advance(state: u64, _desc: u64) -> i32 {
    // Advance twice as fast as typed: countdown -= 2.
    let s = &mut *(state as *mut LatencyState<u64>);
    for i in 0..s.len {
        let idx = (s.head + i) % s.cap;
        let e = &mut *s.entries.add(idx);
        e.countdown = e.countdown.saturating_sub(2);
    }
    0
}
unsafe extern "C" fn raw_clear(state: u64, _desc: u64) -> i32 {
    let s = &mut *(state as *mut LatencyState<u64>);
    s.head = 0;
    s.len = 0;
    0
}

static DESC: RawCompDesc = RawCompDesc {
    name: "Unit",
    loc_file: "", loc_line: 0,
    mangled: "Unit",
    synth: "none",
    instance_size: 0,
    fields: &[],
    actions: &[],
    methods: &[RawMethodDesc {
        name: "compute",
        loc_file: "", loc_line: 0,
        family: false,
        vis: Some("pipe"),
        latency_cycles: 2,
        latency_kind: Some("pipelined"),
        call: None,
        rdy: None,
        resp_size: 8,
        resp_align: 8,
        entry_stride: 16,
        payload_off: 8,
        advance_fn: Some(raw_advance),
        clear_fn: Some(raw_clear),
        arg_leaves: &[],
        ret_leaves: &[],
        resp_leaves: &[],
        summary: &[],
        guard_summary: &[],
    }],
    caller_fields: &[],
    reset: &[],
    auto_commit: &[],
    clear: &[],
    reset_fn: None,
    auto_commit_fn: None,
    clear_fn: None,
    probes: &[
        RawProbeDesc {
            name: "val_probe",
            loc_file: "", loc_line: 0,
            layer: "debug",
            rw: false,
            apply_at_end: false,
            sample_fn: Some(raw_sample),
            apply_fn: None,
            clear_force_fn: Some(raw_clear_force),
        },
        RawProbeDesc {
            name: "val_force",
            loc_file: "", loc_line: 0,
            layer: "debug",
            rw: true,
            apply_at_end: false,
            sample_fn: Some(raw_sample_force),
            apply_fn: Some(raw_apply),
            clear_force_fn: Some(raw_clear_force),
        },
    ],
    trace_fields: &[],
    fault_panic: None,
};

#[test]
fn tick_runs_raw_probe_and_latency_trampolines() {
    let mut sim = Sim::new();
    let unit = sim.add_named("unit", Unit::construct());
    let driver = sim.add_named("driver", Driver::construct());
    ratchet::bind_latency(&mut driver.borrow_mut().unit, &unit, Unit::compute_ref());
    sim.__cl_register_raw(unit.id(), unit.__cl_raw_ptr() as u64, 0, &DESC);
    sim.elaborate().unwrap();
    // sample x2 + apply + clear_force x2; advance + clear.
    assert_eq!(sim.__cl_raw_probe_count(), 5);
    assert_eq!(sim.__cl_raw_latency_count(), 2);

    // Reset tick: raw clear (latency), raw clear_force
    // (probe store 777), then raw sample overwrites.
    sim.tick_reset();
    let probe = sim.probe::<u64>("unit.val_probe");
    assert_eq!(probe.sample(), Some(1000));
    let force = sim.probe::<u64>("unit.val_force");
    assert_eq!(force.sample(), Some(2000));

    // Held force: raw apply adds 500 at tick boundary.
    force.force(10);
    sim.tick();
    assert_eq!(unit.borrow().val, 510);
    force.release();

    // Latency: accept in tick, raw advance (-2) makes
    // resp_valid next tick (typed would need 2 ticks).
    // Driver accepts every tick while rdy and drains.
    sim.tick();
    sim.tick();
    // No panic from resp on invalid; queue drains via
    // raw advance. (Exact resp value is covered by the
    // typed latency tests; here the substitution count
    // and no-fault ticking are the assertion.)
}
