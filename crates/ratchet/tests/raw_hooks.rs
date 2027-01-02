//! Raw hook trampoline substitution (batch 10a): a
//! dual-registered descriptor's reset/auto-commit/clear
//! trampolines replace the typed hook closures at
//! elaborate, so tick/reset run the table entries.

use ratchet::{cl_component, cl_impl, Next, Pending, RawCompDesc, Sim};

#[cl_component]
pub struct Stage {
    #[state(default = 7)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[pending]
    pub req: Pending<u64>,
}

impl Stage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Stage {
    #[commit]
    pub fn consume_req(&mut self) {
        let _ = self.req.try_consume();
    }
}

unsafe extern "C" fn raw_reset(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Stage);
    c.val = 1000;
    c.val_next.__cl_invalidate();
    c.req.__cl_invalidate();
    0
}
unsafe extern "C" fn raw_auto_commit(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Stage);
    if c.val_next.valid() {
        c.val = c.val_next.peek() + 100;
    }
    0
}
unsafe extern "C" fn raw_clear(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Stage);
    c.req.__cl_clear_consumed();
    c.val_next.__cl_clear();
    c.val += 1;
    0
}

static DESC: RawCompDesc = RawCompDesc {
    name: "Stage",
    loc_file: "", loc_line: 0,
    mangled: "Stage",
    synth: "none",
    instance_size: 0,
    fields: &[],
    actions: &[],
    methods: &[],
    caller_fields: &[],
    reset: &[],
    auto_commit: &[],
    clear: &[],
    reset_fn: Some(raw_reset),
    auto_commit_fn: Some(raw_auto_commit),
    clear_fn: Some(raw_clear),
    probes: &[],
    trace_fields: &[],
    fault_panic: None,
};

#[test]
fn tick_and_reset_run_raw_hook_trampolines() {
    let mut sim = Sim::new();
    let h = sim.add_named("s", Stage::construct());
    sim.__cl_register_raw(h.id(), h.__cl_raw_ptr() as u64, 0, &DESC);
    sim.elaborate().unwrap();
    assert_eq!(sim.__cl_raw_hook_count(), 3);
    // tick_reset runs the raw reset, not the typed
    // default-7 reset.
    sim.tick_reset();
    assert_eq!(h.borrow().val, 1000);
    // Drive next/pending through the typed methods,
    // then tick: auto-commit adds 100 (raw), clear
    // adds 1 (raw) and drops the next valid bit.
    h.borrow_mut().val_next.set(5);
    h.borrow_mut().req.set(9);
    sim.tick();
    assert_eq!(h.borrow().val, 106);
    assert!(!h.borrow().val_next.valid());
    // Second tick: next invalid, auto-commit no-op,
    // clear still adds 1.
    sim.tick();
    assert_eq!(h.borrow().val, 107);
}
