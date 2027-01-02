//! Raw exec trampoline tick substitution (batch 9f):
//! a dual-registered descriptor's exec trampoline
//! replaces the typed once/commit exec closure at
//! elaborate, so tick runs the table entry, not the
//! typed method.

use ratchet::{
    cl_component, cl_impl, RawActionDesc, RawCompDesc, Sim,
};

#[cl_component]
pub struct Counter {
    #[state(default = 0)]
    pub val: u64,
}

impl Counter {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Counter {
    #[commit]
    pub fn inc(&mut self) {
        self.val += 1;
    }
}

unsafe extern "C" fn raw_inc(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Counter);
    c.val += 100;
    0
}

static DESC: RawCompDesc = RawCompDesc {
    name: "Counter",
    loc_file: "", loc_line: 0,
    mangled: "Counter",
    synth: "none",
    instance_size: 0,
    fields: &[],
    actions: &[RawActionDesc {
        name: "inc",
        loc_file: "", loc_line: 0,
        kind: "commit",
        exec: Some(raw_inc),
        summary: &[],
    }],
    methods: &[],
    caller_fields: &[],
    reset: &[],
    auto_commit: &[],
    clear: &[],
    reset_fn: None,
    auto_commit_fn: None,
    clear_fn: None,
    probes: &[],
    trace_fields: &[],
    fault_panic: None,
};

#[test]
fn tick_runs_raw_exec_trampoline() {
    let mut sim = Sim::new();
    let h = sim.add_named("c", Counter::construct());
    sim.__cl_register_raw(h.id(), h.__cl_raw_ptr() as u64, 0, &DESC);
    sim.elaborate().unwrap();
    assert_eq!(sim.__cl_raw_exec_count(), 1);
    sim.tick();
    sim.tick();
    assert_eq!(h.borrow().val, 200);
}
