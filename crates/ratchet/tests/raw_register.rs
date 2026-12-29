//! Descriptor-only registration + bind (batch 10d):
//! components register purely from `RawCompDesc`
//! tables (`__cl_add_raw_named`, no derive
//! registration closures) and bind through
//! `__cl_bind_raw`; elaborate/tick/trace then run
//! over the table-built records.

use ratchet::{
    cl_component, cl_impl, Caller, Next, Pending, RawActionDesc, RawCallerFieldDesc,
    RawCompDesc, RawFieldDesc, RawHookDesc, RawMethodDesc, RawTraceField, RawTraceLeaf,
    Sim,
};

#[cl_component]
pub struct Sink {
    #[state(default = 0)]
    pub val: u64,
    #[pending]
    pub req: Pending<u64>,
}

#[cl_impl]
impl Sink {
    #[callee]
    pub fn recv(&mut self, x: u64) {
        self.req.set(x);
    }
    #[commit]
    pub fn consume(&mut self) {
        if let Some(v) = self.req.try_consume() {
            self.val += v;
        }
    }
}

#[cl_component]
pub struct Source {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
    #[caller]
    pub out: Caller<u64, ()>,
}

#[cl_impl]
impl Source {
    #[once]
    pub fn send(&mut self) {
        if self.out.rdy() {
            self.out.call(41);
            self.count_next.set(self.count + 1);
        }
    }
}

// Hand trampolines standing in for frontend-compiled
// ones (same ABIs).
unsafe extern "C" fn sink_recv(
    instance: u64,
    _index: u64,
    args: u64,
    _out: u64,
    _desc: u64,
    _entry: u64,
) -> i32 {
    let c = &mut *(instance as *mut Sink);
    c.req.set(*(args as *const u64));
    0
}
unsafe extern "C" fn sink_recv_rdy(
    instance: u64,
    _index: u64,
    _desc: u64,
    _entry: u64,
) -> i32 {
    let c = &*(instance as *const Sink);
    if c.req.valid() {
        0
    } else {
        1
    }
}
unsafe extern "C" fn sink_consume(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Sink);
    if let Some(v) = c.req.try_consume() {
        c.val += v;
    }
    0
}
unsafe extern "C" fn sink_reset(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Sink);
    c.val = 0;
    c.req.__cl_invalidate();
    0
}
unsafe extern "C" fn noop_hook(_instance: u64, _desc: u64) -> i32 {
    0
}
unsafe extern "C" fn sink_clear(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Sink);
    c.req.__cl_clear_consumed();
    0
}
unsafe extern "C" fn source_send(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Source);
    // Compiled dispatch inline through the binding
    // entry (batch 9e shape): cell word -> entry at
    // +24, rdy trampoline, then call trampoline.
    let cell = *(&c.out as *const Caller<u64, ()> as *const u64);
    let entry = cell + 24;
    let word = |off: u64| *((entry + off) as *const u64);
    assert_eq!(word(0), 1, "bound");
    let rdy: unsafe extern "C" fn(u64, u64, u64, u64) -> i32 =
        std::mem::transmute(word(32) as usize);
    if rdy(word(16), word(64), word(40), entry) == 1 {
        let call: unsafe extern "C" fn(u64, u64, u64, u64, u64, u64) -> i32 =
            std::mem::transmute(word(24) as usize);
        let arg = 41u64;
        let mut out = 0u64;
        let fault = call(
            word(16),
            word(64),
            &arg as *const u64 as u64,
            &mut out as *mut u64 as u64,
            word(40),
            entry,
        );
        assert_eq!(fault, 0);
        c.count_next.set(c.count + 1);
    }
    0
}
unsafe extern "C" fn source_reset(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Source);
    c.count = 0;
    c.count_next.__cl_invalidate();
    0
}
unsafe extern "C" fn source_auto_commit(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Source);
    if c.count_next.valid() {
        c.count = c.count_next.peek();
    }
    0
}
unsafe extern "C" fn source_clear(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut Source);
    c.count_next.__cl_clear();
    0
}

const fn leaf(path: &'static str, width: u32, offset: u64, byte_len: u64) -> RawTraceLeaf {
    RawTraceLeaf {
        path,
        width,
        kind: 0,
        enum_names: &[],
        offset,
        byte_len,
        mode: 0,
        conds: &[],
        tag_map: &[],
    }
}

static SINK_DESC: RawCompDesc = RawCompDesc {
    name: "Sink",
    mangled: "Sink",
    synth: "none",
    instance_size: 0,
    fields: &[
        RawFieldDesc {
            name: "val",
            class: "state",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(Sink, val) as u64,
            size: 8,
            batch: false,
            paired_state: None,
        },
        RawFieldDesc {
            name: "req",
            class: "pending",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(Sink, req) as u64,
            size: 16,
            batch: false,
            paired_state: None,
        },
    ],
    actions: &[RawActionDesc {
        name: "consume",
        kind: "commit",
        exec: Some(sink_consume),
        summary: &["consume_writes:req", "field_reads:val", "field_writes:val"],
    }],
    methods: &[RawMethodDesc {
        name: "recv",
        family: false,
        vis: None,
        latency_cycles: 0,
        latency_kind: None,
        call: Some(sink_recv),
        rdy: Some(sink_recv_rdy),
        advance_fn: None,
        clear_fn: None,
        arg_leaves: &[leaf("x", 64, 0, 8)],
        ret_leaves: &[],
        resp_leaves: &[],
        summary: &["set_writes:req"],
        guard_summary: &[],
    }],
    caller_fields: &[],
    reset: &[RawHookDesc { op: "reset_default", field: "val", shape: "single", paired: None }],
    auto_commit: &[],
    clear: &[],
    reset_fn: Some(sink_reset),
    auto_commit_fn: Some(noop_hook),
    clear_fn: Some(sink_clear),
    probes: &[],
    trace_fields: &[RawTraceField {
        name: "val",
        class: "state",
        repeat_kind: 0,
        base_offset: std::mem::offset_of!(Sink, val) as u64,
        aux_offset: 0,
        repeats: &[],
        leaves: &[leaf("val", 64, 0, 8)],
    }],
    fault_panic: None,
};

static SOURCE_DESC: RawCompDesc = RawCompDesc {
    name: "Source",
    mangled: "Source",
    synth: "none",
    instance_size: 0,
    fields: &[
        RawFieldDesc {
            name: "count",
            class: "state",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(Source, count) as u64,
            size: 8,
            batch: false,
            paired_state: None,
        },
        RawFieldDesc {
            name: "count_next",
            class: "next",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(Source, count_next) as u64,
            size: 16,
            batch: false,
            paired_state: Some("count"),
        },
        RawFieldDesc {
            name: "out",
            class: "caller",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(Source, out) as u64,
            size: 16,
            batch: false,
            paired_state: None,
        },
    ],
    actions: &[RawActionDesc {
        name: "send",
        kind: "once",
        exec: Some(source_send),
        summary: &["call:out:Rdy", "call:out:Call", "set_writes:count_next", "field_reads:count"],
    }],
    methods: &[],
    caller_fields: &[RawCallerFieldDesc {
        name: "out",
        offset: std::mem::offset_of!(Source, out) as u64,
        elems: 1,
        stride: 16,
    }],
    reset: &[RawHookDesc { op: "reset_default", field: "count", shape: "single", paired: None }],
    auto_commit: &[RawHookDesc {
        op: "auto_commit",
        field: "count_next",
        shape: "single",
        paired: Some("count"),
    }],
    clear: &[],
    reset_fn: Some(source_reset),
    auto_commit_fn: Some(source_auto_commit),
    clear_fn: Some(source_clear),
    probes: &[],
    trace_fields: &[RawTraceField {
        name: "count",
        class: "state",
        repeat_kind: 0,
        base_offset: std::mem::offset_of!(Source, count) as u64,
        aux_offset: 0,
        repeats: &[],
        leaves: &[leaf("count", 64, 0, 8)],
    }],
    fault_panic: None,
};

#[test]
fn descriptor_only_registration_bind_tick_trace() {
    let sink = Box::leak(Box::new(Sink::cl_new()));
    let source = Box::leak(Box::new(Source::cl_new()));
    let mut sim = Sim::new();
    let sink_id = sim
        .__cl_add_raw_named("sink", sink as *mut Sink as u64, 0, &SINK_DESC)
        .unwrap();
    let _source_id = sim
        .__cl_add_raw_named("source", source as *mut Source as u64, 0, &SOURCE_DESC)
        .unwrap();
    let caller_ptr = &source.out as *const Caller<u64, ()> as u64;
    sim.__cl_bind_raw(caller_ptr, sink_id, "recv", None, 8, 0).unwrap();
    sim.elaborate().unwrap();
    let path = std::env::temp_dir().join("ratchet_raw_register_test.fst");
    sim.trace_fst(&path).expect("trace starts");
    sim.tick_reset();
    // COMMIT consumes the previous cycle's pending:
    // tick 1 sets req/count_next, tick 2 commits them
    // (and the once action sends again).
    sim.tick();
    assert!(sink.req.valid());
    sim.tick();
    assert_eq!(sink.val, 41);
    assert_eq!(source.count, 1);
    sim.tick();
    assert_eq!(sink.val, 82);
    assert_eq!(source.count, 2);
    sim.trace_finish().expect("trace finishes");
    let _ = std::fs::remove_file(&path);
}

#[test]
fn raw_registration_rejects_unresolved_helper_refs() {
    static BAD: RawCompDesc = RawCompDesc {
        actions: &[RawActionDesc {
            name: "consume",
            kind: "commit",
            exec: Some(sink_consume),
            summary: &["helper_call:req:pure::f"],
        }],
        ..SINK_DESC
    };
    let sink = Box::leak(Box::new(Sink::cl_new()));
    let mut sim = Sim::new();
    let err = sim
        .__cl_add_raw_named("sink", sink as *mut Sink as u64, 0, &BAD)
        .unwrap_err();
    assert!(err.contains("helper_call"), "unexpected: {err}");
}
