//! Descriptor-only registration + bind (batch 10d):
//! components register purely from `RawCompDesc`
//! tables (`__cl_add_raw_named`, no derive
//! registration closures) and bind through
//! `__cl_bind_raw`; elaborate/tick/trace then run
//! over the table-built records.

use ratchet::{
    cl_component, cl_impl, Caller, LatencyCaller, Next, Pending, RawActionDesc, RawCallerFieldDesc,
    RawCompDesc, RawFieldDesc, RawHookDesc, RawMethodDesc, RawTraceField, RawTraceLeaf, Sim,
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
unsafe extern "C" fn sink_recv_rdy(instance: u64, _index: u64, _desc: u64, _entry: u64) -> i32 {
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
        loc_file: "", loc_line: 0,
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
    loc_file: "", loc_line: 0,
    mangled: "Sink",
    synth: "none",
    instance_size: 0,
    fields: &[
        RawFieldDesc {
            name: "val",
            loc_file: "", loc_line: 0,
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
            loc_file: "", loc_line: 0,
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
        loc_file: "", loc_line: 0,
        kind: "commit",
        exec: Some(sink_consume),
        summary: &["consume_writes:req", "field_reads:val", "field_writes:val"],
    }],
    methods: &[RawMethodDesc {
        name: "recv",
        loc_file: "", loc_line: 0,
        family: false,
        vis: None,
        latency_cycles: 0,
        latency_kind: None,
        call: Some(sink_recv),
        rdy: Some(sink_recv_rdy),
        advance_fn: None,
        clear_fn: None,
        resp_size: 0,
        resp_align: 0,
        entry_stride: 0,
        payload_off: 0,
        arg_leaves: &[leaf("x", 64, 0, 8)],
        ret_leaves: &[],
        resp_leaves: &[],
        summary: &["set_writes:req"],
        guard_summary: &[],
    }],
    caller_fields: &[],
    reset: &[RawHookDesc {
        op: "reset_default",
        field: "val",
        shape: "single",
        paired: None,
    }],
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
    loc_file: "", loc_line: 0,
    mangled: "Source",
    synth: "none",
    instance_size: 0,
    fields: &[
        RawFieldDesc {
            name: "count",
            loc_file: "", loc_line: 0,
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
            loc_file: "", loc_line: 0,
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
            loc_file: "", loc_line: 0,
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
        loc_file: "", loc_line: 0,
        kind: "once",
        exec: Some(source_send),
        summary: &[
            "call:out:Rdy",
            "call:out:Call",
            "set_writes:count_next",
            "field_reads:count",
        ],
    }],
    methods: &[],
    caller_fields: &[RawCallerFieldDesc {
        name: "out",
        loc_file: "", loc_line: 0,
        offset: std::mem::offset_of!(Source, out) as u64,
        elems: 1,
        stride: 16,
    }],
    reset: &[RawHookDesc {
        op: "reset_default",
        field: "count",
        shape: "single",
        paired: None,
    }],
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
    sim.__cl_bind_raw(caller_ptr, sink_id, "recv", None, 8, 0)
        .unwrap();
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
            loc_file: "", loc_line: 0,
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

static SINK_DESC_SIZED: RawCompDesc = RawCompDesc {
    instance_size: std::mem::size_of::<Sink>() as u64,
    ..SINK_DESC
};
static SOURCE_DESC_SIZED: RawCompDesc = RawCompDesc {
    instance_size: std::mem::size_of::<Source>() as u64,
    ..SOURCE_DESC
};

/// Batch 11a generic host wiring: add_named copies
/// the constructed value into arena storage and
/// writes the handle; bind installs through the
/// handle entry words; declare_external is table-form.
#[test]
fn generic_host_wiring_handle_bind_declare() {
    let sink = Sink::cl_new();
    let source = Source::cl_new();
    let mut sim = Sim::new();
    let mut sink_handle = [0u64; 2];
    sim.__cl_add_raw_handle(
        "sink",
        &sink as *const Sink as u64,
        0,
        &SINK_DESC_SIZED,
        sink_handle.as_mut_ptr() as u64,
    )
    .unwrap();
    let mut source_handle = [0u64; 2];
    sim.__cl_add_raw_handle(
        "source",
        &source as *const Source as u64,
        0,
        &SOURCE_DESC_SIZED,
        source_handle.as_mut_ptr() as u64,
    )
    .unwrap();
    // Handle entry words: instance/sim/id/descriptor.
    let word = |handle: [u64; 2], off: u64| unsafe { *((handle[0] + off) as *const u64) };
    let sink_instance = word(sink_handle, 16);
    let source_instance = word(source_handle, 16);
    assert_ne!(sink_instance, &sink as *const Sink as u64);
    assert_eq!(word(sink_handle, 24), sim.__cl_id());
    assert_eq!(word(sink_handle, 32), 0);
    assert_eq!(
        word(sink_handle, 40),
        &SINK_DESC_SIZED as *const RawCompDesc as u64
    );
    let caller_ptr = source_instance + std::mem::offset_of!(Source, out) as u64;
    ratchet::__cl_bind_raw_entry(
        caller_ptr,
        sink_instance,
        0,
        &SINK_DESC_SIZED,
        word(sink_handle, 24),
        word(sink_handle, 32) as usize,
        "recv",
        None,
        8,
        0,
    )
    .unwrap();
    sim.elaborate().unwrap();
    sim.tick_reset();
    sim.tick();
    sim.tick();
    let sink_arena = unsafe { &*(sink_instance as *const Sink) };
    let source_arena = unsafe { &*(source_instance as *const Source) };
    assert_eq!(sink_arena.val, 41);
    assert_eq!(source_arena.count, 1);
    // Typed handle reinterpretation: borrow returns
    // the arena instance; drop must not drop a
    // phantom Sink (pinned strong count).
    let typed: ratchet::CompHandle<Sink> =
        unsafe { std::ptr::read(sink_handle.as_ptr() as *const _) };
    assert_eq!(typed.borrow().val, 41);
    typed.borrow_mut().val = 42;
    assert_eq!(sink_arena.val, 42);
    drop(typed);
    assert_eq!(sink_arena.val, 42);
}

/// Generic declare_external (batch 11a) on a
/// table-bound external caller.
#[test]
fn generic_declare_external_raw() {
    let sink = Sink::cl_new();
    let mut sim = Sim::new();
    let mut sink_handle = [0u64; 2];
    sim.__cl_add_raw_handle(
        "sink",
        &sink as *const Sink as u64,
        0,
        &SINK_DESC_SIZED,
        sink_handle.as_mut_ptr() as u64,
    )
    .unwrap();
    let sink_instance = unsafe { *((sink_handle[0] + 16) as *const u64) };
    let ext: Caller<u64, ()> = Caller::unbound();
    ratchet::__cl_bind_raw_entry(
        &ext as *const Caller<u64, ()> as u64,
        sink_instance,
        0,
        &SINK_DESC_SIZED,
        sim.__cl_id(),
        0,
        "recv",
        None,
        8,
        0,
    )
    .unwrap();
    sim.__cl_declare_external_raw(&ext as *const Caller<u64, ()> as u64);
    // Idempotent second declare.
    sim.__cl_declare_external_raw(&ext as *const Caller<u64, ()> as u64);
    sim.elaborate().unwrap();
    sim.tick_reset();
    // Compiled-dispatch shape (typed call needs the
    // typed rdy closure raw bind intentionally drops).
    let cell = unsafe { *(&ext as *const Caller<u64, ()> as *const u64) };
    let entry = cell + 24;
    let call_word = unsafe { *((entry + 24) as *const u64) };
    let call: unsafe extern "C" fn(u64, u64, u64, u64, u64, u64) -> i32 =
        unsafe { std::mem::transmute(call_word as usize) };
    let arg = 7u64;
    let mut out = 0u64;
    let fault = unsafe {
        call(
            sink_instance,
            u64::MAX,
            &arg as *const u64 as u64,
            &mut out as *mut u64 as u64,
            0,
            entry,
        )
    };
    assert_eq!(fault, 0);
    sim.tick();
    sim.tick();
    let sink_arena = unsafe { &*(sink_instance as *const Sink) };
    assert_eq!(sink_arena.val, 7);
}

// Batch 11c raw latency: descriptor-only latency
// registration (synthetic `__latency_<method>` field),
// generic bind_latency entry (latency_ctx ring word),
// and compiled-dispatch-shaped accept/resp over the
// raw ring. Hand trampolines mirror the frontend
// accept/rdy/advance/clear synthesis for a
// `#[latency(2, pipelined)] compute(x) -> x * 2`.
#[cl_component]
pub struct LatUnit {
    #[state(default = 0)]
    pub dummy: u64,
}

#[cl_impl]
impl LatUnit {
    #[latency(2, pipelined)]
    pub fn compute(&self, x: u64) -> u64 {
        x * 2
    }
}

#[cl_component]
pub struct LatDriver {
    #[state(default = 0)]
    pub result: u64,
    #[next]
    pub result_next: Next<u64>,
    #[state(default = 0)]
    pub sent: u64,
    #[next]
    pub sent_next: Next<u64>,
    #[caller]
    pub unit: LatencyCaller<u64, u64>,
}

#[cl_impl]
impl LatDriver {
    #[once]
    pub fn drive(&mut self) {
        if self.sent == 0 && self.unit.rdy() {
            self.unit.call(21);
            self.sent_next.set(1);
        }
        if self.unit.resp_valid() {
            self.result_next.set(self.unit.resp());
        }
    }
}

fn ring_word(state: u64, off: u64) -> u64 {
    unsafe { *((state + off) as *const u64) }
}
fn ring_word_mut(state: u64, off: u64) -> *mut u64 {
    (state + off) as *mut u64
}

unsafe extern "C" fn lat_compute_rdy(_instance: u64, _index: u64, _desc: u64, entry: u64) -> i32 {
    let state = ring_word(entry, 136);
    // Pipelined capacity = cycles + 1 = 3.
    if ring_word(state, 16) < 3 {
        1
    } else {
        0
    }
}
unsafe extern "C" fn lat_compute_accept(
    _instance: u64,
    _index: u64,
    args: u64,
    _out: u64,
    _desc: u64,
    entry: u64,
) -> i32 {
    let state = ring_word(entry, 136);
    let head = ring_word(state, 8);
    let len = ring_word(state, 16);
    let cap = ring_word(state, 24);
    if len >= cap {
        return 11;
    }
    let entries = ring_word(state, 32);
    let slot = entries + ((head + len) % cap) * 16;
    *(slot as *mut u32) = 2;
    *((slot + 8) as *mut u64) = *(args as *const u64) * 2;
    *ring_word_mut(state, 16) = len + 1;
    0
}
unsafe extern "C" fn lat_compute_advance(state: u64, _desc: u64) -> i32 {
    let head = ring_word(state, 8);
    let len = ring_word(state, 16);
    let cap = ring_word(state, 24);
    let entries = ring_word(state, 32);
    for i in 0..len {
        let slot = entries + ((head + i) % cap) * 16;
        let cd = slot as *mut u32;
        *cd = (*cd).saturating_sub(1);
    }
    0
}
unsafe extern "C" fn lat_compute_clear(state: u64, _desc: u64) -> i32 {
    *ring_word_mut(state, 8) = 0;
    *ring_word_mut(state, 16) = 0;
    0
}
unsafe extern "C" fn lat_driver_drive(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut LatDriver);
    let cell = *(&c.unit as *const LatencyCaller<u64, u64> as *const u64);
    let entry = cell + 24;
    let word = |off: u64| *((entry + off) as *const u64);
    if c.sent == 0 {
        let rdy: unsafe extern "C" fn(u64, u64, u64, u64) -> i32 =
            std::mem::transmute(word(32) as usize);
        assert_eq!(rdy(word(16), word(64), word(40), entry), 1);
        let call: unsafe extern "C" fn(u64, u64, u64, u64, u64, u64) -> i32 =
            std::mem::transmute(word(24) as usize);
        let arg = 21u64;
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
        c.sent_next.set(1);
    }
    // Inline resp over the raw ring (compiled
    // LatencyCaller dispatch shape).
    let state = word(136);
    assert_ne!(state, 0, "latency_ctx installed by raw bind");
    let len = ring_word(state, 16);
    if len > 0 {
        let head = ring_word(state, 8);
        let cap = ring_word(state, 24);
        let entries = ring_word(state, 32);
        let slot = entries + head * 16;
        if *(slot as *const u32) == 0 {
            c.result_next.set(*((slot + 8) as *const u64));
            *ring_word_mut(state, 8) = (head + 1) % cap;
            *ring_word_mut(state, 16) = len - 1;
        }
    }
    0
}
unsafe extern "C" fn lat_unit_reset(instance: u64, _desc: u64) -> i32 {
    (*(instance as *mut LatUnit)).dummy = 0;
    0
}
unsafe extern "C" fn lat_driver_reset(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut LatDriver);
    c.result = 0;
    c.result_next.__cl_invalidate();
    c.sent = 0;
    c.sent_next.__cl_invalidate();
    0
}
unsafe extern "C" fn lat_driver_auto_commit(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut LatDriver);
    if c.result_next.valid() {
        c.result = c.result_next.peek();
    }
    if c.sent_next.valid() {
        c.sent = c.sent_next.peek();
    }
    0
}
unsafe extern "C" fn lat_driver_clear(instance: u64, _desc: u64) -> i32 {
    let c = &mut *(instance as *mut LatDriver);
    c.result_next.__cl_clear();
    c.sent_next.__cl_clear();
    0
}

static LAT_UNIT_DESC: RawCompDesc = RawCompDesc {
    name: "LatUnit",
    loc_file: "", loc_line: 0,
    mangled: "LatUnit",
    synth: "none",
    instance_size: std::mem::size_of::<LatUnit>() as u64,
    fields: &[RawFieldDesc {
        name: "dummy",
        loc_file: "", loc_line: 0,
        class: "state",
        vis: None,
        shape: "single",
        shape_len: 1,
        offset: std::mem::offset_of!(LatUnit, dummy) as u64,
        size: 8,
        batch: false,
        paired_state: None,
    }],
    actions: &[],
    methods: &[RawMethodDesc {
        name: "compute",
        loc_file: "", loc_line: 0,
        family: false,
        vis: Some("pipe"),
        latency_cycles: 2,
        latency_kind: Some("pipelined"),
        call: Some(lat_compute_accept),
        rdy: Some(lat_compute_rdy),
        advance_fn: Some(lat_compute_advance),
        clear_fn: Some(lat_compute_clear),
        resp_size: 8,
        resp_align: 8,
        entry_stride: 16,
        payload_off: 8,
        arg_leaves: &[leaf("x", 64, 0, 8)],
        ret_leaves: &[leaf("ret", 64, 0, 8)],
        resp_leaves: &[leaf("resp", 64, 0, 8)],
        summary: &["field_writes:__latency_compute"],
        guard_summary: &["field_reads:__latency_compute"],
    }],
    caller_fields: &[],
    reset: &[RawHookDesc {
        op: "reset_default",
        field: "dummy",
        shape: "single",
        paired: None,
    }],
    auto_commit: &[],
    clear: &[],
    reset_fn: Some(lat_unit_reset),
    auto_commit_fn: Some(noop_hook),
    clear_fn: Some(noop_hook),
    probes: &[],
    trace_fields: &[RawTraceField {
        name: "dummy",
        class: "state",
        repeat_kind: 0,
        base_offset: std::mem::offset_of!(LatUnit, dummy) as u64,
        aux_offset: 0,
        repeats: &[],
        leaves: &[leaf("dummy", 64, 0, 8)],
    }],
    fault_panic: None,
};

static LAT_DRIVER_DESC: RawCompDesc = RawCompDesc {
    name: "LatDriver",
    loc_file: "", loc_line: 0,
    mangled: "LatDriver",
    synth: "none",
    instance_size: std::mem::size_of::<LatDriver>() as u64,
    fields: &[
        RawFieldDesc {
            name: "result",
            loc_file: "", loc_line: 0,
            class: "state",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(LatDriver, result) as u64,
            size: 8,
            batch: false,
            paired_state: None,
        },
        RawFieldDesc {
            name: "result_next",
            loc_file: "", loc_line: 0,
            class: "next",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(LatDriver, result_next) as u64,
            size: 16,
            batch: false,
            paired_state: Some("result"),
        },
        RawFieldDesc {
            name: "sent",
            loc_file: "", loc_line: 0,
            class: "state",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(LatDriver, sent) as u64,
            size: 8,
            batch: false,
            paired_state: None,
        },
        RawFieldDesc {
            name: "sent_next",
            loc_file: "", loc_line: 0,
            class: "next",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(LatDriver, sent_next) as u64,
            size: 16,
            batch: false,
            paired_state: Some("sent"),
        },
        RawFieldDesc {
            name: "unit",
            loc_file: "", loc_line: 0,
            class: "caller",
            vis: None,
            shape: "single",
            shape_len: 1,
            offset: std::mem::offset_of!(LatDriver, unit) as u64,
            size: 16,
            batch: false,
            paired_state: None,
        },
    ],
    actions: &[RawActionDesc {
        name: "drive",
        loc_file: "", loc_line: 0,
        kind: "once",
        exec: Some(lat_driver_drive),
        summary: &[
            "call:unit:Rdy",
            "call:unit:Call",
            "call:unit:RespValid",
            "call:unit:Resp",
            "set_writes:sent_next",
            "set_writes:result_next",
            "field_reads:sent",
        ],
    }],
    methods: &[],
    caller_fields: &[RawCallerFieldDesc {
        name: "unit",
        loc_file: "", loc_line: 0,
        offset: std::mem::offset_of!(LatDriver, unit) as u64,
        elems: 1,
        stride: 16,
    }],
    reset: &[
        RawHookDesc {
            op: "reset_default",
            field: "result",
            shape: "single",
            paired: None,
        },
        RawHookDesc {
            op: "reset_default",
            field: "sent",
            shape: "single",
            paired: None,
        },
    ],
    auto_commit: &[
        RawHookDesc {
            op: "auto_commit",
            field: "result_next",
            shape: "single",
            paired: Some("result"),
        },
        RawHookDesc {
            op: "auto_commit",
            field: "sent_next",
            shape: "single",
            paired: Some("sent"),
        },
    ],
    clear: &[],
    reset_fn: Some(lat_driver_reset),
    auto_commit_fn: Some(lat_driver_auto_commit),
    clear_fn: Some(lat_driver_clear),
    probes: &[],
    trace_fields: &[RawTraceField {
        name: "result",
        class: "state",
        repeat_kind: 0,
        base_offset: std::mem::offset_of!(LatDriver, result) as u64,
        aux_offset: 0,
        repeats: &[],
        leaves: &[leaf("result", 64, 0, 8)],
    }],
    fault_panic: None,
};

#[test]
fn raw_latency_registration_bind_tick() {
    let unit = LatUnit::cl_new();
    let driver = LatDriver::cl_new();
    let mut sim = Sim::new();
    let mut unit_handle = [0u64; 2];
    sim.__cl_add_raw_handle(
        "unit",
        &unit as *const LatUnit as u64,
        0,
        &LAT_UNIT_DESC,
        unit_handle.as_mut_ptr() as u64,
    )
    .unwrap();
    let mut driver_handle = [0u64; 2];
    sim.__cl_add_raw_handle(
        "driver",
        &driver as *const LatDriver as u64,
        0,
        &LAT_DRIVER_DESC,
        driver_handle.as_mut_ptr() as u64,
    )
    .unwrap();
    let word = |handle: [u64; 2], off: u64| unsafe { *((handle[0] + off) as *const u64) };
    let unit_instance = word(unit_handle, 16);
    let driver_instance = word(driver_handle, 16);
    let caller_ptr = driver_instance + std::mem::offset_of!(LatDriver, unit) as u64;
    ratchet::__cl_bind_latency_raw_entry(
        caller_ptr,
        unit_instance,
        0,
        &LAT_UNIT_DESC,
        word(unit_handle, 24),
        word(unit_handle, 32) as usize,
        "compute",
        8,
        0,
    )
    .unwrap();
    // Elaborate rejects latency summaries touching an
    // undeclared field; raw registration must add the
    // synthetic queue-state field like typed
    // Registrar::latency_raw does.
    sim.elaborate().unwrap();
    sim.tick_reset();
    // Accept at tick 1 (countdown 2); resp_valid two
    // ticks later, result committed the tick after.
    sim.tick();
    sim.tick();
    let driver_arena = unsafe { &*(driver_instance as *const LatDriver) };
    assert_eq!(driver_arena.result, 0);
    sim.tick();
    sim.tick();
    assert_eq!(driver_arena.result, 42);
}
