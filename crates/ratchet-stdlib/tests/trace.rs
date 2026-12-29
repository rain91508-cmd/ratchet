//! FST waveform tracing tests (spec §9.1): trace the pipeline model
//! and smaller hierarchies, read the file back with wellen (the
//! Surfer ecosystem reader, independent of the fst-writer writer),
//! and assert signal names, values at cycles, filtering, and
//! trace_enable windows.

use ratchet::{bind, Bits, Caller, ClTrace, Next, Pending, PendingBatch, Sim};
use ratchet::{cl_component, cl_impl};
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};
use ratchet_stdlib::{ArbPolicy, ArbiterCL, SinkCL, TopCL};
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

fn tmp_fst(test: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "ratchet-trace-{}-{}.fst",
        test,
        std::process::id()
    ))
}

/// Read-back waveform: full signal name -> (time, bit-string) changes.
struct Wave {
    times: Vec<u64>,
    changes: HashMap<String, Vec<(u64, String)>>,
    widths: HashMap<String, u32>,
    /// Stored FST names reconstructed from wellen name + VarIndex
    /// range (wellen parses `[msb:lsb]` out of the stored name).
    raw_names: HashSet<String>,
    timescale: Option<wellen::Timescale>,
}

fn read_wave(path: &PathBuf) -> Wave {
    let mut wave = wellen::simple::read(path).expect("wellen reads the FST");
    let times: Vec<u64> = wave.time_table().to_vec();
    let timescale = wave.hierarchy().timescale();
    let vars: Vec<wellen::VarRef> = wave.hierarchy().all_vars().collect();
    let mut names = Vec::new();
    let mut widths = HashMap::new();
    let mut raw_names = HashSet::new();
    for v in &vars {
        let var = &wave.hierarchy()[*v];
        let name = var.full_name(wave.hierarchy());
        let mut raw = name.replace(".[", "[");
        if let Some(index) = var.index() {
            if index.msb() != index.lsb() {
                raw.push_str(&format!("[{}:{}]", index.msb(), index.lsb()));
            }
        }
        raw_names.insert(raw);
        widths.insert(name.clone(), var.length(wave.hierarchy()).unwrap_or(0));
        names.push(name);
    }
    let sigs: Vec<wellen::SignalRef> =
        vars.iter().map(|v| wave.hierarchy()[*v].signal_ref()).collect();
    wave.load_signals(&sigs);
    let mut changes = HashMap::new();
    for (name, sig_ref) in names.iter().zip(&sigs) {
        let sig = wave.get_signal(*sig_ref).expect("signal loaded");
        let list: Vec<(u64, String)> = sig
            .iter_changes()
            .map(|(idx, val)| {
                (
                    times[idx as usize],
                    val.to_bit_string().expect("bit-vector value"),
                )
            })
            .collect();
        changes.insert(name.clone(), list);
    }
    Wave { times, changes, widths, raw_names, timescale }
}

impl Wave {
    fn has(&self, name: &str) -> bool {
        self.changes.contains_key(name)
    }
    fn width(&self, name: &str) -> u32 {
        *self.widths.get(name).unwrap_or_else(|| panic!("no signal {name}"))
    }
    /// Bit string at time `t` (last change at or before `t`).
    fn bits_at(&self, name: &str, t: u64) -> String {
        let list = self
            .changes
            .get(name)
            .unwrap_or_else(|| panic!("no signal {name}"));
        let mut cur = None;
        for (ct, v) in list {
            if *ct <= t {
                cur = Some(v.clone());
            } else {
                break;
            }
        }
        cur.unwrap_or_else(|| panic!("signal {name} has no value at t={t}"))
    }
    fn uint_at(&self, name: &str, t: u64) -> u128 {
        let bits = self.bits_at(name, t);
        assert!(
            bits.chars().all(|c| c == '0' || c == '1'),
            "signal {name} at t={t} is not a plain binary value: {bits}"
        );
        u128::from_str_radix(&bits, 2).unwrap_or(0)
    }
    fn int_at(&self, name: &str, t: u64) -> i128 {
        let bits = self.bits_at(name, t);
        let v = self.uint_at(name, t);
        if bits.starts_with('1') {
            v as i128 - (1i128 << bits.len())
        } else {
            v as i128
        }
    }
    /// Times at which a 1-bit strobe signal is 1.
    fn strobe_times(&self, name: &str) -> Vec<u64> {
        self.times
            .iter()
            .copied()
            .filter(|&t| self.bits_at(name, t) == "1")
            .collect()
    }
    fn last_time(&self) -> u64 {
        *self.times.last().expect("non-empty time table")
    }
}

const EXPECTED_RETIRE: &[(u128, i128)] = &[
    (0, 6),
    (1, 3),
    (2, 9),
    (3, 3),
    (4, 7),
    (5, 14),
    (6, 0),
    (7, 15),
    (8, 12),
    (9, 1),
    (12, 20),
    (13, 23),
    (14, 9),
    (15, 9),
];

fn run_pipeline_traced(test: &str, exclude: &[&str]) -> (Wave, usize) {
    let path = tmp_fst(test);
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    sim.trace_fst_filtered(&path, exclude).expect("trace starts");
    let signal_count = sim.trace_signal_count().unwrap();
    sim.tick_reset();
    let sink = top.borrow().sink.clone();
    for _ in 0..200 {
        sim.tick_with(|| {
            let _ = status.try_call(());
        });
        if sink.borrow().halted {
            break;
        }
    }
    assert!(sink.borrow().halted, "pipeline halted");
    sim.trace_finish().expect("trace finishes");
    (read_wave(&path), signal_count)
}

#[test]
fn pipeline_trace_signals_and_values() {
    let (wave, signal_count) = run_pipeline_traced("pipeline", &[]);
    assert!(signal_count > 200, "dump-everything signal count: {signal_count}");
    assert_eq!(wave.timescale.map(|t| (t.factor, t.unit)), Some((1, wellen::TimescaleUnit::NanoSeconds)));
    assert_eq!(wave.times[0], 0, "reset cycle dumped as cycle 0");
    assert_eq!(wave.times[1], 1);
    assert_eq!(wave.times[2], 2);

    // Expected signals: state, pending valid/consumed/payload, next
    // valid+value, interface rdy/call/arg/ret, arrays, enum tag,
    // poison init+value.
    for name in [
        "fetch.pc",
        "fetch.pc_next.valid",
        "fetch.pc_next.value",
        "fetch.redir.valid",
        "fetch.redir.consumed",
        "fetch.redir.payload",
        "fetch.redirect.rdy",
        "fetch.redirect.call",
        "fetch.redirect.target",
        "fetch.imem[0].op",
        "fd_queue.count",
        "fd_queue.push_req.valid",
        "fd_queue.push_req.consumed",
        "fd_queue.push_req.payload.pc",
        "fd_queue.push_req.payload.instr.op",
        "fd_queue.push_req.payload.instr.imm",
        "fd_queue.data[0].init",
        "fd_queue.data[0].value.pc",
        "fd_queue.enq.rdy",
        "fd_queue.enq.call",
        "fd_queue.enq.msg.pc",
        "fd_queue.deq.call",
        "fd_queue.deq.ret.pc",
        "decode.held.valid",
        "decode.held.payload.latency",
        "de_queue.count",
        "execute.regs.[3]",
        "execute.regs_next.valid",
        "execute.regs_next.value.[3]",
        "execute.cur.valid",
        "execute.cur.payload.instr.op",
        "execute.div_rem",
        "sink.recv.rdy",
        "sink.count",
        "sink.req.valid",
        "sink.req.payload.result",
        "sink.recv.call",
        "sink.recv.pkt.pc",
        "sink.recv.pkt.result",
        "sink.retired_count.call",
        "sink.retired_count.ret",
    ] {
        assert!(wave.has(name), "missing signal {name}");
    }
    assert_eq!(wave.width("fetch.pc"), 32);
    // Stored FST names carry the [msb:lsb] range for width>1
    // (WHAT/KDB waveform-name contract); scalars stay bare.
    assert!(wave.raw_names.contains("fetch.pc[31:0]"), "raw pc name");
    assert!(wave.raw_names.contains("execute.regs[3][63:0]"), "raw regs name");
    assert!(wave.raw_names.contains("fetch.imem[0].op[2:0]"), "raw enum name");
    assert!(wave.raw_names.contains("fetch.redir.valid"), "scalar bare");
    assert!(!wave.raw_names.contains("fetch.pc"), "no bare wide name");
    assert_eq!(wave.width("execute.regs.[3]"), 64);
    assert_eq!(wave.width("fetch.imem[0].op"), 3, "Op enum tag width");

    // Reset cycle: defaults, payloads x.
    assert_eq!(wave.uint_at("fetch.pc", 0), 0);
    assert_eq!(wave.uint_at("fetch.redir.valid", 0), 0);
    assert_eq!(wave.bits_at("fetch.redir.payload", 0), "x".repeat(32));
    assert_eq!(wave.uint_at("sink.count", 0), 0);
    assert_eq!(wave.uint_at("fd_queue.data[0].init", 0), 0);
    assert!(wave.bits_at("fd_queue.data[0].value.pc", 0).contains('x'));
    assert_eq!(wave.uint_at("fd_queue.enq.rdy", 0), 1);

    // Retire sequence from the sink.recv call strobe + argument.
    let retire_times = wave.strobe_times("sink.recv.call");
    let retired: Vec<(u128, i128)> = retire_times
        .iter()
        .map(|&t| {
            (
                wave.uint_at("sink.recv.pkt.pc", t),
                wave.int_at("sink.recv.pkt.result", t),
            )
        })
        .collect();
    assert_eq!(retired, EXPECTED_RETIRE);

    // Redirect fired exactly once, to pc 12.
    let redir_times = wave.strobe_times("fetch.redirect.call");
    assert_eq!(redir_times.len(), 1);
    assert_eq!(wave.uint_at("fetch.redirect.target", redir_times[0]), 12);

    // Final architectural state.
    let end = wave.last_time();
    assert_eq!(wave.int_at("execute.regs.[1]", end), 20);
    assert_eq!(wave.int_at("execute.regs.[2]", end), 23);
    assert_eq!(wave.int_at("execute.regs.[3]", end), 9);
    assert_eq!(wave.int_at("execute.regs.[6]", end), 14);
    assert_eq!(wave.int_at("execute.regs.[7]", end), 12);
    assert_eq!(wave.uint_at("sink.count", end), 14);
    assert_eq!(wave.uint_at("execute.dropped", end), 2, "flushed pcs 10, 11");
    assert!(wave.uint_at("fetch.stall_cycles", end) > 0, "DIV backpressure stalls fetch");

    // DIV occupies execute: div_rem counts down from 5.
    let div_max = wave
        .times
        .iter()
        .map(|&t| wave.uint_at("execute.div_rem", t))
        .max()
        .unwrap();
    assert_eq!(div_max, 5);
    // cur holds the DIV packet (op tag 3) while div_rem > 0.
    let div_t = wave
        .times
        .iter()
        .copied()
        .find(|&t| wave.uint_at("execute.div_rem", t) == 5)
        .unwrap();
    assert_eq!(wave.uint_at("execute.cur.valid", div_t), 1);
    assert_eq!(wave.uint_at("execute.cur.payload.instr.op", div_t), 3);
}

#[test]
fn trace_filter_excludes() {
    let (wave, _) = run_pipeline_traced(
        "filter",
        &["fetch.imem", "sink.log_*", "execute.regs"],
    );
    assert!(!wave.has("fetch.imem[0].op"), "prefix filter drops imem");
    assert!(!wave.has("sink.log_pc[0]"), "glob filter drops log_pc");
    assert!(!wave.has("sink.log_result[0]"), "glob filter drops log_result");
    assert!(!wave.has("execute.regs.[0]"), "prefix filter drops regs array");
    assert!(wave.has("fetch.pc"));
    assert!(
        wave.has("execute.regs_next.value.[0]"),
        "regs prefix does not swallow regs_next"
    );
    assert!(wave.has("sink.count"));
}

#[test]
fn trace_enable_window_gates_samples() {
    let path = tmp_fst("window");
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 0, 100);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    sim.elaborate().unwrap();
    sim.trace_fst(&path).unwrap();
    sim.tick_reset(); // cycle 0
    sim.trace_enable(false);
    for _ in 0..3 {
        sim.tick_with(|| {
            let _ = send.try_call(());
        });
    }
    sim.trace_enable(true);
    for _ in 0..3 {
        sim.tick_with(|| {
            let _ = send.try_call(());
        });
    }
    sim.trace_finish().unwrap();
    let wave = read_wave(&path);
    assert_eq!(wave.times, vec![0, 4, 5, 6], "disabled window produces no samples");
    // Simulation kept running through the window.
    assert!(wave.uint_at("stage.val", 6) > wave.uint_at("stage.val", 0));
}

#[test]
fn incr_stage_hierarchy_trace() {
    let path = tmp_fst("incr");
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 0, 1);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    sim.elaborate().unwrap();
    sim.trace_fst(&path).unwrap();
    sim.tick_reset();
    for _ in 0..6 {
        sim.tick_with(|| {
            let _ = send.try_call(());
        });
    }
    sim.trace_finish().unwrap();
    let wave = read_wave(&path);

    for name in [
        "source.cur",
        "stage.val",
        "stage.val_next.valid",
        "stage.val_next.value",
        "stage.req.valid",
        "stage.req.consumed",
        "stage.req.payload",
        "stage.out.valid",
        "stage.recv_req.rdy",
        "stage.recv_req.call",
        "stage.recv_req.msg",
        "queue.enq.call",
        "queue.enq.msg",
        "queue.count",
        "queue.deq.call",
        "queue.deq.ret",
    ] {
        assert!(wave.has(name), "missing signal {name}");
    }
    // Source sends 0 once (limit 1): stage processes it, val_next=1,
    // queue receives 1, testbench dequeues 1.
    let recv_times = wave.strobe_times("stage.recv_req.call");
    assert_eq!(recv_times.len(), 1);
    assert_eq!(wave.uint_at("stage.recv_req.msg", recv_times[0]), 0);
    let end = wave.last_time();
    assert_eq!(wave.uint_at("stage.val", end), 1);
    // Stale payload: req invalid at end, payload still shows last set.
    assert_eq!(wave.uint_at("stage.req.valid", end), 0);
    assert_eq!(wave.uint_at("stage.req.payload", end), 0);
    let deq_times = wave.strobe_times("queue.deq.call");
    assert_eq!(deq_times.len(), 1);
    assert_eq!(wave.uint_at("queue.deq.ret", deq_times[0]), 1);
}

// ---- opaque fallback / derive flattening / Bits / enum payload ----

#[derive(Clone, Copy)]
struct OpaquePkt {
    a: u64,
    b: u32,
}

#[derive(Clone, Copy, ClTrace)]
#[allow(dead_code)]
enum Op2 {
    Add,
    Div(u32),
    Halt,
}

#[derive(Clone, Copy, ClTrace)]
#[allow(dead_code)]
struct FlatPkt {
    pc: u32,
    op: Op2,
}

#[cl_component]
struct ProbeCL {
    #[state(default = 0)]
    val: u64,
    #[next]
    val_next: Next<u64>,
    #[pending]
    req: Pending<OpaquePkt>,
    #[pending]
    flat: Pending<FlatPkt>,
    #[state(default = Bits::<37>::ZERO)]
    bits: Bits<37>,
    #[next]
    bits_next: Next<Bits<37>>,
    #[pending]
    opt: Pending<Option<u16>>,
}

impl ProbeCL {
    fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProbeCL {
    #[callee(vis = bypass)]
    fn recv(&mut self, pkt: OpaquePkt) {
        self.req.set(pkt);
    }
    #[callee(vis = bypass)]
    fn recv_flat(&mut self, pkt: FlatPkt) {
        self.flat.set(pkt);
    }
    #[callee(vis = bypass)]
    fn recv_opt(&mut self, v: Option<u16>) {
        self.opt.set(v);
    }
    #[once]
    fn up(&mut self) {
        if self.req.valid() {
            let p = self.req.consume();
            self.val_next.set(p.a + p.b as u64);
            self.bits_next.set(Bits::<37>::from_u64(p.a));
        }
        if self.flat.valid() {
            self.flat.consume();
        }
        if self.opt.valid() {
            self.opt.consume();
        }
    }
}

#[test]
fn opaque_fallback_and_derive_flattening() {
    let path = tmp_fst("probe");
    let mut sim = Sim::new();
    let probe = sim.add_named("probe", ProbeCL::construct());
    let mut recv = Caller::unbound();
    let mut recv_flat = Caller::unbound();
    let mut recv_opt = Caller::unbound();
    bind(&mut recv, &probe, ProbeCL::recv_ref());
    bind(&mut recv_flat, &probe, ProbeCL::recv_flat_ref());
    bind(&mut recv_opt, &probe, ProbeCL::recv_opt_ref());
    let id_recv = sim.declare_external(&recv);
    sim.declare_external(&recv_flat);
    sim.declare_external(&recv_opt);
    sim.elaborate().unwrap();
    sim.trace_fst(&path).unwrap();
    sim.tick_reset();
    sim.tick_parts(&mut [(id_recv, &mut || {
        let _ = recv.try_call(OpaquePkt { a: 0x1234, b: 7 });
    })]);
    sim.tick_with(|| {
        let _ = recv_flat.try_call(FlatPkt { pc: 42, op: Op2::Div(9) });
        let _ = recv_opt.try_call(Some(0xbeef));
    });
    sim.tick();
    sim.trace_finish().unwrap();
    let wave = read_wave(&path);

    // Opaque payload: one raw-image signal, no flattened leaves.
    assert!(wave.has("probe.req.payload"));
    assert_eq!(
        wave.width("probe.req.payload"),
        (std::mem::size_of::<OpaquePkt>() * 8) as u32
    );
    assert!(!wave.has("probe.req.payload.a"));
    // Derived payload: flattened, enum tag + variant section.
    assert!(wave.has("probe.flat.payload.pc"));
    assert_eq!(wave.width("probe.flat.payload.op"), 2);
    assert!(wave.has("probe.flat.payload.op.Div.0"));
    let flat_t = wave.strobe_times("probe.recv_flat.call")[0];
    assert_eq!(wave.uint_at("probe.flat.payload.pc", flat_t), 42);
    assert_eq!(wave.uint_at("probe.flat.payload.op", flat_t), 1, "Div tag");
    assert_eq!(wave.uint_at("probe.flat.payload.op.Div.0", flat_t), 9);
    assert_eq!(wave.uint_at("probe.recv_flat.pkt.pc", flat_t), 42);
    // Bits<37> at native width.
    assert_eq!(wave.width("probe.bits"), 37);
    let end = wave.last_time();
    assert_eq!(wave.uint_at("probe.bits", end), 0x1234);
    assert_eq!(wave.uint_at("probe.val", end), 0x1234 + 7);
    // Option payload: valid + value.
    assert!(wave.has("probe.opt.payload.valid"));
    assert!(wave.has("probe.opt.payload.value"));
    let opt_t = wave.strobe_times("probe.recv_opt.call")[0];
    assert_eq!(wave.uint_at("probe.opt.payload.valid", opt_t), 1);
    assert_eq!(wave.uint_at("probe.opt.payload.value", opt_t), 0xbeef);
}

#[test]
fn arbiter_family_interface_trace() {
    let path = tmp_fst("arbiter");
    let mut sim = Sim::new();
    let arb = sim.add_named("arb", ArbiterCL::<u64, 2>::construct(ArbPolicy::FixedPriority));
    let sink = sim.add_named("sink", SinkCL::construct());
    bind(&mut arb.borrow_mut().send, &sink, SinkCL::recv_ref());
    let mut req0 = Caller::unbound();
    let mut req1 = Caller::unbound();
    bind(&mut req0, &arb, ArbiterCL::recv_ref(0));
    bind(&mut req1, &arb, ArbiterCL::recv_ref(1));
    let id0 = sim.declare_external(&req0);
    let id1 = sim.declare_external(&req1);
    sim.elaborate().unwrap();
    sim.trace_fst(&path).unwrap();
    sim.tick_reset();
    sim.tick_parts(&mut [
        (id0, &mut || {
            let _ = req0.try_call(10);
        }),
        (id1, &mut || {
            let _ = req1.try_call(20);
        }),
    ]);
    for _ in 0..4 {
        sim.tick();
    }
    sim.trace_finish().unwrap();
    let wave = read_wave(&path);
    for name in [
        "arb.recv[0].rdy",
        "arb.recv[0].call",
        "arb.recv[0].msg",
        "arb.recv[1].call",
        "arb.req[0].valid",
        "arb.req[1].payload",
        "arb.policy",
        "sink.count",
    ] {
        assert!(wave.has(name), "missing signal {name}");
    }
    assert_eq!(wave.strobe_times("arb.recv[0].call").len(), 1);
    assert_eq!(wave.strobe_times("arb.recv[1].call").len(), 1);
    let end = wave.last_time();
    assert_eq!(wave.uint_at("sink.count", end), 2);
    assert_eq!(wave.uint_at("sink.sum", end), 30);
}

#[test]
fn trace_api_errors() {
    let mut sim = Sim::new();
    let _top = TopCL::construct(&mut sim, 0, 1);
    // Before elaborate.
    assert!(sim.trace_fst(tmp_fst("err1")).is_err());
    sim.elaborate().unwrap();
    // Bad path.
    assert!(sim
        .trace_fst("/nonexistent-dir-ratchet/out.fst")
        .is_err());
    // Double start.
    sim.trace_fst(tmp_fst("err2")).unwrap();
    assert!(sim.trace_fst(tmp_fst("err3")).is_err());
    sim.tick_reset();
    sim.trace_finish().unwrap();
    // Finish is idempotent; a new trace can start afterwards.
    sim.trace_finish().unwrap();
    sim.trace_fst(tmp_fst("err4")).unwrap();
    sim.tick();
    sim.trace_finish().unwrap();
    let wave = read_wave(&tmp_fst("err4"));
    assert_eq!(wave.times, vec![0, 1], "mid-run trace: x frame at 0, first sample at current cycle");
}

#[test]
fn trace_flush_long_run_and_duplicate_names() {
    // >1024 samples exercises the periodic flush (multi-section FST).
    let path = tmp_fst("long");
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 0, 100_000);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    // Two unnamed components of the same type: _0/_1 disambiguation.
    let _sink_a = sim.add(SinkCL::construct());
    let _sink_b = sim.add(SinkCL::construct());
    sim.elaborate().unwrap();
    sim.trace_fst(&path).unwrap();
    sim.tick_reset();
    for _ in 0..1100 {
        sim.tick_with(|| {
            let _ = send.try_call(());
        });
    }
    sim.trace_finish().unwrap();
    let wave = read_wave(&path);
    assert_eq!(wave.times.len(), 1101);
    assert_eq!(wave.last_time(), 1100);
    assert!(wave.has("SinkCL_0.count"));
    assert!(wave.has("SinkCL_1.count"));
    assert!(wave.uint_at("stage.val", 1100) > 1000);
}

// ---- batch tracing (§9.1 ruling A): .len + entries payload ----

#[cl_component]
struct BatchCL {
    #[state(default = 0)]
    applied: u64,
    #[pending(vis = bypass)]
    batch: PendingBatch<u64, 2>,
}

impl BatchCL {
    fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchCL {
    #[callee(vis = bypass)]
    fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[commit]
    fn apply(&mut self) {
        for v in self.batch.drain() {
            self.applied += v;
        }
    }
}

#[test]
fn batch_trace_len_and_entries() {
    let path = tmp_fst("batch");
    let mut sim = Sim::new();
    let comp = sim.add(BatchCL::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, BatchCL::push_ref());
    sim.declare_external(&push);
    sim.elaborate().unwrap();
    sim.trace_fst(&path).unwrap();
    sim.tick_reset();
    sim.tick_with(|| {
        assert!(push.try_call(10).is_some());
        assert!(push.try_call(20).is_some());
        assert!(push.try_call(30).is_none());
    });
    sim.tick(); // COMMIT drains
    sim.trace_finish().unwrap();
    let wave = read_wave(&path);

    // Entry signals are `batch.entries[i]`; wellen renders a scalar
    // var named `entries[i]` with a dot before the bracket.
    for name in ["BatchCL.batch.len", "BatchCL.batch.entries.[0]", "BatchCL.batch.entries.[1]"] {
        assert!(wave.has(name), "missing signal {name}");
    }
    // len width holds the capacity (2 -> 2 bits).
    assert_eq!(wave.width("BatchCL.batch.len"), 2);
    // Reset cycle: len 0, entries x (never written).
    assert_eq!(wave.uint_at("BatchCL.batch.len", 0), 0);
    assert!(wave.bits_at("BatchCL.batch.entries.[0]", 0).contains('x'));
    // Push cycle: len 2, entries in order.
    assert_eq!(wave.uint_at("BatchCL.batch.len", 1), 2);
    assert_eq!(wave.uint_at("BatchCL.batch.entries.[0]", 1), 10);
    assert_eq!(wave.uint_at("BatchCL.batch.entries.[1]", 1), 20);
    // After drain: len 0, entries stale (last written values).
    assert_eq!(wave.uint_at("BatchCL.batch.len", 2), 0);
    assert_eq!(wave.uint_at("BatchCL.batch.entries.[0]", 2), 10);
    assert_eq!(wave.uint_at("BatchCL.batch.entries.[1]", 2), 20);
    assert_eq!(wave.uint_at("BatchCL.applied", 2), 30);
}

/// Run TopCL for `cycles` ticks after reset (reset = cycle 0),
/// configuring the sim via `setup` before trace start and `mid`
/// (cycle, closure) hooks between ticks. Returns dumped times
/// (leading 0 is the FST initial x frame when ROI starts later).
fn run_top_times(
    test: &str,
    cycles: u64,
    setup: impl FnOnce(&mut Sim),
    mut mid: impl FnMut(&mut Sim, u64),
) -> Vec<u64> {
    let path = tmp_fst(test);
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 0, 100);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    sim.elaborate().unwrap();
    setup(&mut sim);
    sim.trace_fst(&path).unwrap();
    sim.tick_reset(); // cycle 0
    for cycle in 1..=cycles {
        mid(&mut sim, cycle);
        sim.tick_with(|| {
            let _ = send.try_call(());
        });
    }
    sim.trace_finish().unwrap();
    read_wave(&path).times
}

#[test]
fn trace_range_roi_only() {
    let times = run_top_times("range-roi", 8, |sim| sim.trace_range(2, 5), |_, _| {});
    assert_eq!(times, vec![0, 2, 3, 4], "0 = initial x frame, samples ROI only");
}

#[test]
fn trace_range_multiple_windows_merge() {
    let mut sim = Sim::new();
    sim.trace_set_ranges(&[(7, 9), (1, 3), (3, 4), (8, 10)]);
    assert_eq!(sim.trace_ranges(), &[(1, 4), (7, 10)]);
    let times = run_top_times(
        "range-multi",
        10,
        |sim| sim.trace_set_ranges(&[(7, 9), (1, 3), (3, 4), (8, 10)]),
        |_, _| {},
    );
    assert_eq!(times, vec![0, 1, 2, 3, 7, 8, 9]);
}

#[test]
fn trace_range_and_enable_compose() {
    let times = run_top_times(
        "range-enable",
        8,
        |sim| sim.trace_range(1, 7),
        |sim, cycle| {
            if cycle == 3 {
                sim.trace_enable(false);
            }
            if cycle == 5 {
                sim.trace_enable(true);
            }
        },
    );
    assert_eq!(times, vec![0, 1, 2, 5, 6]);
}

#[test]
fn trace_range_runtime_change_and_clear() {
    let times = run_top_times(
        "range-change",
        8,
        |sim| sim.trace_range(1, 3),
        |sim, cycle| {
            if cycle == 4 {
                sim.trace_range(4, 6);
            }
            if cycle == 7 {
                sim.trace_range_clear();
            }
        },
    );
    assert_eq!(times, vec![0, 1, 2, 4, 5, 7, 8]);
}

#[test]
fn trace_range_spec_env_args() {
    let times = run_top_times(
        "range-spec",
        10,
        |sim| sim.trace_ranges_from_spec(" 2:4 , 8: ").unwrap(),
        |_, _| {},
    );
    assert_eq!(times, vec![0, 2, 3, 8, 9, 10]);

    let mut sim = Sim::new();
    assert!(sim
        .trace_range_from_env_or_args(["prog", "--trace-range=5:9"])
        .unwrap());
    assert_eq!(sim.trace_ranges(), &[(5, 9)]);
    let mut sim = Sim::new();
    assert!(sim
        .trace_range_from_env_or_args(["prog", "--trace-range", ":3"])
        .unwrap());
    assert_eq!(sim.trace_ranges(), &[(0, 3)]);

    std::env::set_var("RATCHET_TRACE_RANGE", "10:20,30:");
    let mut sim = Sim::new();
    let applied = sim.trace_range_from_env();
    std::env::remove_var("RATCHET_TRACE_RANGE");
    assert!(applied.unwrap());
    assert_eq!(sim.trace_ranges(), &[(10, 20), (30, u64::MAX)]);

    let mut sim = Sim::new();
    sim.trace_range(1, 2);
    for bad in ["5", "9:5", "5:5", "a:b", "1:2:3", "-1:4"] {
        assert!(sim.trace_ranges_from_spec(bad).is_err(), "spec {bad:?}");
        assert_eq!(sim.trace_ranges(), &[(1, 2)]);
    }
    assert!(ratchet::parse_trace_range_spec("").unwrap().is_empty());
}
