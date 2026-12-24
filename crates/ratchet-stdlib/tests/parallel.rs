//! Parallel-execution determinism tests (TODO 3).
//!
//! Parallel mode must be observably identical to serial execution:
//! same per-cycle outputs, same final state, same cycle count, same
//! fault reporting, and the same waveform. Each test below runs one
//! model at 0 (serial) / 2 / 4 / 8 total threads with
//! `set_parallel_min_actions(1)` so even small models take the
//! parallel path, and compares the full observable trace against
//! the serial run (plus directed expectations where they exist, so
//! the comparison cannot pass vacuously on a broken-but-stable
//! model).

use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, ExternalId, Next, Pending, Sim};
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};
use ratchet_stdlib::{BypassQueueCL, NormalQueueCL, PipeQueueCL};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::rc::Rc;

/// Thread counts exercised by every determinism test: 0 = serial.
const THREAD_COUNTS: [usize; 4] = [0, 2, 4, 8];

fn configure_parallel(sim: &mut Sim, threads: usize) {
    assert_eq!(sim.parallel_threads(), 0, "parallel mode is off by default");
    sim.set_parallel_min_actions(1);
    sim.set_parallel_threads(threads);
    let expected = if threads <= 1 { 0 } else { threads };
    assert_eq!(sim.parallel_threads(), expected, "threads={threads}");
}

/// xorshift64* — deterministic stimulus, identical across runs.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed | 1)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn chance(&mut self, num: u64, den: u64) -> bool {
        self.next_u64() % den < num
    }
}

// ============================ 1. pipeline ============================

#[derive(Debug, PartialEq)]
struct PipelineOutcome {
    trace: Vec<(u32, i64)>,
    cycles: u64,
    sim_cycle: u64,
    regs: [i64; 8],
    stall_cycles: u64,
    dropped: u64,
}

fn run_pipeline(threads: usize) -> PipelineOutcome {
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    configure_parallel(&mut sim, threads);

    let sink = top.borrow().sink.clone();
    let mut cycles = 0u64;
    loop {
        cycles += 1;
        assert!(
            cycles <= 200,
            "pipeline did not halt; trace: {:?}",
            sink.borrow().trace()
        );
        sim.tick_with(|| {
            let _ = status.try_call(());
        });
        if sink.borrow().halted {
            break;
        }
    }
    let fetch = top.borrow().fetch.clone();
    let execute = top.borrow().execute.clone();
    let outcome = PipelineOutcome {
        trace: sink.borrow().trace(),
        cycles,
        sim_cycle: sim.cycle(),
        regs: execute.borrow().regs,
        stall_cycles: fetch.borrow().stall_cycles,
        dropped: execute.borrow().dropped,
    };
    outcome
}

#[test]
fn pipeline_determinism_across_thread_counts() {
    // Directed expectations from tests/pipeline.rs, so the serial
    // reference itself is pinned, not just self-consistent.
    let expected_trace: Vec<(u32, i64)> = vec![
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
    let serial = run_pipeline(0);
    assert_eq!(serial.trace, expected_trace, "serial retire trace");
    assert_eq!(serial.cycles, 23, "serial exact cycle count");
    assert_eq!(serial.sim_cycle, 23, "serial sim cycle");
    assert_eq!(
        serial.regs,
        [0, 20, 23, 9, 3, 7, 14, 12],
        "serial final regs"
    );
    assert_eq!(serial.stall_cycles, 3, "serial fetch stall cycles");
    assert_eq!(serial.dropped, 2, "serial flushed instructions");

    for threads in THREAD_COUNTS {
        let outcome = run_pipeline(threads);
        assert_eq!(outcome, serial, "pipeline outcome at threads={threads}");
    }
}

// ============================ 2. queue corpus ============================
//
// Eight independent lanes, each a chain of stdlib queues with a
// pump between consecutive queues:
//
//   ext enq -> BypassQueue -> pump -> PipeQueue -> pump
//           -> NormalQueue -> pump -> BypassQueue -> ext deq
//
// Within a lane the pumps are sequenced against each other by the
// queues' visibility classes (pipe queues order consumer before
// producer, the bypass tail orders producer before the external
// deq), but lanes are mutually independent, so each schedule level
// holds one pump per lane: real parallel batches, with
// backpressure (small capacities, a held slot in every pump) and
// all three queue flavours in the loop.

/// Moves one value per cycle from an upstream queue to a
/// downstream queue, holding it when downstream backpressures.
/// `salt` tags values per stage so lane/stage mix-ups show up in
/// the dequeued stream.
#[cl_component]
pub struct PumpCL {
    #[pending]
    pub held: Pending<u64>,
    #[state(default = 0)]
    pub moved: u64,
    #[next]
    pub moved_next: Next<u64>,
    #[caller]
    pub deq_in: Caller<(), u64>,
    #[caller]
    pub enq_out: Caller<u64, ()>,
    pub salt: u64,
}

impl PumpCL {
    pub fn construct(salt: u64) -> Self {
        Self::cl_new(salt)
    }
}

#[cl_impl]
impl PumpCL {
    #[once]
    pub fn up_pump(&mut self) {
        let mut fwd: Option<u64> = None;
        let mut from_held = false;
        if self.held.valid() {
            fwd = Some(self.held.peek());
            from_held = true;
        } else {
            match self.deq_in.try_call(()) {
                Some(v) => {
                    fwd = Some(v.wrapping_add(self.salt));
                }
                None => {}
            }
        }
        match fwd {
            Some(w) => {
                if self.enq_out.try_call(w).is_some() {
                    self.moved_next.set(self.moved + 1);
                    if from_held {
                        self.held.consume();
                    }
                } else if !from_held {
                    self.held.set(w);
                }
            }
            None => {}
        }
    }
}

const QUEUE_LANES: usize = 8;
const QUEUE_CYCLES: usize = 300;
const QUEUE_DRAIN_CYCLES: usize = 80;

struct Lane {
    enq: Caller<u64, ()>,
    deq: Caller<(), u64>,
    enq_id: ExternalId,
    deq_id: ExternalId,
    q0: CompHandle<BypassQueueCL<u64, 4>>,
    q1: CompHandle<PipeQueueCL<u64, 3>>,
    q2: CompHandle<NormalQueueCL<u64, 2>>,
    q3: CompHandle<BypassQueueCL<u64, 4>>,
    pumps: Vec<CompHandle<PumpCL>>,
}

/// One cycle of stimulus for one lane: (enq attempt, value, deq attempt).
type LaneStim = (bool, u64, bool);

fn queue_stimulus() -> Vec<Vec<LaneStim>> {
    let mut rng = Rng::new(0x51ab_3f9d_77c2_1045);
    let mut stim = Vec::with_capacity(QUEUE_CYCLES + QUEUE_DRAIN_CYCLES);
    for cycle in 0..QUEUE_CYCLES {
        let mut row = Vec::with_capacity(QUEUE_LANES);
        for lane in 0..QUEUE_LANES {
            let enq = rng.chance(3, 4);
            let deq = rng.chance(3, 5);
            // Strictly increasing per lane, so the dequeued stream
            // must be strictly increasing too (FIFO through the
            // whole chain, salts are per-lane constants).
            let value = ((lane as u64 + 1) << 48) | cycle as u64;
            row.push((enq, value, deq));
        }
        stim.push(row);
    }
    // Drain: no new input, deq every cycle until the chains empty.
    for _ in 0..QUEUE_DRAIN_CYCLES {
        stim.push(vec![(false, 0, true); QUEUE_LANES]);
    }
    stim
}

#[derive(Clone, Debug, PartialEq)]
struct LaneObs {
    /// `None` = no enq attempt this cycle.
    enq_ok: Option<bool>,
    deq: Option<u64>,
    counts: [u32; 4],
    /// (valid, consumed) of each pump's held slot after the tick.
    held: [(bool, bool); 3],
    moved: [u64; 3],
}

fn run_queue_corpus(threads: usize, stim: &[Vec<LaneStim>]) -> Vec<Vec<LaneObs>> {
    let mut sim = Sim::new();
    let mut lanes: Vec<Lane> = Vec::new();
    for lane in 0..QUEUE_LANES {
        let q0 = sim.add_named(
            &format!("lane{lane}.q0"),
            BypassQueueCL::<u64, 4>::construct(),
        );
        let q1 = sim.add_named(
            &format!("lane{lane}.q1"),
            PipeQueueCL::<u64, 3>::construct(),
        );
        let q2 = sim.add_named(
            &format!("lane{lane}.q2"),
            NormalQueueCL::<u64, 2>::construct(),
        );
        let q3 = sim.add_named(
            &format!("lane{lane}.q3"),
            BypassQueueCL::<u64, 4>::construct(),
        );
        let mut pumps = Vec::new();
        for stage in 0..3 {
            let salt = (lane as u64 + 1) * 1000 + stage as u64;
            pumps.push(sim.add_named(&format!("lane{lane}.pump{stage}"), PumpCL::construct(salt)));
        }
        bind(
            &mut pumps[0].borrow_mut().deq_in,
            &q0,
            BypassQueueCL::deq_ref(),
        );
        bind(
            &mut pumps[0].borrow_mut().enq_out,
            &q1,
            PipeQueueCL::enq_ref(),
        );
        bind(
            &mut pumps[1].borrow_mut().deq_in,
            &q1,
            PipeQueueCL::deq_ref(),
        );
        bind(
            &mut pumps[1].borrow_mut().enq_out,
            &q2,
            NormalQueueCL::enq_ref(),
        );
        bind(
            &mut pumps[2].borrow_mut().deq_in,
            &q2,
            NormalQueueCL::deq_ref(),
        );
        bind(
            &mut pumps[2].borrow_mut().enq_out,
            &q3,
            BypassQueueCL::enq_ref(),
        );

        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        bind(&mut enq, &q0, BypassQueueCL::enq_ref());
        bind(&mut deq, &q3, BypassQueueCL::deq_ref());
        let enq_id = sim.declare_external(&enq);
        let deq_id = sim.declare_external(&deq);
        lanes.push(Lane {
            enq,
            deq,
            enq_id,
            deq_id,
            q0,
            q1,
            q2,
            q3,
            pumps,
        });
    }
    sim.elaborate().expect("queue corpus elaborates");
    configure_parallel(&mut sim, threads);

    let mut trace = Vec::with_capacity(stim.len());
    for row in stim {
        let results: Rc<RefCell<Vec<(Option<bool>, Option<u64>)>>> =
            Rc::new(RefCell::new(vec![(None, None); QUEUE_LANES]));
        let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
        for (lane, &(enq_attempt, value, deq_attempt)) in row.iter().enumerate() {
            if enq_attempt {
                let enq = lanes[lane].enq.clone();
                let results = results.clone();
                parts.push((
                    lanes[lane].enq_id,
                    Box::new(move || {
                        results.borrow_mut()[lane].0 = Some(enq.try_call(value).is_some());
                    }),
                ));
            }
            if deq_attempt {
                let deq = lanes[lane].deq.clone();
                let results = results.clone();
                parts.push((
                    lanes[lane].deq_id,
                    Box::new(move || {
                        results.borrow_mut()[lane].1 = deq.try_call(());
                    }),
                ));
            }
        }
        let mut part_refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
            .iter_mut()
            .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
            .collect();
        sim.tick_parts(&mut part_refs);

        let results = results.borrow();
        let mut obs = Vec::with_capacity(QUEUE_LANES);
        for (lane, l) in lanes.iter().enumerate() {
            obs.push(LaneObs {
                enq_ok: results[lane].0,
                deq: results[lane].1,
                counts: [
                    l.q0.borrow().count,
                    l.q1.borrow().count,
                    l.q2.borrow().count,
                    l.q3.borrow().count,
                ],
                held: [
                    (
                        l.pumps[0].borrow().held.valid(),
                        l.pumps[0].borrow().held.consumed(),
                    ),
                    (
                        l.pumps[1].borrow().held.valid(),
                        l.pumps[1].borrow().held.consumed(),
                    ),
                    (
                        l.pumps[2].borrow().held.valid(),
                        l.pumps[2].borrow().held.consumed(),
                    ),
                ],
                moved: [
                    l.pumps[0].borrow().moved,
                    l.pumps[1].borrow().moved,
                    l.pumps[2].borrow().moved,
                ],
            });
        }
        trace.push(obs);
    }
    trace
}

#[test]
fn queue_corpus_determinism_across_thread_counts() {
    let stim = queue_stimulus();
    let serial = run_queue_corpus(0, &stim);

    // Sanity on the serial reference: the corpus really moved data,
    // really backpressured, kept FIFO order per lane, and drained
    // completely (every accepted value eventually dequeued).
    let mut total_dequeued = 0usize;
    let mut total_rejected = 0usize;
    for lane in 0..QUEUE_LANES {
        let mut accepted = 0usize;
        let mut dequeued: Vec<u64> = Vec::new();
        for row in &serial {
            match row[lane].enq_ok {
                Some(true) => accepted += 1,
                Some(false) => total_rejected += 1,
                None => {}
            }
            if let Some(v) = row[lane].deq {
                dequeued.push(v);
            }
        }
        total_dequeued += dequeued.len();
        assert_eq!(
            accepted,
            dequeued.len(),
            "lane {lane}: drain lost or duplicated values"
        );
        assert!(
            dequeued.windows(2).all(|w| w[0] < w[1]),
            "lane {lane}: dequeued stream not strictly increasing: {dequeued:?}"
        );
        let last = &serial.last().unwrap()[lane];
        assert_eq!(
            last.counts,
            [0, 0, 0, 0],
            "lane {lane}: queues not empty after drain"
        );
        assert!(
            last.held
                .iter()
                .all(|&(valid, consumed)| !valid || consumed),
            "lane {lane}: pump still holding after drain: {:?}",
            last.held
        );
    }
    assert!(
        total_dequeued > 500,
        "corpus moved too little data: {total_dequeued}"
    );
    assert!(
        total_rejected > 0,
        "corpus never backpressured the external enq"
    );

    for threads in THREAD_COUNTS {
        let trace = run_queue_corpus(threads, &stim);
        assert_eq!(trace, serial, "queue corpus trace at threads={threads}");
    }
}

// ============================ 3. wide randomized model ============================
//
// 64 independent workers, each fed by its own external interface
// and calling its own disjoint sink. All worker `#[once]` blocks
// sit in one schedule level with pairwise-disjoint touch sets, so
// this is the widest batch the parallel executor can form.

#[cl_component]
pub struct WorkerCL {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[state(default = 0)]
    pub out: u64,
    #[next]
    pub out_next: Next<u64>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
    pub seed: u64,
    pub idx: u64,
}

impl WorkerCL {
    pub fn construct(seed: u64, idx: u64) -> Self {
        Self::cl_new(seed, idx)
    }
}

#[cl_impl]
impl WorkerCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_work(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let mut x = self.acc ^ v ^ self.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut i = 0u64;
            while i < 24 {
                x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
                x = x ^ (x >> 29);
                x = x.wrapping_add(self.idx.wrapping_add(i));
                i += 1;
            }
            self.acc_next.set(x);
            let out = x.rotate_left(17) ^ self.seen;
            self.out_next.set(out);
            self.seen_next.set(self.seen + 1);
            // The sink consumes in COMMIT every cycle, so it is
            // always ready for the next send.
            let _ = self.send.try_call(out);
        }
    }
}

#[cl_component]
pub struct WideSinkCL {
    #[pending]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = 0)]
    pub sum: u64,
    #[state(default = 0)]
    pub last: u64,
}

impl WideSinkCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl WideSinkCL {
    #[callee]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[commit]
    pub fn up_log(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.count += 1;
            self.sum = self.sum.wrapping_add(v);
            self.last = v;
        }
    }
}

const WIDE_WORKERS: usize = 64;
const WIDE_CYCLES: usize = 220;

fn wide_stimulus() -> Vec<Vec<Option<u64>>> {
    let mut rng = Rng::new(0x0bad_5eed_1234_5678);
    (0..WIDE_CYCLES)
        .map(|_| {
            (0..WIDE_WORKERS)
                .map(|_| {
                    if rng.chance(3, 4) {
                        Some(rng.next_u64())
                    } else {
                        None
                    }
                })
                .collect()
        })
        .collect()
}

#[derive(Clone, Copy)]
enum WideMode {
    Fixed(usize),
    /// Serial, then 4 threads, then off again, mid-run.
    Toggle,
}

/// Per-cycle observable snapshot of one worker and its sink:
/// (acc, out, seen, sink count, sink sum, sink last).
type WorkerObs = (u64, u64, u64, u64, u64, u64);

fn run_wide(mode: WideMode, stim: &[Vec<Option<u64>>]) -> Vec<Vec<WorkerObs>> {
    let mut sim = Sim::new();
    let mut workers = Vec::new();
    let mut sinks = Vec::new();
    let mut prods: Vec<(Caller<u64, ()>, ExternalId)> = Vec::new();
    for i in 0..WIDE_WORKERS {
        let worker = sim.add_named(
            &format!("worker{i}"),
            WorkerCL::construct(0x1000_0000 + i as u64 * 0x101, i as u64),
        );
        let sink = sim.add_named(&format!("sink{i}"), WideSinkCL::construct());
        bind(&mut worker.borrow_mut().send, &sink, WideSinkCL::recv_ref());
        let mut prod = Caller::unbound();
        bind(&mut prod, &worker, WorkerCL::recv_ref());
        let prod_id = sim.declare_external(&prod);
        prods.push((prod, prod_id));
        workers.push(worker);
        sinks.push(sink);
    }
    sim.elaborate().expect("wide model elaborates");
    sim.set_parallel_min_actions(1);
    match mode {
        WideMode::Fixed(threads) => {
            assert_eq!(sim.parallel_threads(), 0, "parallel mode is off by default");
            sim.set_parallel_threads(threads);
            let expected = if threads <= 1 { 0 } else { threads };
            assert_eq!(sim.parallel_threads(), expected, "threads={threads}");
        }
        WideMode::Toggle => {
            assert_eq!(sim.parallel_threads(), 0, "toggle run starts serial");
        }
    }

    // Two drain cycles flush the last sends through the sinks'
    // COMMIT and the workers' #[next] state.
    let total_cycles = stim.len() + 2;
    let mut trace = Vec::with_capacity(total_cycles);
    for cycle in 0..total_cycles {
        if let WideMode::Toggle = mode {
            match cycle {
                70 => {
                    sim.set_parallel_threads(4);
                    assert_eq!(sim.parallel_threads(), 4, "toggle on at cycle 70");
                }
                140 => {
                    sim.set_parallel(false);
                    assert_eq!(sim.parallel_threads(), 0, "toggle off at cycle 140");
                }
                _ => {}
            }
        }
        let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
        if cycle < stim.len() {
            for (i, input) in stim[cycle].iter().enumerate() {
                if let Some(v) = *input {
                    let prod = prods[i].0.clone();
                    parts.push((
                        prods[i].1,
                        Box::new(move || {
                            assert!(prod.try_call(v).is_some(), "worker recv always ready");
                        }),
                    ));
                }
            }
        }
        let mut part_refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
            .iter_mut()
            .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
            .collect();
        sim.tick_parts(&mut part_refs);

        trace.push(
            workers
                .iter()
                .zip(&sinks)
                .map(|(w, s)| {
                    let w = w.borrow();
                    let s = s.borrow();
                    (w.acc, w.out, w.seen, s.count, s.sum, s.last)
                })
                .collect(),
        );
    }
    trace
}

#[test]
fn wide_model_determinism_across_thread_counts() {
    let stim = wide_stimulus();
    let serial = run_wide(WideMode::Fixed(0), &stim);
    assert_eq!(serial.len(), WIDE_CYCLES + 2);

    // Sanity: every input was seen and reached its sink, and the
    // workers actually diverged from one another.
    let inputs: u64 = stim.iter().flatten().filter(|v| v.is_some()).count() as u64;
    let last = serial.last().unwrap();
    let seen: u64 = last.iter().map(|w| w.2).sum();
    let sunk: u64 = last.iter().map(|w| w.3).sum();
    assert_eq!(seen, inputs, "workers saw every input");
    assert_eq!(sunk, inputs, "every worker output reached its sink");
    let distinct_accs: std::collections::HashSet<u64> = last.iter().map(|w| w.0).collect();
    assert!(
        distinct_accs.len() >= WIDE_WORKERS - 4,
        "worker accumulators barely diverged: {} distinct",
        distinct_accs.len()
    );

    for threads in THREAD_COUNTS {
        let trace = run_wide(WideMode::Fixed(threads), &stim);
        assert_eq!(trace, serial, "wide model trace at threads={threads}");
    }
}

// ============================ 4. fault reporting ============================
//
// Two independent actions in the same level both fault. Alpha is
// registered second but sorts first in the schedule (deterministic
// name tie-break: FaultAlphaCL.boom < FaultBetaCL.boom), and alpha
// spins before panicking so beta finishes first in wall-clock time
// on any thread count. The reported fault must still be alpha's —
// earliest in schedule order, not first to finish — and the cycle
// must not advance.

#[cl_component]
pub struct FaultAlphaCL {
    #[state(default = false)]
    pub armed: bool,
    #[state(default = 0)]
    pub spins: u64,
    #[next]
    pub spins_next: Next<u64>,
}

impl FaultAlphaCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FaultAlphaCL {
    #[once]
    pub fn boom(&mut self) {
        if self.armed {
            let mut x = self.spins ^ 0x1234_5678_9abc_def0;
            let mut i = 0u64;
            while i < 100_000 {
                x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
                x = x ^ (x >> 29);
                x = x.wrapping_add(i);
                i += 1;
            }
            self.spins_next.set(x);
            panic!("parallel-fault-alpha");
        } else {
            self.spins_next.set(self.spins + 1);
        }
    }
}

#[cl_component]
pub struct FaultBetaCL {
    #[state(default = false)]
    pub armed: bool,
    #[state(default = 0)]
    pub spins: u64,
    #[next]
    pub spins_next: Next<u64>,
}

impl FaultBetaCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FaultBetaCL {
    #[once]
    pub fn boom(&mut self) {
        if self.armed {
            panic!("parallel-fault-beta");
        } else {
            self.spins_next.set(self.spins + 1);
        }
    }
}

fn panic_message(payload: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic payload>".to_string()
    }
}

#[test]
fn parallel_fault_reports_schedule_earliest_and_holds_cycle() {
    for threads in THREAD_COUNTS {
        let mut sim = Sim::new();
        // Beta registered first: registration order must not decide
        // the reported fault; the schedule name tie-break does.
        let beta = sim.add_named("beta", FaultBetaCL::construct());
        let alpha = sim.add_named("alpha", FaultAlphaCL::construct());
        sim.elaborate().expect("fault model elaborates");
        let listing = sim.schedule_listing();
        let alpha_pos = listing
            .find("FaultAlphaCL.boom")
            .expect("alpha in schedule listing");
        let beta_pos = listing
            .find("FaultBetaCL.boom")
            .expect("beta in schedule listing");
        assert!(
            alpha_pos < beta_pos,
            "alpha must precede beta in schedule order:\n{listing}"
        );
        configure_parallel(&mut sim, threads);

        // One clean tick first: the cycle advances normally.
        sim.tick();
        assert_eq!(
            sim.cycle(),
            1,
            "threads={threads}: clean tick advances cycle"
        );

        alpha.borrow_mut().armed = true;
        beta.borrow_mut().armed = true;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            sim.tick();
        }));
        let payload = result.expect_err("faulting tick must panic");
        assert_eq!(
            panic_message(&payload),
            "parallel-fault-alpha",
            "threads={threads}: earliest fault in schedule order is reported"
        );
        assert_eq!(
            sim.cycle(),
            1,
            "threads={threads}: faulting tick does not advance the cycle"
        );
    }
}

// ============================ 5. toggling ============================

#[test]
fn parallel_toggle_mid_run_matches_all_serial() {
    // API surface: default off, set_parallel(true) picks a real
    // thread count, 1 thread is off, set_parallel(false) is off.
    let mut probe = Sim::new();
    assert_eq!(probe.parallel_threads(), 0, "default off");
    probe.set_parallel(true);
    assert!(
        probe.parallel_threads() >= 2,
        "set_parallel(true) enables >1 threads"
    );
    probe.set_parallel_threads(1);
    assert_eq!(probe.parallel_threads(), 0, "1 thread is off");
    probe.set_parallel_threads(4);
    assert_eq!(probe.parallel_threads(), 4);
    probe.set_parallel(false);
    assert_eq!(probe.parallel_threads(), 0, "set_parallel(false) is off");

    // Serial for 70 cycles, 4 threads for 70, serial again for the
    // rest (transitions asserted inside run_wide): identical to
    // the all-serial run, per cycle.
    let stim = wide_stimulus();
    let serial = run_wide(WideMode::Fixed(0), &stim);
    let toggled = run_wide(WideMode::Toggle, &stim);
    assert_eq!(toggled, serial, "toggled run diverges from all-serial");
}

// ============================ 6. FST identity ============================
//
// The FST header embeds a wall-clock date string (seconds since
// epoch), so raw file bytes can legitimately differ between two
// runs that straddle a second boundary. Compare the decoded
// waveform instead — every signal's full change list, read back
// with wellen as in tests/trace.rs — which is the identity that
// matters and is strictly stronger than a byte compare modulo the
// header.

#[derive(Debug, PartialEq)]
struct Wave {
    times: Vec<u64>,
    widths: BTreeMap<String, u32>,
    changes: BTreeMap<String, Vec<(u64, String)>>,
}

fn read_wave(path: &PathBuf) -> Wave {
    let mut wave = wellen::simple::read(path).expect("wellen reads the FST");
    let times: Vec<u64> = wave.time_table().to_vec();
    let vars: Vec<wellen::VarRef> = wave.hierarchy().all_vars().collect();
    let mut names = Vec::new();
    let mut widths = BTreeMap::new();
    for v in &vars {
        let var = &wave.hierarchy()[*v];
        let name = var.full_name(wave.hierarchy());
        widths.insert(name.clone(), var.length(wave.hierarchy()).unwrap_or(0));
        names.push(name);
    }
    let sigs: Vec<wellen::SignalRef> = vars
        .iter()
        .map(|v| wave.hierarchy()[*v].signal_ref())
        .collect();
    wave.load_signals(&sigs);
    let mut changes = BTreeMap::new();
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
    Wave {
        times,
        widths,
        changes,
    }
}

fn run_pipeline_traced(threads: usize) -> Wave {
    let path = std::env::temp_dir().join(format!(
        "ratchet-parallel-fst-{}-{}.fst",
        threads,
        std::process::id()
    ));
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    configure_parallel(&mut sim, threads);
    sim.trace_fst(&path).expect("trace starts");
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
    assert!(sink.borrow().halted, "pipeline halted at threads={threads}");
    sim.trace_finish().expect("trace finishes");
    let wave = read_wave(&path);
    let _ = std::fs::remove_file(&path);
    wave
}

#[test]
fn pipeline_fst_waveform_identical_serial_vs_parallel() {
    let serial = run_pipeline_traced(0);
    assert!(
        serial.widths.len() > 200,
        "dump-everything signal count: {}",
        serial.widths.len()
    );
    assert_eq!(
        serial.times.first(),
        Some(&0),
        "reset cycle dumped as cycle 0"
    );
    for threads in [2, 4, 8] {
        let wave = run_pipeline_traced(threads);
        assert_eq!(wave, serial, "FST waveform at threads={threads}");
    }
}
