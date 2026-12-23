//! Worked example (MVP spec §10, grill G5): `ArbiterCL<Msg, 4>`
//! feeding `BypassQueueCL<Msg, 4>`, four source agents contending,
//! a consumer agent with randomized backpressure, an internal
//! monitor tap feeding the scoreboard's expected side, and
//! grant×occupancy coverage. This is the template a user copies
//! for a real DUT.
//!
//! Payload `Msg = u64` encodes `source << 56 | seq`. Checks:
//! queue FIFO integrity (tap vs deq scoreboard), per-source order
//! preservation, completeness (every sent item dequeued exactly
//! once, via scoreboard check + consumer count).

use std::cell::RefCell;
use std::rc::Rc;

use ratchet::{bind, Caller, ExternalId, Sim, TapReceiver};
use ratchet_stdlib::{ArbPolicy, ArbiterCL, BypassQueueCL};

use crate::coverage::{Coverpoint, Cross};
use crate::executor::{run_test, Children, Component, Ctx, RunConfig, TestResult};
use crate::report::Knobs;
use crate::scoreboard::Scoreboard;
use crate::tlm::{seq_fn, AnalysisPort, Sequencer};

pub const SOURCES: usize = 4;
pub const QUEUE_DEPTH: usize = 4;

fn encode(src: u64, seq: u64) -> u64 {
    (src << 56) | seq
}
fn src_of(msg: u64) -> u64 {
    msg >> 56
}
fn seq_of(msg: u64) -> u64 {
    msg & ((1u64 << 56) - 1)
}

/// Mutation hooks for verification-of-the-verification tests.
/// Not part of the template a user copies.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sabotage {
    None,
    /// Deq monitor silently drops the first observed item: the
    /// scoreboard must report an unmatched expected item.
    DropFirstActual,
}

struct CoverageState {
    grant: Coverpoint<u64>,
    occ: Coverpoint<u64>,
    cross: Cross<u64, u64>,
}

impl CoverageState {
    fn new() -> Self {
        let grant = Coverpoint::new("grant_src").bins_for_values(&[0, 1, 2, 3]);
        let occ = Coverpoint::new("queue_occ")
            .bin("low", |v: &u64| *v <= 1)
            .bin("some", |v: &u64| *v >= 2 && *v < QUEUE_DEPTH as u64)
            .bin("full", |v: &u64| *v >= QUEUE_DEPTH as u64);
        let cross = Cross::new("grant_x_occ", &grant, &occ);
        CoverageState { grant, occ, cross }
    }
}

struct Shared {
    board: Rc<RefCell<Scoreboard<u64>>>,
    coverage: Rc<RefCell<CoverageState>>,
    received: Rc<RefCell<Vec<u64>>>,
    sabotage: Sabotage,
}

struct SourceAgent {
    idx: usize,
    ext: ExternalId,
    caller: Caller<u64, ()>,
    sequencer: Sequencer<u64>,
    items: u64,
}

impl Component for SourceAgent {
    fn run(&mut self, ctx: &Ctx) {
        let caller = self.caller.clone();
        let port = self.sequencer.port();
        let drv_ctx = ctx.clone();
        ctx.spawn_interface("driver", self.ext, async move {
            loop {
                let item = drv_ctx.labeled("get_next_item", port.get_next_item()).await;
                while !caller.rdy() {
                    drv_ctx.next_cycle().await;
                }
                caller.call(item.req);
                port.item_done(item.id, item.req);
                drv_ctx.mark_progress();
            }
        });
        let idx = self.idx as u64;
        let items = self.items;
        ctx.start_sequence(
            "seq",
            seq_fn(move |mut sctx| async move {
                for seq in 0..items {
                    // Random inter-item idle, weighted toward bursts.
                    let idle = sctx.rng.dist(&[(6, 0u64), (3, 1), (1, 3)]);
                    for _ in 0..idle {
                        sctx.ctx.next_cycle().await;
                    }
                    sctx.finish_item(encode(idx, seq));
                }
            }),
            self.sequencer.clone(),
        );
    }
}

struct ConsumerAgent {
    ext: ExternalId,
    caller: Caller<(), u64>,
    total: u64,
    backpressure_pct: u64,
    shared: Rc<Shared>,
    analysis: AnalysisPort<u64>,
}

impl Component for ConsumerAgent {
    fn run(&mut self, ctx: &Ctx) {
        let caller = self.caller.clone();
        let total = self.total;
        let bp = self.backpressure_pct;
        let shared = self.shared.clone();
        let analysis = self.analysis.clone();
        let mut rng = ctx.rng("consumer");
        let task_ctx = ctx.clone();
        ctx.spawn_interface("driver", self.ext, async move {
            let _guard = task_ctx.raise_objection("consumer draining");
            let mut got = 0u64;
            let mut dropped = false;
            while got < total {
                if rng.bool_pct(bp) {
                    task_ctx.next_cycle().await;
                    continue;
                }
                if caller.rdy() {
                    let msg = caller.call(());
                    got += 1;
                    task_ctx.mark_progress();
                    if shared.sabotage == Sabotage::DropFirstActual && !dropped {
                        dropped = true;
                        continue;
                    }
                    analysis.write(&msg);
                } else {
                    task_ctx.next_cycle().await;
                }
            }
        });
    }
}

struct Monitor {
    tap: Option<TapReceiver<u64, ()>>,
    queue: ratchet::CompHandle<BypassQueueCL<u64, QUEUE_DEPTH>>,
    shared: Rc<Shared>,
}

impl Component for Monitor {
    fn run(&mut self, ctx: &Ctx) {
        let tap = self.tap.take().expect("monitor run once");
        let queue = self.queue.clone();
        let shared = self.shared.clone();
        let task_ctx = ctx.clone();
        ctx.spawn("tap_monitor", async move {
            loop {
                let ev = task_ctx.labeled("tap arb.send", tap.recv()).await;
                task_ctx.mark_progress();
                shared.board.borrow_mut().write_expected(&task_ctx, ev.args);
                // Effective occupancy: committed count plus the
                // in-flight enq (count increments at next COMMIT).
                let occ = {
                    let q = queue.borrow();
                    q.count as u64 + q.push_req.valid() as u64
                };
                let mut cov = shared.coverage.borrow_mut();
                let src = src_of(ev.args);
                let al = cov.grant.classify(&src);
                let bl = cov.occ.classify(&occ);
                let _ = cov.grant.sample(&src);
                let _ = cov.occ.sample(&occ);
                if let (Some(al), Some(bl)) = (al, bl) {
                    cov.cross.sample_labels(&al, &bl);
                }
            }
        });
    }
}

struct Env {
    sources: Vec<SourceAgent>,
    consumer: Option<ConsumerAgent>,
    monitor: Option<Monitor>,
    shared: Rc<Shared>,
    items_per_source: u64,
}

impl Component for Env {
    fn build(&mut self, _ctx: &Ctx, children: &mut Children) {
        for (i, agent) in self.sources.drain(..).enumerate() {
            children.add(&format!("src{i}"), agent);
        }
        if let Some(c) = self.consumer.take() {
            children.add("consumer", c);
        }
        if let Some(m) = self.monitor.take() {
            children.add("monitor", m);
        }
    }

    fn check(&mut self, ctx: &Ctx) {
        self.shared.board.borrow().check(ctx);
        // Per-source order preservation + completeness.
        let received = self.shared.received.borrow();
        for src in 0..SOURCES as u64 {
            let seqs: Vec<u64> = received
                .iter()
                .filter(|m| src_of(**m) == src)
                .map(|m| seq_of(*m))
                .collect();
            let expected: Vec<u64> = (0..self.items_per_source).collect();
            if seqs != expected {
                ctx.error(format!(
                    "source {src}: received seqs {seqs:?}, expected {expected:?}"
                ));
            }
        }
    }

    fn report(&mut self, ctx: &Ctx) {
        let cov = self.shared.coverage.borrow();
        ctx.info(cov.grant.report_line());
        ctx.info(cov.occ.report_line());
        ctx.info(cov.cross.report_line());
    }
}

pub fn run_arbiter_queue(seed: u64, knobs: Knobs) -> TestResult {
    run_arbiter_queue_sabotage(seed, knobs, Sabotage::None)
}

pub fn run_arbiter_queue_sabotage(seed: u64, mut knobs: Knobs, sabotage: Sabotage) -> TestResult {
    let items_per_source = knobs.get_u64("items_per_source", 25).unwrap_or(25);
    let backpressure_pct = knobs.get_u64("backpressure_pct", 30).unwrap_or(30);
    let policy_name = knobs
        .get_str("policy", "rr")
        .unwrap_or_else(|_| "rr".to_string());
    let policy = match policy_name.as_str() {
        "fixed" => ArbPolicy::FixedPriority,
        _ => ArbPolicy::RoundRobin,
    };

    let mut sim = Sim::new();
    let arb = sim.add_named("arb", ArbiterCL::<u64, SOURCES>::construct(policy));
    let queue = sim.add_named("queue", BypassQueueCL::<u64, QUEUE_DEPTH>::construct());
    bind(&mut arb.borrow_mut().send, &queue, BypassQueueCL::enq_ref());
    let arb_send = arb.borrow().send.clone();
    let tap = sim.tap(&arb_send, "arb.send");

    let shared = Rc::new(Shared {
        board: Rc::new(RefCell::new(Scoreboard::new("queue_fifo"))),
        coverage: Rc::new(RefCell::new(CoverageState::new())),
        received: Rc::new(RefCell::new(Vec::new())),
        sabotage,
    });

    // Deq analysis: scoreboard actual side + received log.
    let analysis = AnalysisPort::<u64>::new();
    {
        let shared = shared.clone();
        analysis.subscribe(move |msg: &u64| {
            shared.received.borrow_mut().push(*msg);
        });
    }
    // Scoreboard actual needs a Ctx for error reporting; wire it in
    // Env::run time via a second subscription created there. Here we
    // subscribe a forwarder into a FIFO drained by a monitor task.
    let actual_fifo = crate::tlm::TlmFifo::<u64>::new("actual");
    {
        let fifo = actual_fifo.clone();
        analysis.subscribe(move |msg: &u64| {
            let _ = fifo.try_put(*msg);
        });
    }

    let mut sources = Vec::new();
    for i in 0..SOURCES {
        let mut caller = Caller::unbound();
        bind(&mut caller, &arb, ArbiterCL::recv_ref(i));
        let ext = sim.declare_external(&caller);
        sources.push(SourceAgent {
            idx: i,
            ext,
            caller,
            sequencer: Sequencer::new(&format!("seqr{i}")),
            items: items_per_source,
        });
    }
    let mut deq = Caller::unbound();
    bind(&mut deq, &queue, BypassQueueCL::deq_ref());
    let deq_ext = sim.declare_external(&deq);

    sim.elaborate().expect("arbiter->queue elaborates");

    let env = Env {
        sources,
        consumer: Some(ConsumerAgent {
            ext: deq_ext,
            caller: deq,
            total: items_per_source * SOURCES as u64,
            backpressure_pct,
            shared: shared.clone(),
            analysis,
        }),
        monitor: Some(Monitor {
            tap: Some(tap),
            queue: queue.clone(),
            shared: shared.clone(),
        }),
        shared: shared.clone(),
        items_per_source,
    };

    // Scoreboard-actual drainer is spawned by a wrapper component
    // so it gets a Ctx.
    struct Root {
        env: Option<Env>,
        actual_fifo: crate::tlm::TlmFifo<u64>,
        shared: Rc<Shared>,
    }
    impl Component for Root {
        fn build(&mut self, _ctx: &Ctx, children: &mut Children) {
            if let Some(env) = self.env.take() {
                children.add("env", env);
            }
        }
        fn run(&mut self, ctx: &Ctx) {
            let fifo = self.actual_fifo.clone();
            let shared = self.shared.clone();
            let task_ctx = ctx.clone();
            ctx.spawn("scoreboard_actual", async move {
                loop {
                    let msg = task_ctx.labeled("actual fifo", fifo.get()).await;
                    shared.board.borrow_mut().write_actual(&task_ctx, msg);
                }
            });
        }
    }

    let root = Root {
        env: Some(env),
        actual_fifo,
        shared,
    };
    run_test(
        "arbiter_queue",
        &mut sim,
        root,
        RunConfig {
            seed,
            knobs,
            drain_cycles: 20,
            ..Default::default()
        },
    )
}

// ---------- second example: TopPipelineCL (P1) ----------

use ratchet_stdlib::pipeline::{demo_program, Op, RetirePkt, TopPipelineCL};

use crate::agent::spawn_tap_monitor;
use crate::temporal::{assert_eventually_within, assert_implies_within};

/// Expected retire trace of `demo_program` (pc, result).
pub const PIPELINE_EXPECTED: &[(u32, i64)] = &[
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

struct PipelineEnv {
    status_ext: ExternalId,
    status: Caller<(), u64>,
    sink: ratchet::CompHandle<ratchet_stdlib::pipeline::RetireSinkCL>,
    tap: Option<TapReceiver<RetirePkt, ()>>,
    board: Rc<RefCell<Scoreboard<(u32, i64)>>>,
    opcode_cov: Rc<RefCell<Coverpoint<String>>>,
    retired: Rc<RefCell<Vec<(u64, u32)>>>, // (cycle, pc)
}

impl Component for PipelineEnv {
    fn run(&mut self, ctx: &Ctx) {
        // Expected side: reference retire trace.
        for item in PIPELINE_EXPECTED {
            self.board.borrow_mut().write_expected(ctx, *item);
        }
        // Monitor: internal retire tap -> analysis -> scoreboard.
        let analysis = AnalysisPort::<(u32, i64)>::new();
        {
            let board = self.board.clone();
            let cov = self.opcode_cov.clone();
            let retired = self.retired.clone();
            let prog = demo_program();
            let sub_ctx = ctx.clone();
            analysis.subscribe(move |item: &(u32, i64)| {
                board.borrow_mut().write_actual(&sub_ctx, *item);
                let op = format!("{:?}", prog[item.0 as usize].op);
                let _ = cov.borrow_mut().sample(&op);
                retired.borrow_mut().push((sub_ctx.cycle(), item.0));
            });
        }
        let tap = self.tap.take().expect("pipeline env run once");
        spawn_tap_monitor(ctx, "retire_monitor", tap, analysis, |ev| {
            Some((ev.args.pc, ev.args.result))
        });

        // Temporal assertions: halt eventually; DIV retire (pc 3)
        // is followed by its dependent (pc 4) within 3 cycles.
        let sink = self.sink.clone();
        assert_eventually_within(ctx, "halt_eventually", 100, move |_| sink.borrow().halted);
        let retired = self.retired.clone();
        let retired2 = self.retired.clone();
        assert_implies_within(
            ctx,
            "div_dependent_retires",
            3,
            move |cycle| {
                retired
                    .borrow()
                    .iter()
                    .any(|(c, pc)| *c == cycle && *pc == 3)
            },
            move |cycle| {
                retired2
                    .borrow()
                    .iter()
                    .any(|(c, pc)| *c <= cycle && *pc == 4)
            },
        );

        // Driver: poll status each cycle until halted.
        let status = self.status.clone();
        let sink = self.sink.clone();
        let task_ctx = ctx.clone();
        ctx.spawn_interface("status_driver", self.status_ext, async move {
            let _guard = task_ctx.raise_objection("pipeline running");
            loop {
                let _ = status.try_call(());
                if sink.borrow().halted {
                    return;
                }
                task_ctx.next_cycle().await;
            }
        });
    }

    fn check(&mut self, ctx: &Ctx) {
        self.board.borrow().check(ctx);
        let pcs: Vec<u32> = self.retired.borrow().iter().map(|(_, pc)| *pc).collect();
        if pcs.contains(&10) || pcs.contains(&11) {
            ctx.error(format!("flushed pc retired: {pcs:?}"));
        }
    }

    fn report(&mut self, ctx: &Ctx) {
        ctx.info(self.opcode_cov.borrow().report_line());
    }
}

/// Run the pipeline example: demo program, retire-tap scoreboard
/// against the reference trace, opcode coverage, temporal checks.
pub fn run_pipeline(seed: u64, knobs: Knobs) -> TestResult {
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    let status_ext = sim.declare_external(&status);
    let retire = top.borrow().execute.borrow().retire.clone();
    let tap = sim.tap(&retire, "execute.retire");
    let sink = top.borrow().sink.clone();
    sim.elaborate().expect("pipeline elaborates");

    let opcode_cov = Coverpoint::new("opcode").bins_for_values(&[
        format!("{:?}", Op::Addi),
        format!("{:?}", Op::Add),
        format!("{:?}", Op::Sub),
        format!("{:?}", Op::Div),
        format!("{:?}", Op::Beq),
        format!("{:?}", Op::Bne),
        format!("{:?}", Op::Halt),
    ]);
    let env = PipelineEnv {
        status_ext,
        status,
        sink,
        tap: Some(tap),
        board: Rc::new(RefCell::new(Scoreboard::new("retire_trace"))),
        opcode_cov: Rc::new(RefCell::new(opcode_cov)),
        retired: Rc::new(RefCell::new(Vec::new())),
    };
    run_test(
        "pipeline",
        &mut sim,
        env,
        RunConfig {
            seed,
            knobs,
            drain_cycles: 5,
            ..Default::default()
        },
    )
}

// ---------- RAL demo: register-mapped peripheral ----------

use ratchet::{cl_component, cl_impl, Pending};

use crate::ral::{
    Access, BitBashSeq, BusAccess, BusRsp, Field, IdentityAdapter, MirrorCheckSeq, RalPredictor,
    RegBlock, Register, ResetCheckSeq, UpdateSeq,
};
use crate::tlm::Sequence;

pub const RAL_ID_VALUE: u64 = 0x5241_5443; // "RATC"

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DemoBusReq {
    pub addr: u64,
    pub write: bool,
    pub data: u64,
}

/// Demo register-mapped peripheral (RAL first consumer):
/// CTRL 0x00 enable[0] RW, mode[2:1] RW, busy[3] RO;
/// STATUS 0x04 irq[0] W1C (hw sets at count==10);
/// COUNT 0x08 RO counter while enabled;
/// SCRATCH 0x0c RW 32-bit; ID 0x10 RO constant.
#[cl_component]
pub struct RegPeripheralCL {
    #[pending]
    pub req: Pending<DemoBusReq>,
    #[state(default = false)]
    pub enable: bool,
    #[state(default = 0)]
    pub mode: u64,
    #[state(default = false)]
    pub busy: bool,
    #[state(default = false)]
    pub irq: bool,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = 0)]
    pub scratch: u64,
}

impl RegPeripheralCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }

    pub fn peek(&self, addr: u64) -> u64 {
        match addr {
            0x00 => (self.enable as u64) | (self.mode << 1) | ((self.busy as u64) << 3),
            0x04 => self.irq as u64,
            0x08 => self.count,
            0x0c => self.scratch,
            0x10 => RAL_ID_VALUE,
            _ => 0,
        }
    }
}

#[cl_impl]
impl RegPeripheralCL {
    #[callee]
    pub fn bus(&mut self, req: DemoBusReq) -> u64 {
        let rsp = if req.write {
            0
        } else {
            match req.addr {
                0x00 => (self.enable as u64) | (self.mode << 1) | ((self.busy as u64) << 3),
                0x04 => self.irq as u64,
                0x08 => self.count,
                0x0c => self.scratch,
                0x10 => RAL_ID_VALUE,
                _ => 0,
            }
        };
        self.req.set(req);
        rsp
    }

    #[commit]
    pub fn up_regs(&mut self) {
        if self.req.valid() {
            let req = self.req.consume();
            if req.write {
                match req.addr {
                    0x00 => {
                        self.enable = req.data & 1 != 0;
                        self.mode = (req.data >> 1) & 0x3;
                    }
                    0x04 => {
                        if req.data & 1 != 0 {
                            self.irq = false;
                        }
                    }
                    0x0c => self.scratch = req.data & 0xffff_ffff,
                    _ => {}
                }
            }
        }
        if self.enable {
            self.count += 1;
            if self.count == 10 {
                self.irq = true;
            }
        }
        self.busy = self.enable;
    }
}

pub fn demo_reg_block() -> RegBlock {
    RegBlock::new("demo", 0)
        .reg(Register::new(
            "CTRL",
            0x00,
            vec![
                Field::new("enable", 0, 1, Access::Rw, 0),
                Field::new("mode", 1, 2, Access::Rw, 0),
                Field::new("busy", 3, 1, Access::Ro, 0),
            ],
        ))
        .reg(Register::new(
            "STATUS",
            0x04,
            vec![Field::new("irq", 0, 1, Access::W1c, 0).no_check()],
        ))
        .reg(Register::new(
            "COUNT",
            0x08,
            vec![Field::new("count", 0, 32, Access::Ro, 0)],
        ))
        .reg(Register::new(
            "SCRATCH",
            0x0c,
            vec![Field::new("data", 0, 32, Access::Rw, 0)],
        ))
        .reg(Register::new(
            "ID",
            0x10,
            vec![Field::new("id", 0, 32, Access::Ro, RAL_ID_VALUE)],
        ))
}

struct RalEnv {
    ext: ExternalId,
    bus: Caller<DemoBusReq, u64>,
    tap: Option<ratchet::TapReceiver<DemoBusReq, u64>>,
    block: Rc<RefCell<RegBlock>>,
    dut: ratchet::CompHandle<RegPeripheralCL>,
}

impl Component for RalEnv {
    fn run(&mut self, ctx: &Ctx) {
        let seqr = Sequencer::<BusAccess, BusRsp>::new("bus_seqr");
        let observed = AnalysisPort::<(BusAccess, BusRsp)>::new();
        let predictor = Rc::new(RefCell::new(RalPredictor::new(self.block.clone())));
        RalPredictor::attach(&predictor, ctx, &observed);

        // Driver: sequencer -> bus interface, one access/cycle.
        let port = seqr.port();
        let bus = self.bus.clone();
        let ctx_d = ctx.clone();
        ctx.clone()
            .spawn_interface("bus_driver", self.ext, async move {
                loop {
                    let item = port.get_next_item().await;
                    let req = DemoBusReq {
                        addr: item.req.addr,
                        write: item.req.write,
                        data: item.req.data,
                    };
                    while !bus.rdy() {
                        ctx_d.next_cycle().await;
                    }
                    let data = bus.call(req);
                    port.item_done(item.id, BusRsp::ok(data));
                    ctx_d.next_cycle().await;
                }
            });

        // Monitor: tap -> analysis -> predictor.
        if let Some(tap) = self.tap.take() {
            let observed = observed.clone();
            ctx.clone().spawn("bus_monitor", async move {
                loop {
                    let ev = tap.recv().await;
                    observed.write(&(
                        BusAccess {
                            addr: ev.args.addr,
                            write: ev.args.write,
                            data: ev.args.data,
                            byte_en: 0xff,
                        },
                        BusRsp::ok(ev.ret),
                    ));
                }
            });
        }

        let block = self.block.clone();
        ctx.start_sequence(
            "ral_demo",
            seq_fn(
                move |mut seq: crate::tlm::SeqCtx<BusAccess, BusRsp>| async move {
                    let ctx = seq.ctx.clone();
                    // Reset values.
                    ResetCheckSeq {
                        block: block.clone(),
                        adapter: IdentityAdapter,
                    }
                    .body_boxed(seq.fork_ctx("reset_check"))
                    .await;
                    // Enable + mode via desired/update.
                    block
                        .borrow_mut()
                        .find_mut("CTRL")
                        .expect("CTRL")
                        .0
                        .set_field("enable", 1);
                    block
                        .borrow_mut()
                        .find_mut("CTRL")
                        .expect("CTRL")
                        .0
                        .set_field("mode", 2);
                    UpdateSeq {
                        block: block.clone(),
                        adapter: IdentityAdapter,
                    }
                    .body_boxed(seq.fork_ctx("update_ctrl"))
                    .await;
                    // Let COUNT run past the irq threshold.
                    ctx.wait_cycles(16).await;
                    // Read STATUS (irq hw-set, no_check), then W1C clear.
                    for (write, data) in [(false, 0), (true, 1), (false, 0)] {
                        let id = seq.finish_item(BusAccess {
                            addr: 0x04,
                            write,
                            data,
                            byte_en: 0xff,
                        });
                        let rsp = seq.get_response(id).await;
                        if !write && data == 0 {
                            ctx.info(format!("STATUS read {:#x}", rsp.data));
                        }
                    }
                    // Bit-bash RW fields, randomize + update, mirror check.
                    BitBashSeq {
                        block: block.clone(),
                        adapter: IdentityAdapter,
                    }
                    .body_boxed(seq.fork_ctx("bit_bash"))
                    .await;
                    block.borrow_mut().randomize_desired(&mut seq.rng);
                    // Keep COUNT stopped for the final checks.
                    block
                        .borrow_mut()
                        .find_mut("CTRL")
                        .expect("CTRL")
                        .0
                        .set_field("enable", 0);
                    UpdateSeq {
                        block: block.clone(),
                        adapter: IdentityAdapter,
                    }
                    .body_boxed(seq.fork_ctx("update_rand"))
                    .await;
                    ctx.wait_cycles(3).await;
                    MirrorCheckSeq {
                        block: block.clone(),
                        adapter: IdentityAdapter,
                    }
                    .body_boxed(seq.fork_ctx("mirror_check"))
                    .await;
                },
            ),
            seqr,
        );
    }

    fn check(&mut self, ctx: &Ctx) {
        // Backdoor: mirrored vs hardware peek (COUNT stopped).
        let dut = self.dut.clone();
        let errors = self
            .block
            .borrow()
            .check_backdoor(ctx, &mut |addr| dut.borrow().peek(addr));
        if errors == 0 {
            ctx.info("ral backdoor check clean".to_string());
        }
    }
}

pub fn run_ral_example(seed: u64) -> TestResult {
    let mut sim = Sim::new();
    let dut = sim.add_named("peripheral", RegPeripheralCL::construct());
    let mut bus = Caller::unbound();
    bind(&mut bus, &dut, RegPeripheralCL::bus_ref());
    let ext = sim.declare_external(&bus);
    let tap = sim.tap(&bus, "bus");
    sim.elaborate().expect("elaborate");
    run_test(
        "ral_demo",
        &mut sim,
        RalEnv {
            ext,
            bus,
            tap: Some(tap),
            block: Rc::new(RefCell::new(demo_reg_block())),
            dut,
        },
        RunConfig {
            seed,
            drain_cycles: 5,
            ..Default::default()
        },
    )
}
