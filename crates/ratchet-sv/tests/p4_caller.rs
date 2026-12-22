//! SV P4 stream B: per-instance caller port groups for repeated
//! textual caller sites.
//!
//! A textual `call`/`try_call`/`rdy` site evaluated more than
//! once per cycle through statically bounded repetition — a
//! bounded loop unroll, a helper (plain method) inline instance,
//! or a callee family/site instance — gets one port group per
//! instance, chained in program order inside the bound callee,
//! instead of one shared group plus a `caller_exclusive`
//! assertion. Hierarchy sizing derives the callee's
//! `method_sites` from the caller component's expanded instance
//! count (fixpoint when a caller's own callee sites expand its
//! caller instances).
//!
//! Designs:
//! - `DrainTop`: `Drainer` dequeues up to 2 values per cycle
//!   (data-dependent count within the bound) through one textual
//!   `deq` site in a bounded loop, forwarding each through one
//!   textual `send` site into a batch sink with periodic
//!   backpressure. (Helper-instance repetition is covered
//!   emission-only: the CL macro layer bans caller access from
//!   plain helpers, so that form reaches the emitter only from
//!   source text.)
//! - `FixTop`: `LoopSrc` sends up to 2 values per cycle through
//!   one textual site into `MidStage::recv`; `MidStage` forwards
//!   through one textual `out` site in a batch-drain loop, so
//!   both hops size their callee from expanded instance counts.
//!
//! This file is both compiled for the CL side and passed as
//! source text to the emitter (`include_str!` of itself), so
//! both sides lower the identical definitions. Tool discovery
//! and SKIP semantics match `equivalence.rs`:
//! `RATCHET_SV_REQUIRE_TOOLS=1` makes absent tools a failure.

use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, PendingBatch, Sim};
use ratchet_sv::{emit, emit_design, DesignConfig, EmitConfig, EmittedDesign, PortKind, SourceFile};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

const SRC: &str = include_str!("p4_caller.rs");

fn sources() -> Vec<SourceFile> {
    vec![SourceFile::new("p4_caller.rs", SRC)]
}

// ------------------------- fixture components -------------------------

/// Four-deep queue whose `deq` may fire twice in one cycle:
/// pops accumulate in a batch (the stdlib queues' single
/// `pop_req` slot prevents double-deq by derived rdy), and the
/// second `deq` returns the next head entry. `enq`'s guard is
/// occupancy-only, so the external enq part and the drainer
/// schedule without a combinational cycle.
#[cl_component(synth)]
pub struct MiniQueue {
    #[state(uninit)]
    pub data: [ratchet::Poison<u64>; 4],
    #[state(default = 0)]
    pub head: u32,
    #[state(default = 0)]
    pub tail: u32,
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub push_batch: PendingBatch<u64, 1>,
    #[pending(vis = bypass)]
    pub pop_batch: PendingBatch<u64, 2>,
}

impl MiniQueue {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl MiniQueue {
    #[callee(rdy = self.count < 4, vis = bypass)]
    pub fn enq(&mut self, v: u64) {
        self.push_batch.push(v);
    }

    #[callee(rdy = self.count > self.pop_batch.len() as u32, vis = bypass)]
    pub fn deq(&mut self) -> u64 {
        let idx = (self.head + self.pop_batch.len() as u32) % 4;
        self.pop_batch.push(0);
        self.data[idx as usize].get()
    }

    #[commit]
    pub fn apply(&mut self) {
        let mut pops = 0u32;
        for _v in self.pop_batch.drain() {
            pops += 1;
        }
        self.head = (self.head + pops) % 4;
        self.count -= pops;
        for v in self.push_batch.drain() {
            self.data[self.tail as usize].set(v);
            self.tail = (self.tail + 1) % 4;
            self.count += 1;
        }
    }
}

/// Batch sink accepting up to 2 values per cycle; drains (and
/// accumulates count/sum) every fourth COMMIT, so backpressure
/// periodically blocks the drainer (queue accumulates) and then
/// releases it to burst 2 dequeues in one cycle.
#[cl_component(synth)]
pub struct SinkBatch {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = 0)]
    pub sum: u64,
    #[state(default = 0)]
    pub phase: u32,
}

impl SinkBatch {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SinkBatch {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[commit]
    pub fn apply(&mut self) {
        self.phase += 1;
        if self.phase % 4 == 0 {
            for v in self.batch.drain() {
                self.count += 1;
                self.sum = self.sum.wrapping_add(v);
            }
        }
    }
}

/// Dequeues and forwards up to 2 values per cycle. The `deq`
/// and `send` textual sites sit in the bounded loop body: each
/// site is evaluated 0, 1, or 2 times per cycle depending on
/// queue occupancy and sink readiness.
#[cl_component(synth)]
pub struct Drainer {
    #[state(default = 0)]
    pub drained: u64,
    #[next]
    pub drained_next: Next<u64>,
    #[caller]
    pub deq: Caller<(), u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl Drainer {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Drainer {
    #[once]
    pub fn up(&mut self) {
        let mut n = 0u32;
        let mut moved = 0u64;
        while n < 2 {
            if self.deq.rdy() && self.send.rdy() {
                let v = self.deq.call(());
                let _ = self.send.try_call(v);
                moved += 1;
            } else {
                break;
            }
            n += 1;
        }
        if moved > 0 {
            self.drained_next.set(self.drained + moved);
        }
    }
}

#[cl_component(synth)]
pub struct DrainTop {
    #[caller]
    pub enq: Caller<u64, ()>,
    pub queue: CompHandle<MiniQueue>,
    pub drainer: CompHandle<Drainer>,
    pub sink: CompHandle<SinkBatch>,
}

impl DrainTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<DrainTop> {
        let queue = sim.add_named("queue", MiniQueue::construct());
        let drainer = sim.add_named("drainer", Drainer::construct());
        let sink = sim.add_named("sink", SinkBatch::construct());
        bind(&mut drainer.borrow_mut().deq, &queue, MiniQueue::deq_ref());
        bind(&mut drainer.borrow_mut().send, &sink, SinkBatch::recv_ref());
        let top = sim.add_named(
            "top",
            DrainTop::cl_new(queue.clone(), drainer.clone(), sink.clone()),
        );
        bind(&mut top.borrow_mut().enq, &queue, MiniQueue::enq_ref());
        top
    }
}

#[cl_impl]
impl DrainTop {}

/// Sends the loaded value and value+1 in one cycle through one
/// textual `send` site in a bounded loop (data-dependent: only
/// when loaded and the downstream is ready).
#[cl_component(synth)]
pub struct LoopSrc {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl LoopSrc {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LoopSrc {
    #[callee(vis = bypass)]
    pub fn load(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn up(&mut self) {
        let mut n = 0u32;
        let mut sent = 0u32;
        while n < 2 {
            if self.req.valid() && self.send.rdy() {
                self.send.call(self.req.peek() + n as u64);
                sent += 1;
            } else {
                break;
            }
            n += 1;
        }
        if sent > 0 {
            self.req.consume();
        }
    }
}

/// Buffers received values in a batch and forwards them from
/// `#[once]` through one textual `out` site in the drain loop
/// (two instances). `recv` gains two sites from `LoopSrc`'s
/// repeated instance; the sink gains two sites from the
/// forwarding instances. (Caller sites in a callee body or
/// guard are CL-illegal — callee bodies make no interface
/// calls and guards range over own storage — so callee-site
/// repetition of a caller site, and the hierarchy sizing
/// fixpoint it needs, are covered emission-only from source
/// text below.)
#[cl_component(synth)]
pub struct MidStage {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
    #[caller]
    pub out: Caller<u64, ()>,
}

impl MidStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl MidStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn fwd(&mut self) {
        for v in self.batch.drain() {
            let _ = self.out.try_call(v + 1);
        }
    }
}

#[cl_component(synth)]
pub struct FixTop {
    #[caller]
    pub load: Caller<u64, ()>,
    pub src: CompHandle<LoopSrc>,
    pub mid: CompHandle<MidStage>,
    pub sink: CompHandle<SinkBatch>,
}

impl FixTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<FixTop> {
        let src = sim.add_named("src", LoopSrc::construct());
        let mid = sim.add_named("mid", MidStage::construct());
        let sink = sim.add_named("sink", SinkBatch::construct());
        bind(&mut src.borrow_mut().send, &mid, MidStage::recv_ref());
        bind(&mut mid.borrow_mut().out, &sink, SinkBatch::recv_ref());
        let top = sim.add_named(
            "top",
            FixTop::cl_new(src.clone(), mid.clone(), sink.clone()),
        );
        bind(&mut top.borrow_mut().load, &src, LoopSrc::load_ref());
        top
    }
}

#[cl_impl]
impl FixTop {}

// ------------------------- harness -------------------------

type Obs = BTreeMap<String, String>;
type Stim = Vec<BTreeMap<String, String>>;
type Probe = (String, String, u32);

fn norm_hex(s: &str) -> String {
    let t = s.trim().to_lowercase();
    let t = t.trim_start_matches('0');
    if t.is_empty() {
        "0".to_string()
    } else {
        t.to_string()
    }
}

fn hx(v: u128) -> String {
    format!("{v:x}")
}

fn obs_put(obs: &mut Obs, name: &str, v: u128) {
    obs.insert(name.to_string(), hx(v));
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn bit(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

fn find_tool(env_var: &str, prog: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        eprintln!("SKIP: {env_var}={} does not exist", p.display());
        return None;
    }
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        let cand = dir.join(prog);
        if cand.exists() {
            return Some(cand);
        }
    }
    None
}

fn require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

fn gen_tb(design: &EmittedDesign, stim: &Stim, probes: &[Probe]) -> String {
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk;\n    logic rst;\n");
    for g in &design.ports {
        let p = &g.prefix;
        if !g.rdy_only {
            tb.push_str(&format!("    logic {p}_valid;\n"));
        }
        tb.push_str(&format!("    logic {p}_ready;\n"));
        if g.arg_width > 0 && !g.rdy_only {
            tb.push_str(&format!("    logic [{}:0] {p}_arg;\n", g.arg_width - 1));
        }
        if g.ret_width > 0 && !g.rdy_only {
            tb.push_str(&format!("    logic [{}:0] {p}_ret;\n", g.ret_width - 1));
        }
    }
    for (i, (_, expr, w)) in probes.iter().enumerate() {
        if *w > 1 {
            tb.push_str(&format!("    logic [{}:0] probe_{i};\n", w - 1));
        } else {
            tb.push_str(&format!("    logic probe_{i};\n"));
        }
        tb.push_str(&format!("    assign probe_{i} = {expr};\n"));
    }
    tb.push_str(&format!(
        "    {} dut (\n        .clk(clk),\n        .rst(rst)",
        design.top_module
    ));
    for g in &design.ports {
        let p = &g.prefix;
        if !g.rdy_only {
            tb.push_str(&format!(",\n        .{p}_valid({p}_valid)"));
        }
        tb.push_str(&format!(",\n        .{p}_ready({p}_ready)"));
        if g.arg_width > 0 && !g.rdy_only {
            tb.push_str(&format!(",\n        .{p}_arg({p}_arg)"));
        }
        if g.ret_width > 0 && !g.rdy_only {
            tb.push_str(&format!(",\n        .{p}_ret({p}_ret)"));
        }
    }
    tb.push_str("\n    );\n");
    let mut disp: Vec<(String, String)> = Vec::new();
    for g in &design.ports {
        let p = &g.prefix;
        disp.push((format!("{p}_ready"), format!("{p}_ready")));
        if g.ret_width > 0 && !g.rdy_only {
            disp.push((format!("{p}_ret"), format!("{p}_ret")));
        }
        if g.kind == PortKind::Caller && !g.rdy_only {
            disp.push((format!("{p}_valid"), format!("{p}_valid")));
            if g.arg_width > 0 {
                disp.push((format!("{p}_arg"), format!("{p}_arg")));
            }
        }
    }
    for (i, (key, _, _)) in probes.iter().enumerate() {
        disp.push((key.clone(), format!("probe_{i}")));
    }
    let fmt = disp
        .iter()
        .map(|(k, _)| format!("{k}=%h"))
        .collect::<Vec<_>>()
        .join(" ");
    let args = disp
        .iter()
        .map(|(_, v)| v.clone())
        .collect::<Vec<_>>()
        .join(", ");
    let mut inputs: Vec<(String, u32)> = Vec::new();
    for g in &design.ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                inputs.push((format!("{p}_valid"), 1));
                if g.arg_width > 0 {
                    inputs.push((format!("{p}_arg"), g.arg_width));
                }
            }
            PortKind::Caller => {
                inputs.push((format!("{p}_ready"), 1));
                if !g.rdy_only && g.ret_width > 0 {
                    inputs.push((format!("{p}_ret"), g.ret_width));
                }
            }
        }
    }
    tb.push_str("    initial begin\n");
    tb.push_str("        clk = 1'b0;\n        rst = 1'b1;\n");
    for (name, _) in &inputs {
        tb.push_str(&format!("        {name} = '0;\n"));
    }
    // Edge-aligned reset (D9b): rst through the first posedge.
    tb.push_str("        #5 clk = 1'b1;\n        #5 clk = 1'b0;\n        rst = 1'b0;\n");
    for (cycle, cyc_stim) in stim.iter().enumerate() {
        for (name, w) in &inputs {
            let v = cyc_stim.get(name).map(|s| s.as_str()).unwrap_or("0");
            tb.push_str(&format!("        {name} = {w}'h{v};\n"));
        }
        tb.push_str(&format!("        #4 $display(\"CYC {cycle} {fmt}\", {args});\n"));
        tb.push_str("        #1 clk = 1'b1;\n        #5 clk = 1'b0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    tb
}

fn parse_obs(stdout: &str) -> Vec<Obs> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("CYC ") {
            let mut obs = Obs::new();
            for tok in rest.split_whitespace().skip(1) {
                if let Some((k, v)) = tok.split_once('=') {
                    obs.insert(k.to_string(), norm_hex(v));
                }
            }
            out.push(obs);
        }
    }
    out
}

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-sv-p4caller-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_verilator(name: &str, design: &EmittedDesign, stim: &Stim, probes: &[Probe]) -> Option<Vec<Obs>> {
    let verilator = match find_tool("RATCHET_SV_VERILATOR", "verilator") {
        Some(v) => v,
        None => {
            eprintln!("SKIP {name}: Verilator not found; SV equivalence not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator absent");
            return None;
        }
    };
    let dir = work_dir(name);
    std::fs::write(dir.join("dut.sv"), &design.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(design, stim, probes)).unwrap();
    let mut cmd = Command::new(&verilator);
    cmd.current_dir(&dir).args([
        "--binary",
        "--timing",
        "-DRATCHET_SV_ASSERT",
        "--top-module",
        "tb",
        "-Mdir",
        "obj",
        "dut.sv",
        "tb.sv",
    ]);
    if let Ok(root) = std::env::var("VERILATOR_ROOT") {
        cmd.env("VERILATOR_ROOT", root);
    }
    let out = cmd.output().expect("run verilator");
    assert!(
        out.status.success(),
        "{name}: verilator failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(dir.join("obj/Vtb"))
        .current_dir(&dir)
        .output()
        .expect("run verilated tb");
    assert!(
        run.status.success(),
        "{name}: verilated tb failed (assertion?):\n{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let obs = parse_obs(&String::from_utf8_lossy(&run.stdout));
    assert_eq!(obs.len(), stim.len(), "{name}: SV cycle count");
    Some(obs)
}

fn run_icarus(name: &str, design: &EmittedDesign, stim: &Stim, probes: &[Probe]) -> Option<Vec<Obs>> {
    let iverilog = match find_tool("RATCHET_SV_IVERILOG", "iverilog") {
        Some(v) => v,
        None => {
            eprintln!("SKIP {name}: Icarus not found; secondary check not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Icarus absent");
            return None;
        }
    };
    let dir = work_dir(&format!("{name}-icarus"));
    std::fs::write(dir.join("dut.sv"), &design.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(design, stim, probes)).unwrap();
    let out = Command::new(&iverilog)
        .current_dir(&dir)
        .args(["-g2012", "-DRATCHET_SV_ASSERT", "-o", "tb.vvp", "-s", "tb", "dut.sv", "tb.sv"])
        .output()
        .expect("run iverilog");
    assert!(
        out.status.success(),
        "{name}: icarus failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let vvp = iverilog.with_file_name("vvp");
    let run = Command::new(&vvp)
        .current_dir(&dir)
        .arg("tb.vvp")
        .output()
        .expect("run vvp");
    assert!(
        run.status.success(),
        "{name}: vvp failed (assertion?):\n{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let obs = parse_obs(&String::from_utf8_lossy(&run.stdout));
    assert_eq!(obs.len(), stim.len(), "{name}: Icarus cycle count");
    Some(obs)
}

fn compare(name: &str, cl: &[Obs], sv: &[Obs]) {
    assert_eq!(cl.len(), sv.len(), "{name}: cycle count CL vs SV");
    for (cycle, (c, s)) in cl.iter().zip(sv.iter()).enumerate() {
        for (k, v) in c {
            match s.get(k) {
                Some(sv_v) if norm_hex(sv_v) == norm_hex(v) => {}
                Some(sv_v) => panic!(
                    "{name}: divergence cycle {cycle} signal {k}: CL={} SV={}",
                    norm_hex(v),
                    norm_hex(sv_v)
                ),
                None => panic!("{name}: divergence cycle {cycle} signal {k}: CL={v} SV=<missing>"),
            }
        }
    }
}

fn check_design(
    name: &str,
    cfg: &DesignConfig,
    stim: &Stim,
    probes: &[Probe],
    cl: &[Obs],
    seed: u64,
) -> EmittedDesign {
    let design = emit_design(&sources(), cfg)
        .unwrap_or_else(|e| panic!("{name}: design emission failed: {e}"));
    let mut verilator_status = "skip";
    if let Some(obs) = run_verilator(name, &design, stim, probes) {
        compare(name, cl, &obs);
        verilator_status = "ok";
    }
    let mut icarus_status = "skip";
    if let Some(obs) = run_icarus(name, &design, stim, probes) {
        compare(&format!("{name} (icarus)"), cl, &obs);
        icarus_status = "ok";
    }
    eprintln!(
        "p4-caller {name}: {} cycles seed={seed:#x} verilator={verilator_status} icarus={icarus_status} modules={:?} shapes={}",
        stim.len(),
        design.modules,
        design.shapes.len()
    );
    design
}

fn stim_cycle(pairs: &[(&str, u128)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(k, v)| (k.to_string(), hx(*v))).collect()
}

// ------------------------- tests -------------------------

#[test]
fn p4_drainer_per_instance_groups() {
    // Standalone emission: rdy+call deq sites and rdy+try_call
    // send sites, each repeated by the loop unroll, expand to
    // four instances per field in program order.
    let emitted = emit(&sources(), &EmitConfig::new("Drainer")).expect("Drainer emission");
    assert!(emitted.shapes.contains("caller-site-repeated"));
    assert!(!emitted.sv.contains("caller_exclusive"));
    let caller: Vec<(&str, bool)> = emitted
        .ports
        .iter()
        .filter(|g| g.kind == PortKind::Caller)
        .map(|g| (g.prefix.as_str(), g.rdy_only))
        .collect();
    assert_eq!(
        caller,
        [
            ("deq_s0", true),
            ("send_s0", true),
            ("deq_s1", false),
            ("send_s1", false),
            ("deq_s2", true),
            ("send_s2", true),
            ("deq_s3", false),
            ("send_s3", false),
        ]
    );
}

#[test]
fn p4_midstage_callee_site_expansion() {
    // Two forwarding instances from the batch drain; recv site
    // count does not expand them (no caller site in the callee
    // body/guard — CL-illegal forms, covered emission-only).
    let one = emit(&sources(), &EmitConfig::new("MidStage")).expect("MidStage emission");
    let prefixes: Vec<&str> = one
        .ports
        .iter()
        .filter(|g| g.kind == PortKind::Caller)
        .map(|g| g.prefix.as_str())
        .collect();
    assert_eq!(prefixes, ["out_s0", "out_s1"]);
    let two = emit(
        &sources(),
        &EmitConfig::new("MidStage").method_sites("recv", 2),
    )
    .expect("MidStage x2 emission");
    assert!(two.shapes.contains("caller-site-repeated"));
    assert!(!two.sv.contains("caller_exclusive"));
    let prefixes: Vec<&str> = two
        .ports
        .iter()
        .filter(|g| g.kind == PortKind::Caller)
        .map(|g| g.prefix.as_str())
        .collect();
    assert_eq!(prefixes, ["out_s0", "out_s1"]);
}

#[test]
fn p4_caller_array_repeated_instances() {
    // Dynamic-index caller-array site in a bounded loop: one
    // group per (instance, element), no exclusivity assertion.
    let src = vec![SourceFile::new(
        "arr.rs",
        r#"
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(synth)]
pub struct ArrStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: [Caller<u64, ()>; 2],
}
impl ArrStage { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl ArrStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let base = self.req.peek();
            let mut i = 0u32;
            while i < 2 {
                let _ = self.send[(i % 2) as usize].try_call(base + i as u64);
                i += 1;
            }
            self.req.consume();
        }
    }
}
"#,
    )];
    let emitted = emit(&src, &EmitConfig::new("ArrStage")).expect("ArrStage emission");
    assert!(emitted.shapes.contains("caller-site-repeated"));
    assert!(!emitted.sv.contains("caller_exclusive"));
    let prefixes: Vec<&str> = emitted
        .ports
        .iter()
        .filter(|g| g.kind == PortKind::Caller)
        .map(|g| g.prefix.as_str())
        .collect();
    assert_eq!(prefixes, ["send_0_s0", "send_1_s0", "send_0_s1", "send_1_s1"]);
}

#[test]
fn p4_helper_instance_emission() {
    // Plain-helper instance repetition (source-text only; the CL
    // macro layer bans caller access from plain helpers): one
    // textual send site in a helper called twice expands to two
    // instance groups.
    let src = vec![SourceFile::new(
        "help.rs",
        r#"
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(synth)]
pub struct HelpStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}
impl HelpStage { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl HelpStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    pub fn forward(&mut self, v: u64) -> bool {
        self.send.try_call(v).is_some()
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.peek();
            let a = self.forward(v);
            let b = self.forward(v + 1);
            if a || b {
                self.req.consume();
            }
        }
    }
}
"#,
    )];
    let emitted = emit(&src, &EmitConfig::new("HelpStage")).expect("HelpStage emission");
    assert!(emitted.shapes.contains("caller-site-repeated"));
    assert!(!emitted.sv.contains("caller_exclusive"));
    let prefixes: Vec<&str> = emitted
        .ports
        .iter()
        .filter(|g| g.kind == PortKind::Caller)
        .map(|g| g.prefix.as_str())
        .collect();
    assert_eq!(prefixes, ["send_s0", "send_s1"]);
}

#[test]
fn p4_hierarchy_fixpoint_emission() {
    // Source-text design where a caller site sits in a callee
    // guard (CL-illegal, emitter-supported): Mid's guard rdy
    // site repeats per recv site, and recv sites come from
    // Src's repeated loop instance, so the sink count (2 guard
    // instances + 2 forwarding instances) is only reached by
    // iterating hierarchy sizing to a fixpoint.
    let src = vec![SourceFile::new(
        "fix.rs",
        r#"
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Pending, PendingBatch, Sim};
#[cl_component(synth)]
pub struct Src {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}
impl Src { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Src {
    #[callee(vis = bypass)]
    pub fn load(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        let mut n = 0u32;
        while n < 2 {
            if self.req.valid() && self.send.rdy() {
                self.send.call(self.req.peek() + n as u64);
            } else {
                break;
            }
            n += 1;
        }
        if self.req.valid() {
            self.req.consume();
        }
    }
}
#[cl_component(synth)]
pub struct Mid {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
    #[caller]
    pub out: Caller<u64, ()>,
}
impl Mid { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Mid {
    #[callee(rdy = self.out.rdy(), vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.batch.push(v); }
    #[once]
    pub fn fwd(&mut self) {
        for v in self.batch.drain() {
            let _ = self.out.try_call(v + 1);
        }
    }
}
#[cl_component(synth)]
pub struct Sink {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}
impl Sink { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Sink {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.batch.push(v); }
    #[commit]
    pub fn apply(&mut self) {
        for _v in self.batch.drain() {}
    }
}
#[cl_component(synth)]
pub struct Top {
    #[caller]
    pub load: Caller<u64, ()>,
    pub src: CompHandle<Src>,
    pub mid: CompHandle<Mid>,
    pub sink: CompHandle<Sink>,
}
impl Top {
    pub fn construct(sim: &mut Sim) -> CompHandle<Top> {
        let src = sim.add_named("src", Src::construct());
        let mid = sim.add_named("mid", Mid::construct());
        let sink = sim.add_named("sink", Sink::construct());
        bind(&mut src.borrow_mut().send, &mid, Mid::recv_ref());
        bind(&mut mid.borrow_mut().out, &sink, Sink::recv_ref());
        let top = sim.add_named("top", Top::cl_new(src.clone(), mid.clone(), sink.clone()));
        bind(&mut top.borrow_mut().load, &src, Src::load_ref());
        top
    }
}
#[cl_impl]
impl Top {}
"#,
    )];
    let design = emit_design(&src, &DesignConfig::new("Top")).expect("fixpoint design emission");
    assert!(design.shapes.contains("caller-site-repeated"));
    assert!(!design.sv.contains("caller_exclusive"));
    assert!(
        design.sv.contains("recv_s3_valid"),
        "sink not sized to fixpoint count:\n{}",
        design.sv
    );
}

#[test]
fn p4_drain_top_equivalence() {
    let seed = 0xD2A1_0001;
    let mut rng = Rng::new(seed);
    let cycles = 220;
    let mut stim = Vec::new();
    let mut arg = 0u128;
    for c in 0..cycles {
        // Directed head: enqueue continuously so the queue
        // accumulates under sink backpressure, then idle so the
        // drainer must burst 2 dequeues in one cycle when the
        // sink drains; then randomized.
        let valid = if c < 10 {
            true
        } else if c < 16 {
            false
        } else {
            rng.bit(65)
        };
        if valid {
            arg += 1;
        }
        stim.push(stim_cycle(&[
            ("enq_valid", valid as u128),
            ("enq_arg", arg * 3 + 1),
        ]));
    }
    let mut sim = Sim::new();
    let top = DrainTop::construct(&mut sim);
    let enq = top.borrow().enq.clone();
    let enq_id = sim.declare_external(&enq);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["enq_valid"] == "1";
        let value: u64 = u128::from_str_radix(&cyc["enq_arg"], 16).unwrap() as u64;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let enq2 = enq.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "enq_ready", enq2.rdy() as u128);
            if valid {
                let _ = enq2.try_call(value);
            }
        };
        sim.tick_parts(&mut [(enq_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "sink_count_q", top.borrow().sink.borrow().count as u128);
        obs_put(&mut o, "sink_sum_q", top.borrow().sink.borrow().sum as u128);
        obs_put(
            &mut o,
            "drainer_drained_q",
            top.borrow().drainer.borrow().drained as u128,
        );
        cl.push(o);
    }
    // The directed head must actually move 2 values in one
    // cycle at some point (drained jumps by 2), or the fixture
    // does not exercise the repeated instance.
    let drained: Vec<u128> = cl
        .iter()
        .map(|o| u128::from_str_radix(&o["drainer_drained_q"], 16).unwrap())
        .collect();
    assert!(
        drained.windows(2).any(|w| w[1] - w[0] == 2),
        "no cycle drained 2 values: {drained:?}"
    );
    let probes = vec![
        ("sink_count_q".into(), "dut.sink.count_q".into(), 64),
        ("sink_sum_q".into(), "dut.sink.sum_q".into(), 64),
        ("drainer_drained_q".into(), "dut.drainer.drained_q".into(), 64),
    ];
    let design = check_design(
        "drain_top",
        &DesignConfig::new("DrainTop"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert!(design.shapes.contains("caller-site-repeated"));
    assert!(!design.sv.contains("caller_exclusive"));
}

#[test]
fn p4_fix_top_equivalence() {
    let seed = 0xF17_0002;
    let mut rng = Rng::new(seed);
    let cycles = 220;
    let mut stim = Vec::new();
    let mut arg = 100u128;
    for c in 0..cycles {
        let valid = if c < 3 { c == 0 } else { rng.bit(55) };
        if valid {
            arg += 7;
        }
        stim.push(stim_cycle(&[
            ("load_valid", valid as u128),
            ("load_arg", arg),
        ]));
    }
    let mut sim = Sim::new();
    let top = FixTop::construct(&mut sim);
    let load = top.borrow().load.clone();
    let load_id = sim.declare_external(&load);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["load_valid"] == "1";
        let value: u64 = u128::from_str_radix(&cyc["load_arg"], 16).unwrap() as u64;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let load2 = load.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "load_ready", load2.rdy() as u128);
            if valid {
                let _ = load2.try_call(value);
            }
        };
        sim.tick_parts(&mut [(load_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "sink_count_q", top.borrow().sink.borrow().count as u128);
        obs_put(&mut o, "sink_sum_q", top.borrow().sink.borrow().sum as u128);
        cl.push(o);
    }
    let probes = vec![
        ("sink_count_q".into(), "dut.sink.count_q".into(), 64),
        ("sink_sum_q".into(), "dut.sink.sum_q".into(), 64),
    ];
    let design = check_design(
        "fix_top",
        &DesignConfig::new("FixTop"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert!(design.shapes.contains("caller-site-repeated"));
    assert!(!design.sv.contains("caller_exclusive"));
    // Expanded sizing evidence: the sink module is specialized
    // with two recv sites (the two forwarding instances).
    assert!(
        design.sv.contains("recv_s1_valid"),
        "sink not sized for expanded instances"
    );
}
