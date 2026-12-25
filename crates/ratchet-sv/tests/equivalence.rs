//! CL-vs-SV equivalence harness (SV P1 gate).
//!
//! The same stimulus drives the CL model (through external caller
//! handles and sink/source components) and the generated
//! SystemVerilog (through a generated testbench under Verilator,
//! with Icarus as a secondary check). Every cycle compares, where
//! the CL side can observe them:
//!
//! - callee `ready` (via `rdy()`) and return value on fire,
//! - caller fired transfers (valid+ready arg) and valid when the
//!   downstream ready is high (under backpressure the CL interface
//!   cannot observe the attempt; the held value is covered by the
//!   internal probes and by the eventual fired arg),
//! - selected internal registers / slot versions via hierarchical
//!   probes (`<field>_q`, `<slot>_valid_v`, ...), sampled at the
//!   end of the SV cycle, which is the CL state after that tick's
//!   ONCE (state fields) and the post-ONCE slot version.
//!
//! Reset alignment (D9(b) edge-aligned): the SV testbench holds
//! `rst` through the first posedge and releases it before cycle 0.
//! CL runs COMMIT before the first ONCE, so the SV reset values
//! are the commit transform of the construct defaults (reset-phase
//! comb), not the defaults themselves. CL tick N is SV cycle N.
//!
//! Tool discovery: `RATCHET_SV_VERILATOR` / `VERILATOR_ROOT` /
//! `PATH` for Verilator, `RATCHET_SV_IVERILOG` / `PATH` for
//! Icarus. When a tool is absent the check prints an explicit
//! SKIP line (never a silent pass) and the emission-only tests
//! still run. Set `RATCHET_SV_REQUIRE_TOOLS=1` to make absence a
//! failure (CI with tools installed).

use ratchet::{bind, cl_component, cl_impl, Caller, Pending, Sim};
use ratchet_stdlib::pipeline::{
    demo_program, DecPkt, DecodeCL, ExecuteCL, FetchCL, FetchPkt, Instr, Op, RetirePkt,
};
use ratchet_stdlib::{
    ArbPolicy, ArbiterCL, BypassQueueCL, DelayPipeDeq0CL, DelayPipeDeqCL, DelayPipeSend0CL,
    DelayPipeSendCL, IncrStage, NormalQueueCL, PipeQueueCL, SourceCL,
};
use ratchet_sv::{emit, EmitConfig, Emitted, Mutations, PortKind, SourceFile};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

#[allow(dead_code)]
mod fixtures {
    include!("fixtures/fixtures.rs");
}
use fixtures::*;

const LIB_SRC: &str = include_str!("../../ratchet-stdlib/src/lib.rs");
const PIPE_SRC: &str = include_str!("../../ratchet-stdlib/src/pipeline.rs");
const FIX_SRC: &str = include_str!("fixtures/fixtures.rs");

fn stdlib_sources() -> Vec<SourceFile> {
    vec![
        SourceFile::new("lib.rs", LIB_SRC),
        SourceFile::new("pipeline.rs", PIPE_SRC),
    ]
}

fn fixture_sources() -> Vec<SourceFile> {
    vec![SourceFile::new("fixtures.rs", FIX_SRC)]
}

/// One cycle of observations: signal name -> normalized hex value
/// (lowercase, no leading zeros; "0" for zero).
type Obs = BTreeMap<String, String>;
/// One cycle of stimulus: input port name -> hex value.
type Stim = Vec<BTreeMap<String, String>>;

fn norm_hex(s: &str) -> String {
    let s = s.trim().to_lowercase();
    let t = s.trim_start_matches('0');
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

/// Deterministic xorshift64* stimulus RNG; seeds are recorded in
/// each test and printed in the summary line.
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
    fn range(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// ------------------------- tool discovery -------------------------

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

// ------------------------- SV testbench -------------------------

/// Probe: (observation key, SV expression, width).
type Probe = (String, String, u32);

fn gen_tb(emitted: &Emitted, stim: &Stim, probes: &[Probe]) -> String {
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk;\n    logic rst;\n");
    // Port declarations.
    for g in &emitted.ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                tb.push_str(&format!("    logic {p}_valid;\n    logic {p}_ready;\n"));
                if g.arg_width > 0 {
                    tb.push_str(&format!("    logic [{}:0] {p}_arg;\n", g.arg_width - 1));
                }
                if g.ret_width > 0 {
                    tb.push_str(&format!("    logic [{}:0] {p}_ret;\n", g.ret_width - 1));
                }
            }
            PortKind::Caller => {
                if g.rdy_only {
                    tb.push_str(&format!("    logic {p}_ready;\n"));
                } else {
                    tb.push_str(&format!("    logic {p}_valid;\n    logic {p}_ready;\n"));
                    if g.arg_width > 0 {
                        tb.push_str(&format!("    logic [{}:0] {p}_arg;\n", g.arg_width - 1));
                    }
                    if g.ret_width > 0 {
                        tb.push_str(&format!("    logic [{}:0] {p}_ret;\n", g.ret_width - 1));
                    }
                }
            }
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
    // DUT instantiation.
    tb.push_str(&format!(
        "    {} dut (\n        .clk(clk),\n        .rst(rst)",
        emitted.module_name
    ));
    for g in &emitted.ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                tb.push_str(&format!(
                    ",\n        .{p}_valid({p}_valid),\n        .{p}_ready({p}_ready)"
                ));
                if g.arg_width > 0 {
                    tb.push_str(&format!(",\n        .{p}_arg({p}_arg)"));
                }
                if g.ret_width > 0 {
                    tb.push_str(&format!(",\n        .{p}_ret({p}_ret)"));
                }
            }
            PortKind::Caller => {
                if g.rdy_only {
                    tb.push_str(&format!(",\n        .{p}_ready({p}_ready)"));
                } else {
                    tb.push_str(&format!(
                        ",\n        .{p}_valid({p}_valid),\n        .{p}_ready({p}_ready)"
                    ));
                    if g.arg_width > 0 {
                        tb.push_str(&format!(",\n        .{p}_arg({p}_arg)"));
                    }
                    if g.ret_width > 0 {
                        tb.push_str(&format!(",\n        .{p}_ret({p}_ret)"));
                    }
                }
            }
        }
    }
    tb.push_str("\n    );\n");
    // Display list: every output port + probes.
    let mut disp: Vec<(String, String)> = Vec::new();
    for g in &emitted.ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                disp.push((format!("{p}_ready"), format!("{p}_ready")));
                if g.ret_width > 0 {
                    disp.push((format!("{p}_ret"), format!("{p}_ret")));
                }
            }
            PortKind::Caller => {
                if !g.rdy_only {
                    disp.push((format!("{p}_valid"), format!("{p}_valid")));
                    if g.arg_width > 0 {
                        disp.push((format!("{p}_arg"), format!("{p}_arg")));
                    }
                }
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
    // Input list with widths.
    let mut inputs: Vec<(String, u32)> = Vec::new();
    for g in &emitted.ports {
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
    tb.push_str("`ifdef RATCHET_SV_FST\n        $dumpfile(\"wave.fst\");\n        $dumpvars(0, tb);\n`endif\n");
    tb.push_str("        clk = 1'b0;\n        rst = 1'b1;\n");
    for (name, _) in &inputs {
        tb.push_str(&format!("        {name} = '0;\n"));
    }
    // Edge-aligned reset: rst through the first posedge, released
    // before cycle 0 is driven.
    tb.push_str("        #5 clk = 1'b1;\n        #5 clk = 1'b0;\n        rst = 1'b0;\n");
    for (cycle, cyc_stim) in stim.iter().enumerate() {
        for (name, w) in &inputs {
            let v = cyc_stim.get(name).map(|s| s.as_str()).unwrap_or("0");
            tb.push_str(&format!("        {name} = {w}'h{v};\n"));
        }
        tb.push_str(&format!(
            "        #4 $display(\"CYC {cycle} {fmt}\", {args});\n"
        ));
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

struct SvRun {
    obs: Vec<Obs>,
    dir: PathBuf,
}

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-sv-equiv-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_verilator(name: &str, emitted: &Emitted, stim: &Stim, probes: &[Probe]) -> Option<SvRun> {
    run_verilator_extra(name, emitted, stim, probes, &[])
}

fn run_verilator_extra(
    name: &str,
    emitted: &Emitted,
    stim: &Stim,
    probes: &[Probe],
    extra: &[&str],
) -> Option<SvRun> {
    run_verilator_impl(name, emitted, stim, probes, extra, false)
        .map(|r| r.expect("verilated tb must succeed"))
}

/// Mutation runs: a fault assertion aborting the mutated RTL is
/// also a catch (the assertions are live in Verilator since the
/// P3 audit paired each with an if/$fatal), reported as Err
/// instead of panicking the harness.
fn run_verilator_mutation(
    name: &str,
    emitted: &Emitted,
    stim: &Stim,
    probes: &[Probe],
    extra: &[&str],
) -> Option<Result<SvRun, String>> {
    run_verilator_impl(name, emitted, stim, probes, extra, true)
}

fn run_verilator_impl(
    name: &str,
    emitted: &Emitted,
    stim: &Stim,
    probes: &[Probe],
    extra: &[&str],
    allow_fault_abort: bool,
) -> Option<Result<SvRun, String>> {
    let verilator = match find_tool("RATCHET_SV_VERILATOR", "verilator") {
        Some(v) => v,
        None => {
            eprintln!(
                "SKIP {name}: Verilator not found (set RATCHET_SV_VERILATOR or PATH); SV equivalence not run"
            );
            assert!(
                !require_tools(),
                "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator absent"
            );
            return None;
        }
    };
    let dir = work_dir(name);
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(emitted, stim, probes)).unwrap();
    let mut cmd = Command::new(&verilator);
    cmd.current_dir(&dir)
        .args([
            "--binary",
            "--timing",
            "--trace-fst",
            "-DRATCHET_SV_ASSERT",
            "-DRATCHET_SV_FST",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "dut.sv",
            "tb.sv",
        ])
        .args(extra);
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
    if !run.status.success() {
        let msg = format!(
            "{name}: verilated tb failed (assertion?):\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        if allow_fault_abort && msg.contains("ratchet-sv fault") {
            return Some(Err(msg));
        }
        panic!("{msg}");
    }
    let obs = parse_obs(&String::from_utf8_lossy(&run.stdout));
    assert_eq!(obs.len(), stim.len(), "{name}: SV cycle count");
    Some(Ok(SvRun { obs, dir }))
}

fn run_icarus(name: &str, emitted: &Emitted, stim: &Stim, probes: &[Probe]) -> Option<Vec<Obs>> {
    let iverilog = match find_tool("RATCHET_SV_IVERILOG", "iverilog") {
        Some(v) => v,
        None => {
            eprintln!(
                "SKIP {name}: Icarus not found (set RATCHET_SV_IVERILOG or PATH); secondary X-check not run"
            );
            assert!(
                !require_tools(),
                "RATCHET_SV_REQUIRE_TOOLS=1 but Icarus absent"
            );
            return None;
        }
    };
    let dir = work_dir(&format!("{name}-icarus"));
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(emitted, stim, probes)).unwrap();
    let out = Command::new(&iverilog)
        .current_dir(&dir)
        .args([
            "-g2012",
            "-DRATCHET_SV_ASSERT",
            "-o",
            "tb.vvp",
            "-s",
            "tb",
            "dut.sv",
            "tb.sv",
        ])
        .output()
        .expect("run iverilog");
    assert!(
        out.status.success(),
        "{name}: iverilog failed:\n{}\n{}",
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

/// Compare CL observations against SV: every CL-observed signal
/// must match the SV value that cycle. Returns the first
/// divergence as a message.
fn compare(name: &str, cl: &[Obs], sv: &[Obs]) -> Result<(), String> {
    if cl.len() != sv.len() {
        return Err(format!(
            "{name}: cycle count CL {} vs SV {}",
            cl.len(),
            sv.len()
        ));
    }
    for (cycle, (c, s)) in cl.iter().zip(sv.iter()).enumerate() {
        for (k, v) in c {
            match s.get(k) {
                Some(sv_v) if norm_hex(sv_v) == norm_hex(v) => {}
                Some(sv_v) => {
                    return Err(format!(
                        "{name}: divergence cycle {cycle} signal {k}: CL={} SV={}",
                        norm_hex(v),
                        norm_hex(sv_v)
                    ))
                }
                None => {
                    return Err(format!(
                        "{name}: divergence cycle {cycle} signal {k}: CL={} SV=<missing>",
                        norm_hex(v)
                    ))
                }
            }
        }
    }
    Ok(())
}

/// Emit + run Verilator (and Icarus) + compare. Returns the
/// emission for shape/cost assertions.
fn check(
    name: &str,
    sources: &[SourceFile],
    cfg: &EmitConfig,
    stim: &Stim,
    probes: &[Probe],
    cl: &[Obs],
    seed: u64,
) -> Emitted {
    let emitted = emit(sources, cfg).unwrap_or_else(|e| panic!("{name}: emission failed: {e}"));
    let mut verilator_status = "skip";
    if let Some(run) = run_verilator(name, &emitted, stim, probes) {
        compare(name, cl, &run.obs).unwrap_or_else(|e| panic!("{e}"));
        verilator_status = "ok";
    }
    let mut icarus_status = "skip";
    if let Some(obs) = run_icarus(name, &emitted, stim, probes) {
        compare(&format!("{name} (icarus)"), cl, &obs).unwrap_or_else(|e| panic!("{e}"));
        icarus_status = "ok";
    }
    eprintln!(
        "equiv {name}: {} cycles seed={seed:#x} verilator={verilator_status} icarus={icarus_status} shapes={} schedule={:?}",
        stim.len(),
        emitted.shapes.len(),
        emitted.schedule
    );
    emitted
}

fn stim_cycle(pairs: &[(&str, u128)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(k, v)| (k.to_string(), hx(*v))).collect()
}

// ------------------- testbench sink/source comps -------------------

macro_rules! sink_comp {
    ($name:ident, $ty:ty) => {
        #[cl_component]
        pub struct $name {
            #[pending]
            pub req: Pending<$ty>,
            #[state(default = true)]
            pub ready: bool,
            #[state(default = 0)]
            pub count: u64,
        }
        impl $name {
            pub fn construct() -> Self {
                Self::cl_new()
            }
        }
        #[cl_impl]
        impl $name {
            #[callee(rdy = self.ready)]
            pub fn recv(&mut self, msg: $ty) {
                self.req.set(msg);
            }
            #[commit]
            pub fn up(&mut self) {
                if self.req.valid() {
                    self.req.consume();
                    self.count += 1;
                }
            }
        }
    };
}

sink_comp!(U64Sink, u64);
sink_comp!(FetchSink, FetchPkt);
sink_comp!(RetireSink, RetirePkt);
sink_comp!(PairSink, Pair);

/// Cycle-indexed packet source: returns `seq[cycle]` when ready,
/// advancing the cycle counter every COMMIT regardless of fire, so
/// the SV ret stimulus is a pure function of cycle. The sequence
/// is frozen into a fixed array at construct (spec §1: no growable
/// containers in component storage; the driver rejects a plain
/// `Vec<$ty>` field even in a testbench-shaped component).
macro_rules! source_comp {
    ($name:ident, $ty:ty) => {
        #[cl_component]
        pub struct $name {
            #[state(default = 0)]
            pub cycle: u32,
            #[state(default = true)]
            pub ready: bool,
            pub seq: [Option<$ty>; 64],
            pub seq_len: u32,
        }
        impl $name {
            pub fn construct(seq: Vec<$ty>) -> Self {
                assert!(seq.len() <= 64, "source sequence longer than 64");
                let seq_len = seq.len() as u32;
                let mut frozen = [None; 64];
                for (i, pkt) in seq.into_iter().enumerate() {
                    frozen[i] = Some(pkt);
                }
                Self::cl_new(frozen, seq_len)
            }
        }
        #[cl_impl]
        impl $name {
            #[callee(rdy = self.ready)]
            pub fn get(&self) -> $ty {
                // COMMIT of tick N runs before ONCE and increments
                // cycle to N+1, so ONCE of tick N reads seq[N].
                let len = self.seq_len as usize;
                self.seq[(self.cycle as usize + len - 1) % len].unwrap()
            }
            #[commit]
            pub fn up(&mut self) {
                self.cycle += 1;
            }
        }
    };
}

source_comp!(FetchSource, FetchPkt);
source_comp!(DecSource, DecPkt);

// ------------------------- packing helpers -------------------------
// MSB-first per the P0 layout rules.

fn pack_hex(parts: &[(u128, u32)]) -> String {
    // Concatenate (value, width) MSB-first into a hex string.
    let total: u32 = parts.iter().map(|(_, w)| w).sum();
    let mut acc: Vec<u8> = vec![0; ((total + 7) / 8) as usize];
    let mut shift = total;
    for (v, w) in parts {
        shift -= w;
        for i in 0..*w {
            if (v >> i) & 1 == 1 {
                let bit = shift + i;
                acc[(bit / 8) as usize] |= 1 << (bit % 8);
            }
        }
    }
    let mut s = String::new();
    for b in acc.iter().rev() {
        s.push_str(&format!("{b:02x}"));
    }
    norm_hex(&s)
}

fn op_tag(op: Op) -> u128 {
    match op {
        Op::Addi => 0,
        Op::Add => 1,
        Op::Sub => 2,
        Op::Div => 3,
        Op::Beq => 4,
        Op::Bne => 5,
        Op::Halt => 6,
    }
}

fn pack_instr(i: &Instr) -> String {
    pack_hex(&[
        (op_tag(i.op), 3),
        (i.rd as u128, 8),
        (i.rs1 as u128, 8),
        (i.rs2 as u128, 8),
        (i.imm as u64 as u128, 64),
        (i.target as u128, 32),
    ])
}

fn pack_fetch(p: &FetchPkt) -> String {
    // pc(32) instr(123) fresh(1)
    let instr = u128::from_str_radix(&pack_instr(&p.instr), 16).unwrap();
    pack_hex(&[(p.pc as u128, 32), (instr, 123), (p.fresh as u128, 1)])
}

fn pack_dec(p: &DecPkt) -> String {
    let instr = u128::from_str_radix(&pack_instr(&p.instr), 16).unwrap();
    pack_hex(&[
        (p.pc as u128, 32),
        (instr, 123),
        (p.fresh as u128, 1),
        (p.latency as u128, 32),
    ])
}

fn pack_retire(p: &RetirePkt) -> String {
    pack_hex(&[
        (p.pc as u128, 32),
        (p.result as u64 as u128, 64),
        (p.halt as u128, 1),
    ])
}

fn pack_pair(p: &Pair) -> String {
    pack_hex(&[(p.x as u128, 32), (p.flag as u128, 1)])
}

fn pack_msg(m: &Msg) -> String {
    // tag(2) payload(64) right-aligned: Data(v)=v, Pair(a,b)={a,b}
    match m {
        Msg::Data(v) => pack_hex(&[(0, 2), (*v as u128, 64)]),
        Msg::Pair(a, b) => pack_hex(&[(1, 2), (*a as u128, 32), (*b as u128, 32)]),
        Msg::Idle => pack_hex(&[(2, 2), (0, 64)]),
    }
}

// ------------------------- IncrStage -------------------------

fn incr_stimulus(seed: u64, random_cycles: usize) -> Stim {
    let mut stim = Vec::new();
    // Directed acceptance pattern: downstream stalled, then drain.
    for (valid, arg, ready) in [
        (1, 10, 0),
        (1, 20, 0),
        (1, 30, 0),
        (0, 0, 1),
        (0, 0, 1),
        (1, 30, 1),
        (0, 0, 1),
        (0, 0, 1),
    ] {
        stim.push(stim_cycle(&[
            ("recv_req_valid", valid),
            ("recv_req_arg", arg),
            ("send_ready", ready),
        ]));
    }
    let mut rng = Rng::new(seed);
    let mut next_arg = 100u128;
    for _ in 0..random_cycles {
        let valid = rng.bit(65) as u128;
        let arg = next_arg;
        if valid == 1 {
            next_arg += 1;
        }
        stim.push(stim_cycle(&[
            ("recv_req_valid", valid),
            ("recv_req_arg", arg),
            ("send_ready", rng.bit(55) as u128),
        ]));
    }
    stim
}

fn incr_cl(stim: &Stim) -> Vec<Obs> {
    let mut sim = Sim::new();
    let stage = sim.add(IncrStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut stage.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, IncrStage::recv_req_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut out = Vec::new();
    for cyc in stim {
        let valid = cyc["recv_req_valid"] == "1";
        let arg: u64 = u64::from_str_radix(&cyc["recv_req_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "recv_req_ready", prod.rdy() as u128);
            if valid {
                prod.try_call(arg);
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "val_q", stage.borrow().val as u128);
        obs_put(&mut o, "req_valid_v", stage.borrow().req.valid() as u128);
        obs_put(&mut o, "out_valid_v", stage.borrow().out.valid() as u128);
        if stage.borrow().out.valid() {
            obs_put(&mut o, "out_payload_v", stage.borrow().out.peek() as u128);
        }
        out.push(o);
    }
    out
}

fn incr_probes() -> Vec<Probe> {
    vec![
        ("val_q".into(), "dut.val_q".into(), 64),
        ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
        ("out_valid_v".into(), "dut.out_valid_v".into(), 1),
        ("out_payload_v".into(), "dut.out_payload_v".into(), 64),
    ]
}

#[test]
fn equiv_incr_stage() {
    let seed = 0x1ACE_0001;
    let stim = incr_stimulus(seed, 240);
    let cl = incr_cl(&stim);
    check(
        "incr",
        &stdlib_sources(),
        &EmitConfig::new("IncrStage"),
        &stim,
        &incr_probes(),
        &cl,
        seed,
    );
}

// ------------------------- queues -------------------------

fn queue_stimulus(seed: u64, random_cycles: usize) -> Stim {
    let mut stim = Vec::new();
    // Directed: same-cycle enq/deq/peek, fill, full, refill, drain.
    let directed: &[(u128, u128, u128, u128)] = &[
        // enq_valid, enq_arg, deq_valid, peek_valid
        (1, 42, 1, 1),
        (0, 0, 1, 1),
        (1, 1, 0, 0),
        (1, 2, 0, 1),
        (1, 3, 0, 0),
        (1, 4, 0, 0),
        (1, 5, 0, 1), // full (N=4) or bypass-full
        (1, 5, 1, 0), // deq+enq same cycle at full: refill case
        (1, 6, 1, 1),
        (0, 0, 1, 0),
        (0, 0, 1, 1),
        (0, 0, 1, 0),
        (0, 0, 1, 1),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
    ];
    for (ev, ea, dv, pv) in directed {
        stim.push(stim_cycle(&[
            ("enq_valid", *ev),
            ("enq_arg", *ea),
            ("deq_valid", *dv),
            ("peek_valid", *pv),
        ]));
    }
    let mut rng = Rng::new(seed);
    let mut next_arg = 1000u128;
    for _ in 0..random_cycles {
        let ev = rng.bit(60) as u128;
        let ea = next_arg;
        if ev == 1 {
            next_arg += 1;
        }
        stim.push(stim_cycle(&[
            ("enq_valid", ev),
            ("enq_arg", ea),
            ("deq_valid", rng.bit(50) as u128),
            ("peek_valid", rng.bit(35) as u128),
        ]));
    }
    stim
}

macro_rules! queue_equiv {
    ($test:ident, $comp:ident, $name:expr, $n:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let stim = queue_stimulus(seed, 260);
            let mut sim = Sim::new();
            let q = sim.add($comp::<u64, $n>::construct());
            let mut enq = Caller::unbound();
            let mut deq = Caller::unbound();
            let mut peek = Caller::unbound();
            bind(&mut enq, &q, $comp::enq_ref());
            bind(&mut deq, &q, $comp::deq_ref());
            bind(&mut peek, &q, $comp::peek_ref());
            let enq_id = sim.declare_external(&enq);
            let deq_id = sim.declare_external(&deq);
            let peek_id = sim.declare_external(&peek);
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for cyc in &stim {
                let ev = cyc["enq_valid"] == "1";
                let ea: u64 = u64::from_str_radix(&cyc["enq_arg"], 16).unwrap();
                let dv = cyc["deq_valid"] == "1";
                let pv = cyc["peek_valid"] == "1";
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o1 = obs.clone();
                let mut p_enq = || {
                    let mut o = o1.borrow_mut();
                    obs_put(&mut o, "enq_ready", enq.rdy() as u128);
                    if ev {
                        enq.try_call(ea);
                    }
                };
                let o2 = obs.clone();
                let mut p_deq = || {
                    let mut o = o2.borrow_mut();
                    obs_put(&mut o, "deq_ready", deq.rdy() as u128);
                    if dv {
                        if let Some(v) = deq.try_call(()) {
                            obs_put(&mut o, "deq_ret", v as u128);
                        }
                    }
                };
                let o3 = obs.clone();
                let mut p_peek = || {
                    let mut o = o3.borrow_mut();
                    obs_put(&mut o, "peek_ready", peek.rdy() as u128);
                    if pv {
                        if let Some(v) = peek.try_call(()) {
                            obs_put(&mut o, "peek_ret", v as u128);
                        }
                    }
                };
                sim.tick_parts(&mut [
                    (enq_id, &mut p_enq as &mut dyn FnMut()),
                    (deq_id, &mut p_deq as &mut dyn FnMut()),
                    (peek_id, &mut p_peek as &mut dyn FnMut()),
                ]);
                let mut o = obs.borrow().clone();
                obs_put(&mut o, "count_q", q.borrow().count as u128);
                obs_put(&mut o, "head_q", q.borrow().head as u128);
                obs_put(&mut o, "tail_q", q.borrow().tail as u128);
                cl.push(o);
            }
            let probes = vec![
                ("count_q".into(), "dut.count_q".into(), 32),
                ("head_q".into(), "dut.head_q".into(), 32),
                ("tail_q".into(), "dut.tail_q".into(), 32),
            ];
            let emitted = check(
                $name,
                &stdlib_sources(),
                &EmitConfig::new(stringify!($comp))
                    .type_param("T", "u64")
                    .const_param("N", $n),
                &stim,
                &probes,
                &cl,
                seed,
            );
            // Div/mod cost report: head/tail % N sites (D4).
            assert!(
                !emitted.cost_report.sites.is_empty(),
                "{}: expected div/mod cost sites",
                $name
            );
        }
    };
}

queue_equiv!(
    equiv_bypass_queue,
    BypassQueueCL,
    "bypass_q4",
    4,
    0xB17A_0002
);
queue_equiv!(equiv_pipe_queue, PipeQueueCL, "pipe_q4", 4, 0xB17A_0003);
queue_equiv!(
    equiv_normal_queue,
    NormalQueueCL,
    "normal_q4",
    4,
    0xB17A_0004
);
queue_equiv!(
    equiv_normal_queue_n2,
    NormalQueueCL,
    "normal_q2",
    2,
    0xB17A_0005
);

// ------------------------- delay pipes -------------------------

fn delay_stimulus(seed: u64, random_cycles: usize, send: bool) -> Stim {
    let mut stim = Vec::new();
    let mut rng = Rng::new(seed);
    let mut next_arg = 10u128;
    for cycle in 0..(12 + random_cycles) {
        let (ev, dv, pv, ready) = if cycle < 12 {
            // Directed: fill the pipe, stall, drain.
            (
                (cycle < 6) as u128,
                (cycle >= 4) as u128,
                1,
                (cycle >= 5) as u128,
            )
        } else {
            (
                rng.bit(60) as u128,
                rng.bit(55) as u128,
                rng.bit(35) as u128,
                rng.bit(60) as u128,
            )
        };
        let ea = next_arg;
        if ev == 1 {
            next_arg += 1;
        }
        if send {
            stim.push(stim_cycle(&[
                ("enq_valid", ev),
                ("enq_arg", ea),
                ("send_ready", ready),
            ]));
        } else {
            stim.push(stim_cycle(&[
                ("enq_valid", ev),
                ("enq_arg", ea),
                ("deq_valid", dv),
                ("peek_valid", pv),
            ]));
        }
    }
    stim
}

macro_rules! delay_deq_equiv {
    ($test:ident, $comp:ident, $name:expr, $cfg:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let stim = delay_stimulus(seed, 220, false);
            let mut sim = Sim::new();
            let q = sim.add($comp::<u64>::construct());
            let mut enq = Caller::unbound();
            let mut deq = Caller::unbound();
            let mut peek = Caller::unbound();
            bind(&mut enq, &q, $comp::enq_ref());
            bind(&mut deq, &q, $comp::deq_ref());
            bind(&mut peek, &q, $comp::peek_ref());
            let enq_id = sim.declare_external(&enq);
            let deq_id = sim.declare_external(&deq);
            let peek_id = sim.declare_external(&peek);
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for cyc in &stim {
                let ev = cyc["enq_valid"] == "1";
                let ea: u64 = u64::from_str_radix(&cyc["enq_arg"], 16).unwrap();
                let dv = cyc["deq_valid"] == "1";
                let pv = cyc["peek_valid"] == "1";
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o1 = obs.clone();
                let mut p_enq = || {
                    let mut o = o1.borrow_mut();
                    obs_put(&mut o, "enq_ready", enq.rdy() as u128);
                    if ev {
                        enq.try_call(ea);
                    }
                };
                let o2 = obs.clone();
                let mut p_deq = || {
                    let mut o = o2.borrow_mut();
                    obs_put(&mut o, "deq_ready", deq.rdy() as u128);
                    if dv {
                        if let Some(v) = deq.try_call(()) {
                            obs_put(&mut o, "deq_ret", v as u128);
                        }
                    }
                };
                let o3 = obs.clone();
                let mut p_peek = || {
                    let mut o = o3.borrow_mut();
                    obs_put(&mut o, "peek_ready", peek.rdy() as u128);
                    if pv {
                        if let Some(v) = peek.try_call(()) {
                            obs_put(&mut o, "peek_ret", v as u128);
                        }
                    }
                };
                sim.tick_parts(&mut [
                    (enq_id, &mut p_enq as &mut dyn FnMut()),
                    (deq_id, &mut p_deq as &mut dyn FnMut()),
                    (peek_id, &mut p_peek as &mut dyn FnMut()),
                ]);
                cl.push(obs.borrow().clone());
            }
            check($name, &stdlib_sources(), &$cfg, &stim, &[], &cl, seed);
        }
    };
}

delay_deq_equiv!(
    equiv_delay_deq0,
    DelayPipeDeq0CL,
    "delay_deq0",
    EmitConfig::new("DelayPipeDeq0CL").type_param("T", "u64"),
    0xDE1A_0006
);
// DelayPipeDeqCL<u64, D> needs the generic form; see below.

fn delay_deq_cl<const D: usize>(stim: &Stim) -> Vec<Obs> {
    let mut sim = Sim::new();
    let q = sim.add(DelayPipeDeqCL::<u64, D>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    bind(&mut enq, &q, DelayPipeDeqCL::enq_ref());
    bind(&mut deq, &q, DelayPipeDeqCL::deq_ref());
    bind(&mut peek, &q, DelayPipeDeqCL::peek_ref());
    let enq_id = sim.declare_external(&enq);
    let deq_id = sim.declare_external(&deq);
    let peek_id = sim.declare_external(&peek);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in stim {
        let ev = cyc["enq_valid"] == "1";
        let ea: u64 = u64::from_str_radix(&cyc["enq_arg"], 16).unwrap();
        let dv = cyc["deq_valid"] == "1";
        let pv = cyc["peek_valid"] == "1";
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut p_enq = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "enq_ready", enq.rdy() as u128);
            if ev {
                enq.try_call(ea);
            }
        };
        let o2 = obs.clone();
        let mut p_deq = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "deq_ready", deq.rdy() as u128);
            if dv {
                if let Some(v) = deq.try_call(()) {
                    obs_put(&mut o, "deq_ret", v as u128);
                }
            }
        };
        let o3 = obs.clone();
        let mut p_peek = || {
            let mut o = o3.borrow_mut();
            obs_put(&mut o, "peek_ready", peek.rdy() as u128);
            if pv {
                if let Some(v) = peek.try_call(()) {
                    obs_put(&mut o, "peek_ret", v as u128);
                }
            }
        };
        sim.tick_parts(&mut [
            (enq_id, &mut p_enq as &mut dyn FnMut()),
            (deq_id, &mut p_deq as &mut dyn FnMut()),
            (peek_id, &mut p_peek as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        let mut valid_bits = 0u128;
        for (i, slot) in q.borrow().slots.iter().enumerate() {
            if slot.valid() {
                valid_bits |= 1 << i;
            }
        }
        obs_put(&mut o, "slots_valid_v", valid_bits);
        cl.push(o);
    }
    cl
}

#[test]
fn equiv_delay_deq_d1() {
    let seed = 0xDE1A_0007;
    let stim = delay_stimulus(seed, 220, false);
    let cl = delay_deq_cl::<1>(&stim);
    let probes = vec![("slots_valid_v".into(), "dut.slots_valid_v".into(), 1)];
    check(
        "delay_deq1",
        &stdlib_sources(),
        &EmitConfig::new("DelayPipeDeqCL")
            .type_param("T", "u64")
            .const_param("D", 1)
            .field_len("slots", 1),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_delay_deq_d3() {
    let seed = 0xDE1A_0008;
    let stim = delay_stimulus(seed, 220, false);
    let cl = delay_deq_cl::<3>(&stim);
    let probes = vec![("slots_valid_v".into(), "dut.slots_valid_v".into(), 3)];
    check(
        "delay_deq3",
        &stdlib_sources(),
        &EmitConfig::new("DelayPipeDeqCL")
            .type_param("T", "u64")
            .const_param("D", 3)
            .field_len("slots", 3),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

fn delay_send_cl<const D: usize>(stim: &Stim) -> Vec<Obs> {
    let mut sim = Sim::new();
    let q = sim.add(DelayPipeSendCL::<u64, D>::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut q.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut enq = Caller::unbound();
    bind(&mut enq, &q, DelayPipeSendCL::enq_ref());
    let enq_id = sim.declare_external(&enq);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in stim {
        let ev = cyc["enq_valid"] == "1";
        let ea: u64 = u64::from_str_radix(&cyc["enq_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut p_enq = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "enq_ready", enq.rdy() as u128);
            if ev {
                enq.try_call(ea);
            }
        };
        sim.tick_parts(&mut [(enq_id, &mut p_enq as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        cl.push(o);
    }
    cl
}

#[test]
fn equiv_delay_send_d0_d1_d3() {
    // D=0 is a distinct component.
    let seed0 = 0xDE1A_0009;
    let stim = delay_stimulus(seed0, 220, true);
    let mut sim = Sim::new();
    let q = sim.add(DelayPipeSend0CL::<u64>::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut q.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut enq = Caller::unbound();
    bind(&mut enq, &q, DelayPipeSend0CL::enq_ref());
    let enq_id = sim.declare_external(&enq);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let ev = cyc["enq_valid"] == "1";
        let ea: u64 = u64::from_str_radix(&cyc["enq_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut p_enq = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "enq_ready", enq.rdy() as u128);
            if ev {
                enq.try_call(ea);
            }
        };
        sim.tick_parts(&mut [(enq_id, &mut p_enq as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        cl.push(o);
    }
    check(
        "delay_send0",
        &stdlib_sources(),
        &EmitConfig::new("DelayPipeSend0CL").type_param("T", "u64"),
        &stim,
        &[],
        &cl,
        seed0,
    );
    for (d, seed) in [(1usize, 0xDE1A_000Au64), (3, 0xDE1A_000B)] {
        let stim = delay_stimulus(seed, 220, true);
        let cl = if d == 1 {
            delay_send_cl::<1>(&stim)
        } else {
            delay_send_cl::<3>(&stim)
        };
        check(
            &format!("delay_send{d}"),
            &stdlib_sources(),
            &EmitConfig::new("DelayPipeSendCL")
                .type_param("T", "u64")
                .const_param("D", d as i64)
                .field_len("slots", d),
            &stim,
            &[],
            &cl,
            seed,
        );
    }
}

// ------------------------- Arbiter -------------------------

fn arbiter_equiv(policy: ArbPolicy, policy_name: &str, name: &str, seed: u64) {
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = [100u128, 200, 300];
    for cycle in 0..260 {
        let mut cyc = BTreeMap::new();
        for i in 0..3 {
            let valid = if cycle < 10 {
                (cycle % 3 == i) || cycle >= 6
            } else {
                rng.bit(55)
            };
            cyc.insert(format!("recv_{i}_valid"), hx(valid as u128));
            cyc.insert(format!("recv_{i}_arg"), hx(next_arg[i]));
            if valid {
                next_arg[i] += 1;
            }
        }
        let ready = if cycle < 10 { cycle >= 4 } else { rng.bit(60) };
        cyc.insert("send_ready".to_string(), hx(ready as u128));
        // The send textual site sits in the arbitrate loop
        // (N=3 unroll): per-instance groups send_s0..send_s2,
        // all driven with the same downstream ready. At most
        // one instance attempts per cycle (break on select).
        for i in 0..3 {
            cyc.insert(format!("send_s{i}_ready"), hx(ready as u128));
        }
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let arb = sim.add(ArbiterCL::<u64, 3>::construct(policy));
    let sink = sim.add(U64Sink::construct());
    bind(&mut arb.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prods = Vec::new();
    let mut prod_ids = Vec::new();
    for i in 0..3 {
        let mut p = Caller::unbound();
        bind(&mut p, &arb, ArbiterCL::recv_ref(i));
        prod_ids.push(sim.declare_external(&p));
        prods.push(p);
    }
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let mut parts: Vec<(ratchet::ExternalId, Box<dyn FnMut()>)> = Vec::new();
        for i in 0..3 {
            let valid = cyc[&format!("recv_{i}_valid")] == "1";
            let arg: u64 = u64::from_str_radix(&cyc[&format!("recv_{i}_arg")], 16).unwrap();
            let prod = prods[i].clone();
            let o = obs.clone();
            parts.push((
                prod_ids[i],
                Box::new(move || {
                    let mut o = o.borrow_mut();
                    obs_put(&mut o, &format!("recv_{i}_ready"), prod.rdy() as u128);
                    if valid {
                        prod.try_call(arg);
                    }
                }),
            ));
        }
        let mut part_refs: Vec<(ratchet::ExternalId, &mut dyn FnMut())> = parts
            .iter_mut()
            .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
            .collect();
        sim.tick_parts(&mut part_refs);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "rr_ptr_q", arb.borrow().rr_ptr as u128);
        let mut valid_bits = 0u128;
        for (i, slot) in arb.borrow().req.iter().enumerate() {
            if slot.valid() {
                valid_bits |= 1 << i;
            }
        }
        obs_put(&mut o, "req_valid_v", valid_bits);
        cl.push(o);
    }
    let probes = vec![
        ("rr_ptr_q".into(), "dut.rr_ptr_q".into(), 32),
        ("req_valid_v".into(), "dut.req_valid_v".into(), 3),
        // Aggregate the per-instance send groups back to the
        // single CL attempt for comparison.
        (
            "send_valid".into(),
            "(send_s0_valid | send_s1_valid | send_s2_valid)".into(),
            1,
        ),
        (
            "send_arg".into(),
            "(send_s0_valid ? send_s0_arg : (send_s1_valid ? send_s1_arg : send_s2_arg))"
                .into(),
            64,
        ),
    ];
    check(
        name,
        &stdlib_sources(),
        &EmitConfig::new("ArbiterCL")
            .type_param("T", "u64")
            .const_param("N", 3)
            .field_len("req", 3)
            .config_value("policy", policy_name),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_arbiter_fixed() {
    arbiter_equiv(
        ArbPolicy::FixedPriority,
        "ArbPolicy::FixedPriority",
        "arb_fixed3",
        0xA2B1_000C,
    );
}

#[test]
fn equiv_arbiter_round_robin() {
    arbiter_equiv(
        ArbPolicy::RoundRobin,
        "ArbPolicy::RoundRobin",
        "arb_rr3",
        0xA2B1_000D,
    );
}

// ------------------------- Source -------------------------

#[test]
fn equiv_source() {
    let seed = 0x5002_000E;
    let mut rng = Rng::new(seed);
    let stim: Stim = (0..80)
        .map(|_| stim_cycle(&[("send_ready", rng.bit(55) as u128)]))
        .collect();
    let mut sim = Sim::new();
    let src = sim.add(SourceCL::construct(100, 25));
    let sink = sim.add(U64Sink::construct());
    bind(&mut src.borrow_mut().out, &sink, U64Sink::recv_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        sim.tick();
        let mut o = Obs::new();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "out_valid", fired as u128);
            if fired {
                obs_put(&mut o, "out_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "cur_q", src.borrow().cur as u128);
        cl.push(o);
    }
    // Caller field is `out`: port prefix is `out`, stimulus ready
    // input is `out_ready`. Rewrite stimulus keys.
    let stim: Stim = stim
        .into_iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            m.insert("out_ready".to_string(), c["send_ready"].clone());
            m
        })
        .collect();
    let probes = vec![("cur_q".into(), "dut.cur_q".into(), 64)];
    check(
        "source",
        &stdlib_sources(),
        &EmitConfig::new("SourceCL")
            .config_value("base", "100")
            .config_value("limit", "25"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

// ------------------------- pipeline stages -------------------------

sink_comp!(DecSink, DecPkt);
sink_comp!(U32Sink, u32);

#[test]
fn equiv_fetch() {
    let seed = 0xFE7C_000F;
    let prog = demo_program();
    // imem config: [Instr; 16] packed element 0 at LSB.
    let parts: Vec<(u128, u32)> = prog
        .iter()
        .rev()
        .map(|i| (u128::from_str_radix(&pack_instr(i), 16).unwrap(), 123))
        .collect();
    let imem_lit = format!("1968'h{}", pack_hex(&parts));
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    for cycle in 0..220 {
        let redirect = cycle == 30 || cycle == 90 || rng.bit(3);
        stim.push(stim_cycle(&[
            ("send_ready", rng.bit(65) as u128),
            ("redirect_valid", redirect as u128),
            ("redirect_arg", rng.range(16) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let fetch = sim.add(FetchCL::construct(prog));
    let sink = sim.add(FetchSink::construct());
    bind(&mut fetch.borrow_mut().send, &sink, FetchSink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &fetch, FetchCL::redirect_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let ready = cyc["send_ready"] == "1";
        let valid = cyc["redirect_valid"] == "1";
        let arg: u32 = u32::from_str_radix(&cyc["redirect_arg"], 16).unwrap();
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "redirect_ready", prod.rdy() as u128);
            if valid {
                prod.try_call(arg);
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                o.insert("send_arg".into(), pack_fetch(&sink.borrow().req.peek()));
            }
        }
        obs_put(&mut o, "pc_q", fetch.borrow().pc as u128);
        obs_put(&mut o, "halted_q", fetch.borrow().halted as u128);
        obs_put(&mut o, "issued_q", fetch.borrow().issued as u128);
        cl.push(o);
    }
    let probes = vec![
        ("pc_q".into(), "dut.pc_q".into(), 32),
        ("halted_q".into(), "dut.halted_q".into(), 1),
        ("issued_q".into(), "dut.issued_q".into(), 64),
    ];
    check(
        "fetch",
        &stdlib_sources(),
        &EmitConfig::new("FetchCL").config_value("imem", &imem_lit),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_decode() {
    let seed = 0xDEC0_0010;
    let prog = demo_program();
    let seq: Vec<FetchPkt> = (0..32)
        .map(|i| FetchPkt {
            pc: i as u32,
            instr: prog[i % 16],
            fresh: i % 16 == 0,
        })
        .collect();
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    for cycle in 0..240usize {
        let mut cyc = BTreeMap::new();
        cyc.insert("deq_in_ready".into(), hx(rng.bit(75) as u128));
        cyc.insert("deq_in_ret".into(), pack_fetch(&seq[cycle % seq.len()]));
        cyc.insert("send_ready".into(), hx(rng.bit(60) as u128));
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let dec = sim.add(DecodeCL::construct());
    let src = sim.add(FetchSource::construct(seq));
    let sink = sim.add(DecSink::construct());
    bind(&mut dec.borrow_mut().deq_in, &src, FetchSource::get_ref());
    bind(&mut dec.borrow_mut().send, &sink, DecSink::recv_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let in_ready = cyc["deq_in_ready"] == "1";
        let send_ready = cyc["send_ready"] == "1";
        src.borrow_mut().ready = in_ready;
        sink.borrow_mut().ready = send_ready;
        sim.tick();
        let mut o = Obs::new();
        if send_ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                o.insert("send_arg".into(), pack_dec(&sink.borrow().req.peek()));
            }
        }
        // deq_in valid observable when source ready: decode fired
        // iff it was not holding... not directly observable; the
        // held/forwarded probes cover it.
        obs_put(&mut o, "forwarded_q", dec.borrow().forwarded as u128);
        obs_put(&mut o, "held_valid_v", dec.borrow().held.valid() as u128);
        obs_put(&mut o, "stall_cycles_q", dec.borrow().stall_cycles as u128);
        cl.push(o);
    }
    let probes = vec![
        ("forwarded_q".into(), "dut.forwarded_q".into(), 64),
        ("held_valid_v".into(), "dut.held_valid_v".into(), 1),
        ("stall_cycles_q".into(), "dut.stall_cycles_q".into(), 64),
    ];
    check(
        "decode",
        &stdlib_sources(),
        &EmitConfig::new("DecodeCL"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_execute() {
    let seed = 0xE8EC_0011;
    let prog = demo_program();
    let mut seq: Vec<DecPkt> = prog
        .iter()
        .enumerate()
        .map(|(i, instr)| DecPkt {
            pc: i as u32,
            instr: *instr,
            fresh: i == 0 || i == 12,
            latency: if instr.op == Op::Div { 6 } else { 1 },
        })
        .collect();
    // Random safe ALU packets after the demo program.
    let mut rng = Rng::new(seed);
    for i in 0..48 {
        let op = [Op::Addi, Op::Add, Op::Sub][(rng.range(3)) as usize];
        seq.push(DecPkt {
            pc: 100 + i,
            instr: Instr {
                op,
                rd: (1 + rng.range(7)) as u8,
                rs1: rng.range(8) as u8,
                rs2: rng.range(8) as u8,
                imm: rng.range(21) as i64 - 10,
                target: 0,
            },
            fresh: false,
            latency: 1,
        });
    }
    let mut stim = Vec::new();
    for cycle in 0..300usize {
        let mut cyc = BTreeMap::new();
        // Ready mostly high; occasional gaps. Retire/redirect
        // sinks always accept (the DUT asserts this).
        cyc.insert("deq_in_ready".into(), hx(rng.bit(85) as u128));
        cyc.insert("deq_in_ret".into(), pack_dec(&seq[cycle % seq.len()]));
        cyc.insert("retire_ready".into(), hx(1));
        cyc.insert("redirect_ready".into(), hx(1));
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let exec = sim.add(ExecuteCL::construct());
    let src = sim.add(DecSource::construct(seq));
    let retire_sink = sim.add(RetireSink::construct());
    let redir_sink = sim.add(U32Sink::construct());
    bind(&mut exec.borrow_mut().deq_in, &src, DecSource::get_ref());
    bind(
        &mut exec.borrow_mut().retire,
        &retire_sink,
        RetireSink::recv_ref(),
    );
    bind(
        &mut exec.borrow_mut().redirect,
        &redir_sink,
        U32Sink::recv_ref(),
    );
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let in_ready = cyc["deq_in_ready"] == "1";
        src.borrow_mut().ready = in_ready;
        retire_sink.borrow_mut().ready = true;
        redir_sink.borrow_mut().ready = true;
        sim.tick();
        let mut o = Obs::new();
        let fired = retire_sink.borrow().req.valid();
        obs_put(&mut o, "retire_valid", fired as u128);
        if fired {
            o.insert(
                "retire_arg".into(),
                pack_retire(&retire_sink.borrow().req.peek()),
            );
        }
        let rfired = redir_sink.borrow().req.valid();
        obs_put(&mut o, "redirect_valid", rfired as u128);
        if rfired {
            obs_put(
                &mut o,
                "redirect_arg",
                redir_sink.borrow().req.peek() as u128,
            );
        }
        obs_put(&mut o, "completed_q", exec.borrow().completed as u128);
        obs_put(&mut o, "div_rem_q", exec.borrow().div_rem as u128);
        obs_put(&mut o, "cur_valid_v", exec.borrow().cur.valid() as u128);
        let parts: Vec<(u128, u32)> = exec
            .borrow()
            .regs
            .iter()
            .rev()
            .map(|r| (*r as u64 as u128, 64))
            .collect();
        o.insert("regs_q".into(), pack_hex(&parts));
        cl.push(o);
    }
    let probes = vec![
        ("completed_q".into(), "dut.completed_q".into(), 64),
        ("div_rem_q".into(), "dut.div_rem_q".into(), 32),
        ("cur_valid_v".into(), "dut.cur_valid_v".into(), 1),
        ("regs_q".into(), "dut.regs_q".into(), 512),
    ];
    let emitted = check(
        "execute",
        &stdlib_sources(),
        &EmitConfig::new("ExecuteCL"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert_eq!(emitted.cost_report.sites.len(), 1, "execute div site");
}

// ------------------------- fixtures -------------------------

#[test]
fn equiv_fixture_batch_alloc() {
    let seed = 0xBA7C_0012;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 10u128;
    for cycle in 0..200 {
        let mut cyc = BTreeMap::new();
        for site in 0..3 {
            let valid = if cycle < 6 { true } else { rng.bit(55) };
            cyc.insert(format!("alloc_s{site}_valid"), hx(valid as u128));
            cyc.insert(format!("alloc_s{site}_arg"), hx(next_arg));
            if valid {
                next_arg += 1;
            }
        }
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let comp = sim.add(BatchAlloc::construct());
    let mut alloc = Caller::unbound();
    bind(&mut alloc, &comp, BatchAlloc::alloc_ref());
    let alloc_id = sim.declare_external(&alloc);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let calls: Vec<(bool, u64)> = (0..3)
            .map(|site| {
                (
                    cyc[&format!("alloc_s{site}_valid")] == "1",
                    u64::from_str_radix(&cyc[&format!("alloc_s{site}_arg")], 16).unwrap(),
                )
            })
            .collect();
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            for (site, (valid, arg)) in calls.iter().enumerate() {
                obs_put(&mut o, &format!("alloc_s{site}_ready"), alloc.rdy() as u128);
                if *valid {
                    alloc.try_call(*arg);
                }
            }
        };
        sim.tick_parts(&mut [(alloc_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "applied_len_q", comp.borrow().applied_len as u128);
        obs_put(
            &mut o,
            "alloc_batch_count_v",
            comp.borrow().alloc_batch.len() as u128,
        );
        let parts: Vec<(u128, u32)> = comp
            .borrow()
            .applied
            .iter()
            .rev()
            .map(|v| (*v as u128, 64))
            .collect();
        o.insert("applied_q".into(), pack_hex(&parts));
        cl.push(o);
    }
    let probes = vec![
        ("applied_len_q".into(), "dut.applied_len_q".into(), 32),
        (
            "alloc_batch_count_v".into(),
            "dut.alloc_batch_count_v".into(),
            3,
        ),
        ("applied_q".into(), "dut.applied_q".into(), 512),
    ];
    check(
        "batch_alloc",
        &fixture_sources(),
        &EmitConfig::new("BatchAlloc").method_sites("alloc", 3),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_fixture_batch_len_guard() {
    let seed = 0xBA7C_0013;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 1u128;
    for _ in 0..200 {
        let valid = rng.bit(70);
        stim.push(stim_cycle(&[
            ("push2_valid", valid as u128),
            ("push2_arg", next_arg),
        ]));
        if valid {
            next_arg += 2;
        }
    }
    let mut sim = Sim::new();
    let comp = sim.add(BatchLenGuard::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, BatchLenGuard::push2_ref());
    let push_id = sim.declare_external(&push);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["push2_valid"] == "1";
        let arg: u64 = u64::from_str_radix(&cyc["push2_arg"], 16).unwrap();
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "push2_ready", push.rdy() as u128);
            if valid {
                push.try_call(arg);
            }
        };
        sim.tick_parts(&mut [(push_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "total_q", comp.borrow().total as u128);
        obs_put(&mut o, "batch_count_v", comp.borrow().batch.len() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("total_q".into(), "dut.total_q".into(), 64),
        ("batch_count_v".into(), "dut.batch_count_v".into(), 4),
    ];
    check(
        "batch_len_guard",
        &fixture_sources(),
        &EmitConfig::new("BatchLenGuard"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

/// Shared driver for recv/send fixture stages with a u64 sink.
macro_rules! recv_send_equiv {
    ($test:ident, $comp:ident, $name:expr, $cfg:expr, $seed:expr, $construct:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let mut rng = Rng::new(seed);
            let mut stim = Vec::new();
            let mut next_arg = 5u128;
            for _ in 0..220 {
                let valid = rng.bit(65);
                stim.push(stim_cycle(&[
                    ("recv_valid", valid as u128),
                    ("recv_arg", next_arg),
                    ("send_ready", rng.bit(55) as u128),
                ]));
                if valid {
                    next_arg += 3;
                }
            }
            let mut sim = Sim::new();
            let comp = sim.add($construct);
            let sink = sim.add(U64Sink::construct());
            bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
            let mut prod = Caller::unbound();
            bind(&mut prod, &comp, $comp::recv_ref());
            let prod_id = sim.declare_external(&prod);
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for cyc in &stim {
                let valid = cyc["recv_valid"] == "1";
                let arg: u64 = u64::from_str_radix(&cyc["recv_arg"], 16).unwrap();
                let ready = cyc["send_ready"] == "1";
                sink.borrow_mut().ready = ready;
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o = obs.clone();
                let mut part = || {
                    let mut o = o.borrow_mut();
                    obs_put(&mut o, "recv_ready", prod.rdy() as u128);
                    if valid {
                        prod.try_call(arg);
                    }
                };
                sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
                let mut o = obs.borrow().clone();
                if ready {
                    let fired = sink.borrow().req.valid();
                    obs_put(&mut o, "send_valid", fired as u128);
                    if fired {
                        obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
                    }
                }
                cl.push(o);
            }
            check($name, &fixture_sources(), &$cfg, &stim, &[], &cl, seed);
        }
    };
}

recv_send_equiv!(
    equiv_fixture_helper_stage,
    HelperStage,
    "helper_stage",
    EmitConfig::new("HelperStage"),
    0x4E19_0014,
    HelperStage::construct()
);
recv_send_equiv!(
    equiv_fixture_div_stage,
    DivStage,
    "div_stage",
    EmitConfig::new("DivStage").config_value("divisor", "7"),
    0xD110_0015,
    DivStage::construct(7)
);

#[test]
fn equiv_fixture_enum_stage() {
    let seed = 0xE110_0016;
    let mut rng = Rng::new(seed);
    let msgs: Vec<Msg> = (0..220)
        .map(|i| match i % 3 {
            0 => Msg::Data(rng.range(5000)),
            1 => Msg::Pair(rng.range(100) as u32, rng.range(100) as u32),
            _ => Msg::Idle,
        })
        .collect();
    let mut stim = Vec::new();
    for (i, m) in msgs.iter().enumerate() {
        let mut cyc = BTreeMap::new();
        cyc.insert("recv_valid".into(), hx((i % 4 != 3) as u128));
        cyc.insert("recv_arg".into(), pack_msg(m));
        cyc.insert("send_ready".into(), hx(rng.bit(65) as u128));
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let comp = sim.add(EnumStage::construct());
    let sink = sim.add(PairSink::construct());
    bind(&mut comp.borrow_mut().send, &sink, PairSink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, EnumStage::recv_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for (i, cyc) in stim.iter().enumerate() {
        let valid = cyc["recv_valid"] == "1";
        let msg = msgs[i];
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "recv_ready", prod.rdy() as u128);
            if valid {
                prod.try_call(msg);
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                o.insert("send_arg".into(), pack_pair(&sink.borrow().req.peek()));
            }
        }
        obs_put(&mut o, "seen_q", comp.borrow().seen as u128);
        cl.push(o);
    }
    let probes = vec![("seen_q".into(), "dut.seen_q".into(), 64)];
    check(
        "enum_stage",
        &fixture_sources(),
        &EmitConfig::new("EnumStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_fixture_peek_mut() {
    let seed = 0x9EE1_0017;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 7u128;
    for _ in 0..220 {
        let rv = rng.bit(50);
        stim.push(stim_cycle(&[
            ("recv_valid", rv as u128),
            ("recv_arg", next_arg),
            ("bump_valid", rng.bit(50) as u128),
            ("deq_valid", rng.bit(45) as u128),
        ]));
        if rv {
            next_arg += 11;
        }
    }
    let mut sim = Sim::new();
    let comp = sim.add(PeekMutStage::construct());
    sim.order_before(comp.id(), "bump", comp.id(), "deq");
    let mut recv = Caller::unbound();
    let mut bump = Caller::unbound();
    let mut deq = Caller::unbound();
    bind(&mut recv, &comp, PeekMutStage::recv_ref());
    bind(&mut bump, &comp, PeekMutStage::bump_ref());
    bind(&mut deq, &comp, PeekMutStage::deq_ref());
    let recv_id = sim.declare_external(&recv);
    let bump_id = sim.declare_external(&bump);
    let deq_id = sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let rv = cyc["recv_valid"] == "1";
        let arg: u64 = u64::from_str_radix(&cyc["recv_arg"], 16).unwrap();
        let bv = cyc["bump_valid"] == "1";
        let dv = cyc["deq_valid"] == "1";
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut p_recv = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "recv_ready", recv.rdy() as u128);
            if rv {
                recv.try_call(arg);
            }
        };
        let o2 = obs.clone();
        let mut p_bump = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "bump_ready", bump.rdy() as u128);
            if bv {
                bump.try_call(());
            }
        };
        let o3 = obs.clone();
        let mut p_deq = || {
            let mut o = o3.borrow_mut();
            obs_put(&mut o, "deq_ready", deq.rdy() as u128);
            if dv {
                if let Some(v) = deq.try_call(()) {
                    obs_put(&mut o, "deq_ret", v as u128);
                }
            }
        };
        sim.tick_parts(&mut [
            (recv_id, &mut p_recv as &mut dyn FnMut()),
            (bump_id, &mut p_bump as &mut dyn FnMut()),
            (deq_id, &mut p_deq as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "slot_valid_v", comp.borrow().slot.valid() as u128);
        if comp.borrow().slot.valid() {
            obs_put(&mut o, "slot_payload_v", comp.borrow().slot.peek() as u128);
        }
        cl.push(o);
    }
    let probes = vec![
        ("slot_valid_v".into(), "dut.slot_valid_v".into(), 1),
        ("slot_payload_v".into(), "dut.slot_payload_v".into(), 64),
    ];
    check(
        "peek_mut_stage",
        &fixture_sources(),
        &EmitConfig::new("PeekMutStage").order_before("bump", "deq"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_fixture_multi_site() {
    let seed = 0x1117_0018;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 3u128;
    for _ in 0..220 {
        let mut cyc = BTreeMap::new();
        for site in 0..2 {
            let valid = rng.bit(60);
            cyc.insert(format!("recv_s{site}_valid"), hx(valid as u128));
            cyc.insert(format!("recv_s{site}_arg"), hx(next_arg));
            if valid {
                next_arg += 1;
            }
        }
        let ready = rng.bit(55);
        cyc.insert("send_s0_ready".into(), hx(ready as u128));
        cyc.insert("send_s1_ready".into(), hx(ready as u128));
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let comp = sim.add(MultiSiteStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, MultiSiteStage::recv_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let calls: Vec<(bool, u64)> = (0..2)
            .map(|site| {
                (
                    cyc[&format!("recv_s{site}_valid")] == "1",
                    u64::from_str_radix(&cyc[&format!("recv_s{site}_arg")], 16).unwrap(),
                )
            })
            .collect();
        let ready = cyc["send_s0_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            for (site, (valid, arg)) in calls.iter().enumerate() {
                obs_put(&mut o, &format!("recv_s{site}_ready"), prod.rdy() as u128);
                if *valid {
                    prod.try_call(*arg);
                }
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid_or", fired as u128);
            if fired {
                // Fired arg is send_s0_arg when site 0 fired.
                obs_put(&mut o, "send_s0_arg", sink.borrow().req.peek() as u128);
            }
        }
        cl.push(o);
    }
    let probes = vec![(
        "send_valid_or".into(),
        "send_s0_valid | send_s1_valid".into(),
        1,
    )];
    check(
        "multi_site_stage",
        &fixture_sources(),
        &EmitConfig::new("MultiSiteStage").method_sites("recv", 2),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_fixture_bits_stage() {
    let seed = 0xB175_0019;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    for _ in 0..220 {
        stim.push(stim_cycle(&[
            ("recv_valid", rng.bit(70) as u128),
            ("recv_arg", rng.range(4096) as u128),
            ("send_ready", rng.bit(70) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let comp = sim.add(BitsStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, BitsStage::recv_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["recv_valid"] == "1";
        let arg: u64 = u64::from_str_radix(&cyc["recv_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "recv_ready", prod.rdy() as u128);
            if valid {
                prod.try_call(ratchet::Bits::<12>::from_u64(arg));
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "acc_q", comp.borrow().acc.to_u64() as u128);
        cl.push(o);
    }
    let probes = vec![("acc_q".into(), "dut.acc_q".into(), 12)];
    check(
        "bits_stage",
        &fixture_sources(),
        &EmitConfig::new("BitsStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_fixture_next_stage() {
    let seed = 0x1E87_001A;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 2u128;
    for _ in 0..220 {
        let rv = rng.bit(60);
        stim.push(stim_cycle(&[
            ("set_bonus_valid", rng.bit(40) as u128),
            ("set_bonus_arg", rng.range(50) as u128),
            ("recv_valid", rv as u128),
            ("recv_arg", next_arg),
            ("send_ready", rng.bit(70) as u128),
        ]));
        if rv {
            next_arg += 1;
        }
    }
    let mut sim = Sim::new();
    let comp = sim.add(NextStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut bonus = Caller::unbound();
    let mut prod = Caller::unbound();
    bind(&mut bonus, &comp, NextStage::set_bonus_ref());
    bind(&mut prod, &comp, NextStage::recv_ref());
    let bonus_id = sim.declare_external(&bonus);
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let bv = cyc["set_bonus_valid"] == "1";
        let barg: u64 = u64::from_str_radix(&cyc["set_bonus_arg"], 16).unwrap();
        let rv = cyc["recv_valid"] == "1";
        let rarg: u64 = u64::from_str_radix(&cyc["recv_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut p_bonus = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "set_bonus_ready", bonus.rdy() as u128);
            if bv {
                bonus.try_call(barg);
            }
        };
        let o2 = obs.clone();
        let mut p_recv = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "recv_ready", prod.rdy() as u128);
            if rv {
                prod.try_call(rarg);
            }
        };
        sim.tick_parts(&mut [
            (bonus_id, &mut p_bonus as &mut dyn FnMut()),
            (prod_id, &mut p_recv as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "total_q", comp.borrow().total as u128);
        cl.push(o);
    }
    let probes = vec![("total_q".into(), "dut.total_q".into(), 64)];
    check(
        "next_stage",
        &fixture_sources(),
        &EmitConfig::new("NextStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}


// ------------------------- P3 batch/next -------------------------

#[test]
fn equiv_fixture_batch_array_next_array() {
    let seed = 0xBA7C_0101;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 3u128;
    for cycle in 0..220 {
        let v0 = cycle < 4 || rng.bit(60);
        let v1 = cycle < 4 || rng.bit(60);
        stim.push(stim_cycle(&[
            ("push0_valid", v0 as u128),
            ("push0_arg", next_arg),
            ("push1_valid", v1 as u128),
            ("push1_arg", next_arg + 100),
        ]));
        next_arg += 1;
    }
    let mut sim = Sim::new();
    let comp = sim.add(BatchArrayStage::construct());
    let mut p0 = Caller::unbound();
    let mut p1 = Caller::unbound();
    bind(&mut p0, &comp, BatchArrayStage::push0_ref());
    bind(&mut p1, &comp, BatchArrayStage::push1_ref());
    let p0_id = sim.declare_external(&p0);
    let p1_id = sim.declare_external(&p1);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let (v0, a0) = (
            cyc["push0_valid"] == "1",
            u64::from_str_radix(&cyc["push0_arg"], 16).unwrap(),
        );
        let mut part0 = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "push0_ready", p0.rdy() as u128);
            if v0 {
                p0.try_call(a0);
            }
        };
        let o2 = obs.clone();
        let (v1, a1) = (
            cyc["push1_valid"] == "1",
            u64::from_str_radix(&cyc["push1_arg"], 16).unwrap(),
        );
        let mut part1 = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "push1_ready", p1.rdy() as u128);
            if v1 {
                p1.try_call(a1);
            }
        };
        sim.tick_parts(&mut [
            (p0_id, &mut part0 as &mut dyn FnMut()),
            (p1_id, &mut part1 as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        let c = comp.borrow();
        obs_put(&mut o, "total_q", c.total as u128);
        o.insert(
            "regs_q".into(),
            pack_hex(&[(c.regs[1] as u128, 64), (c.regs[0] as u128, 64)]),
        );
        o.insert(
            "batches_count_v".into(),
            pack_hex(&[
                (c.batches[1].len() as u128, 3),
                (c.batches[0].len() as u128, 3),
            ]),
        );
        o.insert(
            "regs_next_valid_v".into(),
            pack_hex(&[
                (c.regs_next[1].valid() as u128, 1),
                (c.regs_next[0].valid() as u128, 1),
            ]),
        );
        cl.push(o);
    }
    let probes = vec![
        ("total_q".into(), "dut.total_q".into(), 64),
        ("regs_q".into(), "dut.regs_q".into(), 128),
        ("batches_count_v".into(), "dut.batches_count_v".into(), 6),
        (
            "regs_next_valid_v".into(),
            "dut.regs_next_valid_v".into(),
            2,
        ),
    ];
    let emitted = check(
        "batch_array_next_array",
        &fixture_sources(),
        &EmitConfig::new("BatchArrayStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    for shape in [
        "pending-batch-array",
        "next-array",
        "batch-drain-value",
        "batch-slice-value",
        "batch-iter-value",
        "batch-entry-read",
    ] {
        assert!(emitted.shapes.contains(shape), "shape {shape}");
    }
}

#[test]
fn equiv_fixture_batch_drain_value() {
    let seed = 0xBA7C_0102;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    for cycle in 0..220u128 {
        let valid = cycle < 8 || rng.bit(65);
        let arg = if cycle % 17 == 5 { 99 } else { cycle + 1 };
        stim.push(stim_cycle(&[
            ("push_valid", valid as u128),
            ("push_arg", arg),
        ]));
    }
    let mut sim = Sim::new();
    let comp = sim.add(BatchDrainValueStage::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, BatchDrainValueStage::push_ref());
    let push_id = sim.declare_external(&push);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["push_valid"] == "1";
        let arg: u64 = u64::from_str_radix(&cyc["push_arg"], 16).unwrap();
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "push_ready", push.rdy() as u128);
            if valid {
                push.try_call(arg);
            }
        };
        sim.tick_parts(&mut [(push_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "total_q", comp.borrow().total as u128);
        obs_put(&mut o, "batch_count_v", comp.borrow().batch.len() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("total_q".into(), "dut.total_q".into(), 64),
        ("batch_count_v".into(), "dut.batch_count_v".into(), 4),
    ];
    let emitted = check(
        "batch_drain_value",
        &fixture_sources(),
        &EmitConfig::new("BatchDrainValueStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    for shape in ["batch-drain-value", "batch-drain"] {
        assert!(emitted.shapes.contains(shape), "shape {shape}");
    }
}

recv_send_equiv!(
    equiv_fixture_batch_slice,
    BatchSliceStage,
    "batch_slice",
    EmitConfig::new("BatchSliceStage"),
    0xBA7C_0103,
    BatchSliceStage::construct()
);

#[test]
fn equiv_fixture_freed_seg() {
    let seed = 0xBA7C_0104;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 1u128;
    for cycle in 0..220 {
        let rv = cycle < 6 || rng.bit(60);
        let sv = cycle < 6 || rng.bit(60);
        stim.push(stim_cycle(&[
            ("refill_valid", rv as u128),
            ("refill_arg", next_arg),
            ("seg_valid", sv as u128),
            ("seg_arg", next_arg + 50),
            ("send_ready", rng.bit(70) as u128),
        ]));
        next_arg += 1;
    }
    let mut sim = Sim::new();
    let comp = sim.add(FreedSegStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut refill = Caller::unbound();
    let mut seg = Caller::unbound();
    bind(&mut refill, &comp, FreedSegStage::refill_ref());
    bind(&mut seg, &comp, FreedSegStage::seg_ref());
    let refill_id = sim.declare_external(&refill);
    let seg_id = sim.declare_external(&seg);
    sim.order_before(comp.id(), "seed_once", comp.id(), "refill");
    sim.order_before(comp.id(), "refill", comp.id(), "process");
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let (rv, ra) = (
            cyc["refill_valid"] == "1",
            u64::from_str_radix(&cyc["refill_arg"], 16).unwrap(),
        );
        let mut p_refill = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "refill_ready", refill.rdy() as u128);
            if rv {
                refill.try_call(ra);
            }
        };
        let o2 = obs.clone();
        let (sv, sa) = (
            cyc["seg_valid"] == "1",
            u64::from_str_radix(&cyc["seg_arg"], 16).unwrap(),
        );
        let mut p_seg = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "seg_ready", seg.rdy() as u128);
            if sv {
                seg.try_call(sa);
            }
        };
        sim.tick_parts(&mut [
            (refill_id, &mut p_refill as &mut dyn FnMut()),
            (seg_id, &mut p_seg as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "total_q", comp.borrow().total as u128);
        obs_put(&mut o, "batch_count_v", comp.borrow().batch.len() as u128);
        obs_put(&mut o, "req_valid_v", comp.borrow().req.valid() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("total_q".into(), "dut.total_q".into(), 64),
        ("batch_count_v".into(), "dut.batch_count_v".into(), 3),
        ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
    ];
    let emitted = check(
        "freed_seg",
        &fixture_sources(),
        &EmitConfig::new("FreedSegStage")
            .order_before("seed_once", "refill")
            .order_before("refill", "process"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    for shape in ["consume-before-set", "drain-before-push", "derived-rdy-batch"] {
        assert!(emitted.shapes.contains(shape), "shape {shape}");
    }
}

// ------------------------- mutation checks -------------------------
// Each mutation breaks one named mechanism; the equivalence
// fixture must catch it (divergence or a live fault
// assertion abort), while the unmutated
// emission passes on the same stimulus.

#[test]
fn mutation_checks() {
    // (name, mutations, stimulus)
    let cases: Vec<(&str, Mutations, Stim)> = vec![
        (
            "break_vis",
            Mutations {
                break_vis: true,
                ..Default::default()
            },
            vec![
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 10),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 0),
                    ("recv_req_arg", 0),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 20),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 0),
                    ("recv_req_arg", 0),
                    ("send_ready", 1),
                ]),
            ],
        ),
        (
            "break_refill_bubble",
            Mutations {
                break_refill_bubble: true,
                ..Default::default()
            },
            vec![
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 10),
                    ("send_ready", 0),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 20),
                    ("send_ready", 0),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 0),
                    ("recv_req_arg", 0),
                    ("send_ready", 1),
                ]),
                // req occupied, process claims it this cycle: the
                // bypass ready must still be 0 (refill bubble).
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 30),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 30),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 0),
                    ("recv_req_arg", 0),
                    ("send_ready", 1),
                ]),
            ],
        ),
        (
            "break_slot_equation",
            Mutations {
                break_slot_equation: true,
                ..Default::default()
            },
            vec![
                // out set and consumed in the same ONCE.
                stim_cycle(&[
                    ("recv_req_valid", 1),
                    ("recv_req_arg", 10),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 0),
                    ("recv_req_arg", 0),
                    ("send_ready", 1),
                ]),
                stim_cycle(&[
                    ("recv_req_valid", 0),
                    ("recv_req_arg", 0),
                    ("send_ready", 1),
                ]),
            ],
        ),
    ];
    for (name, mutations, stim) in cases {
        let cl = incr_cl(&stim);
        // Unmutated passes.
        let good = emit(&stdlib_sources(), &EmitConfig::new("IncrStage")).unwrap();
        if let Some(run) = run_verilator(&format!("mut-{name}-good"), &good, &stim, &incr_probes())
        {
            compare(name, &cl, &run.obs)
                .unwrap_or_else(|e| panic!("{name}: unmutated must pass: {e}"));
        } else {
            eprintln!("SKIP mutation {name}: Verilator absent");
            continue;
        }
        // Mutated must diverge.
        let mut cfg = EmitConfig::new("IncrStage");
        cfg.mutations = mutations;
        let bad = emit(&stdlib_sources(), &cfg).unwrap();
        assert!(
            bad.sv.contains("MUTATED"),
            "{name}: mutated emission must be labeled"
        );
        // The refill-bubble mutation is deliberately circular
        // combinational logic; allow Verilator to iterate it.
        let run = run_verilator_mutation(
            &format!("mut-{name}-bad"),
            &bad,
            &stim,
            &incr_probes(),
            &["-Wno-UNOPTFLAT", "-Wno-ALWCOMBORDER"],
        )
        .expect("verilator present (checked above)");
        match run {
            // Caught by a live fault assertion before any
            // observable divergence (e.g. break_refill_bubble
            // trips slot_set).
            Err(e) => eprintln!("mutation {name}: caught by assertion: {e}"),
            Ok(run) => match compare(name, &cl, &run.obs) {
                Ok(()) => panic!("{name}: mutation was NOT caught by the fixture"),
                Err(e) => eprintln!("mutation {name}: caught: {e}"),
            },
        }
    }
}

// ------------------------- FST leaf diff (wellen) -------------------------

#[test]
fn fst_leaf_diff_incr() {
    let seed = 0xF57_001B;
    let stim = incr_stimulus(seed, 120);
    let cl = incr_cl(&stim);
    let emitted = emit(&stdlib_sources(), &EmitConfig::new("IncrStage")).unwrap();
    let run = match run_verilator("fst-incr", &emitted, &stim, &incr_probes()) {
        Some(r) => r,
        None => {
            eprintln!("SKIP fst_leaf_diff_incr: Verilator absent");
            return;
        }
    };
    compare("fst-incr", &cl, &run.obs).unwrap();
    let fst = run.dir.join("wave.fst");
    assert!(fst.exists(), "Verilator --trace-fst must produce wave.fst");
    let mut wave = wellen::simple::read(&fst).expect("wellen reads Verilator FST");
    let times: Vec<u64> = wave.time_table().to_vec();
    let timescale = wave.hierarchy().timescale();
    // TB: cycle N sampled at t = 14 + 10N ns.
    let ns_factor: u64 = match timescale {
        Some(ts) => {
            let per_ns = match ts.unit {
                wellen::TimescaleUnit::PicoSeconds => 1000,
                wellen::TimescaleUnit::NanoSeconds => 1,
                _ => 1,
            };
            per_ns / (ts.factor as u64).max(1)
        }
        None => 1,
    };
    let vars: Vec<wellen::VarRef> = wave.hierarchy().all_vars().collect();
    let mut leaves: BTreeMap<String, wellen::SignalRef> = BTreeMap::new();
    for v in &vars {
        let var = &wave.hierarchy()[*v];
        leaves.insert(var.full_name(wave.hierarchy()), var.signal_ref());
    }
    eprintln!(
        "fst-incr: {} leaves, timescale {:?}",
        leaves.len(),
        timescale
    );
    assert!(leaves.len() > 20, "FST leaf count");
    let check_leaves = [
        ("TOP.tb.dut.val_q", "val_q"),
        ("TOP.tb.dut.req_valid_v", "req_valid_v"),
        ("TOP.tb.dut.out_valid_v", "out_valid_v"),
        ("TOP.tb.recv_req_ready", "recv_req_ready"),
    ];
    let sigs: Vec<wellen::SignalRef> = check_leaves
        .iter()
        .map(|(leaf, _)| {
            *leaves.get(*leaf).unwrap_or_else(|| {
                panic!(
                    "FST leaf {leaf} missing; have {:?}",
                    leaves.keys().collect::<Vec<_>>()
                )
            })
        })
        .collect();
    wave.load_signals(&sigs);
    for ((leaf, key), sig_ref) in check_leaves.iter().zip(&sigs) {
        let sig = wave.get_signal(*sig_ref).expect("signal loaded");
        let changes: Vec<(u64, String)> = sig
            .iter_changes()
            .map(|(idx, val)| {
                (
                    times[idx as usize],
                    val.to_bit_string().expect("bit-vector value"),
                )
            })
            .collect();
        for (cycle, obs) in cl.iter().enumerate() {
            let t = (14 + 10 * cycle as u64) * ns_factor;
            // Value at time t: last change at or before t.
            let mut cur: Option<&String> = None;
            for (ct, cv) in &changes {
                if *ct <= t {
                    cur = Some(cv);
                } else {
                    break;
                }
            }
            let bits = cur.unwrap_or_else(|| panic!("{leaf}: no value at cycle {cycle}"));
            assert!(
                !bits.contains(['x', 'z', 'X', 'Z']),
                "{leaf} cycle {cycle}: X/Z in FST value {bits}"
            );
            let value = u128::from_str_radix(bits, 2)
                .unwrap_or_else(|_| panic!("{leaf}: bad bit string {bits}"));
            assert_eq!(
                hx(value),
                norm_hex(&obs[*key]),
                "FST leaf {leaf} cycle {cycle} vs CL {key}"
            );
        }
    }
    eprintln!(
        "fst-incr: {} leaves x {} cycles match CL",
        check_leaves.len(),
        cl.len()
    );
}

// ------------------------- blackbox shell -------------------------

#[test]
fn blackbox_shell() {
    let emitted =
        emit(&fixture_sources(), &EmitConfig::new("ExtBlackbox")).expect("blackbox emission");
    assert!(emitted.shapes.contains("blackbox-shell"));
    assert_eq!(emitted.ports.len(), 2);
    assert!(emitted.sv.contains("assign recv_ready = 1'b0;"));
    assert!(emitted.sv.contains("assign send_valid = 1'b0;"));
    // The shell must elaborate standalone under Verilator lint.
    if let Some(verilator) = find_tool("RATCHET_SV_VERILATOR", "verilator") {
        let dir = work_dir("blackbox");
        std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
        let mut cmd = Command::new(&verilator);
        cmd.current_dir(&dir).args([
            "--lint-only",
            "-Wall",
            "-Wno-DECLFILENAME",
            "--top-module",
            &emitted.module_name,
            "dut.sv",
        ]);
        if let Ok(root) = std::env::var("VERILATOR_ROOT") {
            cmd.env("VERILATOR_ROOT", root);
        }
        let out = cmd.output().expect("verilator lint");
        assert!(
            out.status.success(),
            "blackbox lint failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    } else {
        eprintln!("SKIP blackbox lint: Verilator absent");
    }
}

// ------------------- corpus emission + shape ledger -------------------

#[test]
fn corpus_emission_and_shapes() {
    let cfgs: Vec<(&str, EmitConfig)> = vec![
        (
            "BypassQueueCL",
            EmitConfig::new("BypassQueueCL")
                .type_param("T", "u64")
                .const_param("N", 4),
        ),
        (
            "PipeQueueCL",
            EmitConfig::new("PipeQueueCL")
                .type_param("T", "u64")
                .const_param("N", 4),
        ),
        (
            "NormalQueueCL",
            EmitConfig::new("NormalQueueCL")
                .type_param("T", "u64")
                .const_param("N", 4),
        ),
        ("IncrStage", EmitConfig::new("IncrStage")),
        (
            "DelayPipeDeqCL",
            EmitConfig::new("DelayPipeDeqCL")
                .type_param("T", "u64")
                .const_param("D", 3)
                .field_len("slots", 3),
        ),
        (
            "DelayPipeDeq0CL",
            EmitConfig::new("DelayPipeDeq0CL").type_param("T", "u64"),
        ),
        (
            "DelayPipeSendCL",
            EmitConfig::new("DelayPipeSendCL")
                .type_param("T", "u64")
                .const_param("D", 3)
                .field_len("slots", 3),
        ),
        (
            "DelayPipeSend0CL",
            EmitConfig::new("DelayPipeSend0CL").type_param("T", "u64"),
        ),
        (
            "ArbiterCL",
            EmitConfig::new("ArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("req", 3)
                .config_value("policy", "ArbPolicy::RoundRobin"),
        ),
        (
            "SourceCL",
            EmitConfig::new("SourceCL")
                .config_value("base", "100")
                .config_value("limit", "25"),
        ),
        (
            "FetchCL",
            EmitConfig::new("FetchCL").config_value("imem", "1968'h0"),
        ),
        ("DecodeCL", EmitConfig::new("DecodeCL")),
        ("ExecuteCL", EmitConfig::new("ExecuteCL")),
    ];
    let mut all_shapes = std::collections::BTreeSet::new();
    for (name, cfg) in &cfgs {
        let emitted =
            emit(&stdlib_sources(), cfg).unwrap_or_else(|e| panic!("{name} emission: {e}"));
        assert!(emitted
            .sv
            .contains("always_ff @(posedge clk or posedge rst)"));
        assert!(emitted.shapes.contains("async-reset"));
        assert!(emitted.shapes.contains("slot-equation"));
        all_shapes.extend(emitted.shapes.iter().cloned());
        eprintln!(
            "corpus {name}: schedule={:?} shapes={} cost_sites={}",
            emitted.schedule,
            emitted.shapes.len(),
            emitted.cost_report.sites.len()
        );
    }
    // Hierarchy is a named P2 hole, never a silent skip.
    let err = emit(&stdlib_sources(), &EmitConfig::new("TopCL"))
        .expect_err("TopCL hierarchy must be rejected in P1");
    assert!(
        err.to_string().contains("P2"),
        "TopCL error names P2: {err}"
    );
    // D1 decision (2026-12-25): SinkCL is synth-marked
    // (64-entry capture log, capacity readiness-enforced).
    let sink = emit(&stdlib_sources(), &EmitConfig::new("SinkCL"))
        .expect("SinkCL synth emission");
    assert!(sink.sv.contains("module SinkCL"), "SinkCL module emitted");
    eprintln!(
        "corpus shapes exercised ({}): {:?}",
        all_shapes.len(),
        all_shapes
    );
}

#[test]
fn equiv_fixture_checked_signed() {
    // Regression for the fuzz-found checked-arithmetic signed
    // literal bug: negative in-range checked_sub results must
    // not read as overflow.
    let seed = 0xC4EC_0020;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let directed: [i32; 8] = [
        0,
        -1,
        2000000000,
        -2000000000,
        i32::MAX,
        i32::MIN,
        147483647,
        -147483648,
    ];
    for v in directed {
        stim.push(stim_cycle(&[
            ("recv_valid", 1),
            ("recv_arg", v as u32 as u128),
            ("send_ready", 1),
        ]));
    }
    for _ in 0..200 {
        stim.push(stim_cycle(&[
            ("recv_valid", rng.bit(70) as u128),
            ("recv_arg", rng.next() as u32 as u128),
            ("send_ready", rng.bit(70) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let comp = sim.add(CheckedSignedStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, CheckedSignedStage::recv_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["recv_valid"] == "1";
        let arg = u32::from_str_radix(&cyc["recv_arg"], 16).unwrap() as i32;
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "recv_ready", prod.rdy() as u128);
            if valid {
                prod.try_call(arg);
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "acc_q", comp.borrow().acc as u128);
        cl.push(o);
    }
    let probes = vec![("acc_q".into(), "dut.acc_q".into(), 64)];
    check(
        "checked_signed_stage",
        &fixture_sources(),
        &EmitConfig::new("CheckedSignedStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_fixture_commit_counter() {
    // Pure-state commit transform regression: the commit block
    // advances `cnt` by the config step, writes Poison
    // `seeded`, and drains `aux_req` into `drained`. CL runs
    // COMMIT before the first ONCE, so cycle 0 sees cnt = 5 + 3,
    // seeded = 0x5eed + 8 (init), drained = 7 (aux slot empty at the
    // initial commit). Async reset must load that commit
    // transform of the defaults; loading the defaults themselves
    // (the break_reset_commit mutation) diverges at cycle 0.
    let seed = 0xC0FF_0021;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    // Directed prefix: fire on cycle 0 (the initial-commit
    // values are observable immediately), aux drain, stall.
    let directed: [(u64, u64, u64, u64, u64); 6] = [
        // (recv_valid, recv_arg, aux_valid, aux_arg, send_ready)
        (1, 10, 0, 0, 1),
        (1, 20, 1, 100, 1),
        (0, 0, 1, 200, 0),
        (1, 30, 0, 0, 0),
        (1, 40, 1, 300, 1),
        (0, 0, 0, 0, 1),
    ];
    for (rv, ra, av, aa, sr) in directed {
        stim.push(stim_cycle(&[
            ("recv_valid", rv as u128),
            ("recv_arg", ra as u128),
            ("aux_recv_valid", av as u128),
            ("aux_recv_arg", aa as u128),
            ("send_ready", sr as u128),
        ]));
    }
    for _ in 0..220 {
        stim.push(stim_cycle(&[
            ("recv_valid", rng.bit(70) as u128),
            ("recv_arg", rng.range(1000) as u128),
            ("aux_recv_valid", rng.bit(50) as u128),
            ("aux_recv_arg", rng.range(1000) as u128),
            ("send_ready", rng.bit(70) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let comp = sim.add(CommitCounterStage::construct(3));
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, CommitCounterStage::recv_ref());
    let prod_id = sim.declare_external(&prod);
    let mut aux_prod = Caller::unbound();
    bind(&mut aux_prod, &comp, CommitCounterStage::aux_recv_ref());
    let aux_id = sim.declare_external(&aux_prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let recv_valid = cyc["recv_valid"] == "1";
        let recv_arg: u64 = u64::from_str_radix(&cyc["recv_arg"], 16).unwrap();
        let aux_valid = cyc["aux_recv_valid"] == "1";
        let aux_arg: u64 = u64::from_str_radix(&cyc["aux_recv_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "recv_ready", prod.rdy() as u128);
            if recv_valid {
                prod.try_call(recv_arg);
            }
        };
        let o2 = obs.clone();
        let mut aux_part = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "aux_recv_ready", aux_prod.rdy() as u128);
            if aux_valid {
                aux_prod.try_call(aux_arg);
            }
        };
        sim.tick_parts(&mut [
            (prod_id, &mut part as &mut dyn FnMut()),
            (aux_id, &mut aux_part as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "cnt_q", comp.borrow().cnt as u128);
        obs_put(&mut o, "acc_q", comp.borrow().acc as u128);
        obs_put(&mut o, "drained_q", comp.borrow().drained as u128);
        obs_put(&mut o, "seeded_q", comp.borrow().seeded.get() as u128);
        obs_put(
            &mut o,
            "seeded_init_q",
            comp.borrow().seeded.is_init() as u128,
        );
        cl.push(o);
    }
    // Cycle 0 is the initial-commit observation: cnt already
    // advanced, seeded already initialized, drained untouched.
    assert_eq!(cl[0]["cnt_q"], hx(8));
    assert_eq!(cl[0]["seeded_q"], hx(0x5eed + 8));
    assert_eq!(cl[0]["seeded_init_q"], hx(1));
    assert_eq!(cl[0]["drained_q"], hx(7));
    let probes = vec![
        ("cnt_q".into(), "dut.cnt_q".into(), 32),
        ("acc_q".into(), "dut.acc_q".into(), 64),
        ("drained_q".into(), "dut.drained_q".into(), 64),
        ("seeded_q".into(), "dut.seeded_q".into(), 64),
        ("seeded_init_q".into(), "dut.seeded_init_q".into(), 1),
    ];
    let cfg = EmitConfig::new("CommitCounterStage").config_value("step", "3");
    let emitted = check(
        "commit_counter_stage",
        &fixture_sources(),
        &cfg,
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert!(emitted.shapes.contains("commit-reset-comb"));
    assert!(emitted.sv.contains("always_comb begin : reset_phase"));
    assert!(emitted.sv.contains("cnt_q <= cnt_rd;"));
    assert!(emitted.sv.contains("seeded_init_q <= seeded_init_rd;"));

    // Pre-fix behavior (reset loads defaults) must diverge at
    // cycle 0. Assertions are undefined for the mutated run so
    // the divergence is observed as values, not as the Poison
    // init assertion the uninitialized `seeded` would trip.
    let mut bad_cfg = cfg.clone();
    bad_cfg.mutations = Mutations {
        break_reset_commit: true,
        ..Default::default()
    };
    let bad = emit(&fixture_sources(), &bad_cfg).unwrap();
    assert!(bad.sv.contains("MUTATED"));
    assert!(!bad.sv.contains("always_comb begin : reset_phase"));
    if let Some(run) = run_verilator_extra(
        "commit-counter-mutated",
        &bad,
        &stim,
        &probes,
        &["-URATCHET_SV_ASSERT"],
    ) {
        match compare("commit_counter_stage (break_reset_commit)", &cl, &run.obs) {
            Ok(()) => panic!("break_reset_commit mutation was NOT caught by the fixture"),
            Err(e) => {
                assert!(
                    e.contains("cycle 0"),
                    "mutation must diverge at cycle 0: {e}"
                );
                eprintln!("mutation break_reset_commit: caught: {e}");
            }
        }
    } else {
        eprintln!("SKIP break_reset_commit mutation: Verilator absent");
        assert!(!require_tools());
    }
}

#[test]
fn commit_caller_rejected_and_no_commit_no_reset_comb() {
    // A caller interface used in #[commit] is a CL phase
    // violation and cannot be reset-lowered (it would multi-drive
    // the caller port group from the reset comb): named error.
    let src = r#"
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(synth)]
pub struct CommitCallerStage {
    #[state(default = 0)]
    pub cnt: u32,
    #[caller]
    pub send: Caller<u64, ()>,
}
impl CommitCallerStage {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl CommitCallerStage {
    #[commit]
    pub fn up(&mut self) {
        self.cnt += 1;
        let _ = self.send.try_call(1);
    }
}
"#;
    let err = emit(
        &[SourceFile::new("commit_caller.rs", src)],
        &EmitConfig::new("CommitCallerStage"),
    )
    .expect_err("caller in #[commit] must be rejected");
    assert!(
        err.to_string().contains("phase rule"),
        "error names the phase rule: {err}"
    );
    // No commit blocks: no reset comb, defaults are reset values.
    let emitted = emit(&fixture_sources(), &EmitConfig::new("HelperStage")).unwrap();
    assert!(!emitted.shapes.contains("commit-reset-comb"));
    assert!(!emitted.sv.contains("always_comb begin : reset_phase"));
}

// ------------------- P3 hole shapes -------------------

#[test]
fn equiv_fixture_hole_stage() {
    // consume-before-set + drain-before-push + next-peek +
    // tuple-struct-value. Directed prefix fills the slot and the
    // batch, then replaces/flushes against the full structures:
    // derived ready must stay high (freed-before-set exclusion).
    let seed = 0x401E_57A6;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let directed: [(bool, u128, bool, u128, bool, u128, bool); 6] = [
        (true, 10, true, 100, true, 1, true),
        (true, 20, true, 200, false, 0, true),
        (true, 30, true, 300, true, 2, false),
        (false, 0, false, 0, false, 0, true),
        (true, 40, true, 400, true, 3, true),
        (true, 50, false, 0, false, 0, true),
    ];
    for (rv, rarg, fv, farg, bv, barg, sr) in directed {
        stim.push(stim_cycle(&[
            ("replace_valid", rv as u128),
            ("replace_arg", rarg),
            ("flush_push_valid", fv as u128),
            ("flush_push_arg", farg),
            ("set_bonus_valid", bv as u128),
            ("set_bonus_arg", barg),
            ("send_ready", sr as u128),
        ]));
    }
    for _ in 0..200 {
        stim.push(stim_cycle(&[
            ("replace_valid", rng.bit(65) as u128),
            ("replace_arg", rng.range(1000) as u128),
            ("flush_push_valid", rng.bit(55) as u128),
            ("flush_push_arg", rng.range(1000) as u128),
            ("set_bonus_valid", rng.bit(45) as u128),
            ("set_bonus_arg", rng.range(50) as u128),
            ("send_ready", rng.bit(70) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let comp = sim.add(HoleStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut p_replace = Caller::unbound();
    let mut p_flush = Caller::unbound();
    let mut p_bonus = Caller::unbound();
    bind(&mut p_replace, &comp, HoleStage::replace_ref());
    bind(&mut p_flush, &comp, HoleStage::flush_push_ref());
    bind(&mut p_bonus, &comp, HoleStage::set_bonus_ref());
    let replace_id = sim.declare_external(&p_replace);
    let flush_id = sim.declare_external(&p_flush);
    let bonus_id = sim.declare_external(&p_bonus);
    sim.elaborate().expect("elaborate");
    let get = |cyc: &BTreeMap<String, String>, k: &str| -> u64 {
        u64::from_str_radix(&cyc[k], 16).unwrap()
    };
    let mut cl = Vec::new();
    for cyc in &stim {
        let (rv, rarg) = (get(cyc, "replace_valid") == 1, get(cyc, "replace_arg"));
        let (fv, farg) = (
            get(cyc, "flush_push_valid") == 1,
            get(cyc, "flush_push_arg"),
        );
        let (bv, barg) = (get(cyc, "set_bonus_valid") == 1, get(cyc, "set_bonus_arg"));
        let ready = get(cyc, "send_ready") == 1;
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut f_replace = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "replace_ready", p_replace.rdy() as u128);
            if rv {
                let old = p_replace.try_call(rarg).expect("replace ready");
                let packed = match old {
                    Some(v) => (1u128 << 64) | v as u128,
                    None => 0,
                };
                obs_put(&mut o, "replace_ret", packed);
            }
        };
        let o2 = obs.clone();
        let mut f_flush = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "flush_push_ready", p_flush.rdy() as u128);
            if fv {
                let sum = p_flush.try_call(farg).expect("flush ready");
                obs_put(&mut o, "flush_push_ret", sum as u128);
            }
        };
        let o3 = obs.clone();
        let mut f_bonus = || {
            let mut o = o3.borrow_mut();
            obs_put(&mut o, "set_bonus_ready", p_bonus.rdy() as u128);
            if bv {
                p_bonus.try_call(barg);
            }
        };
        sim.tick_parts(&mut [
            (replace_id, &mut f_replace as &mut dyn FnMut()),
            (flush_id, &mut f_flush as &mut dyn FnMut()),
            (bonus_id, &mut f_bonus as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "req_valid_v", comp.borrow().req.valid() as u128);
        if comp.borrow().req.valid() {
            obs_put(&mut o, "req_payload_v", comp.borrow().req.peek() as u128);
        }
        obs_put(&mut o, "batch_count_v", comp.borrow().batch.len() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
        ("req_payload_v".into(), "dut.req_payload_v".into(), 64),
        ("batch_count_v".into(), "dut.batch_count_v".into(), 4),
    ];
    let emitted = check(
        "hole_stage",
        &fixture_sources(),
        &EmitConfig::new("HoleStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    for shape in [
        "consume-before-set",
        "drain-before-push",
        "next-peek",
        "tuple-struct-value",
    ] {
        assert!(emitted.shapes.contains(shape), "shape {shape} exercised");
    }
}

#[test]
fn equiv_fixture_int_stage() {
    // `!` on u32/i32/u64 is bitwise (~), and the bit-count family
    // returns u32 counts. Directed values carry high bits so a
    // logical-not lowering (1-bit result) diverges immediately.
    let seed = 0x1A7_57A6;
    let mut rng = Rng::new(seed);
    let directed: [u64; 10] = [
        0,
        1,
        0x8000_0000,
        0xffff_ffff,
        0x8000_0000_0000_0000,
        0xffff_ffff_ffff_ffff,
        0x0123_4567_89ab_cdef,
        0x5555_5555_5555_5555,
        0x0000_0000_ffff_0000,
        0x8000_0000_0000_0001,
    ];
    let mut stim = Vec::new();
    for v in directed {
        stim.push(stim_cycle(&[
            ("eval_valid", 1),
            ("eval_arg", v as u128),
            ("send_ready", 1),
        ]));
    }
    for _ in 0..160 {
        stim.push(stim_cycle(&[
            ("eval_valid", rng.bit(80) as u128),
            ("eval_arg", rng.next() as u128),
            ("send_ready", rng.bit(75) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let comp = sim.add(IntStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, IntStage::eval_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["eval_valid"] == "1";
        let arg = u64::from_str_radix(&cyc["eval_arg"], 16).unwrap();
        let ready = cyc["send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut f = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "eval_ready", prod.rdy() as u128);
            if valid {
                prod.try_call(arg);
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut f as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "acc_q", comp.borrow().acc as u128);
        cl.push(o);
    }
    let probes = vec![("acc_q".into(), "dut.acc_q".into(), 64)];
    let emitted = check(
        "int_stage",
        &fixture_sources(),
        &EmitConfig::new("IntStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert!(emitted.shapes.contains("bit-count"));
    assert!(emitted.shapes.contains("bitwise"));
    // The lowering itself: bitwise not present, and no logical
    // not applied to a wide operand (the `!(v == 0)` flag is the
    // only logical not, on a comparison).
    assert!(emitted.sv.contains("(~("), "bitwise not lowering");
}

// ------------------- blackbox shell completeness -------------------

#[test]
fn blackbox_shell_completeness() {
    // Family callee with guard + return data, caller array with
    // two sites (rdy + try_call), and a zero-site forwarded
    // caller: shell groups must match synth naming/forms.
    let src = vec![SourceFile::new(
        "bb.rs",
        r#"
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(blackbox)]
pub struct ExtFam {
    #[pending(vis = bypass)]
    pub req: Vec<Pending<u64>>,
    #[caller]
    pub send: [Caller<u64, u32>; 2],
    #[caller]
    pub fwd: Caller<u64, ()>,
}
impl ExtFam {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl ExtFam {
    #[callee(family, vis = bypass, rdy = self.req[idx].valid())]
    pub fn recv(&mut self, idx: usize, v: u64) -> u32 {
        self.req[idx].set(v);
        idx as u32
    }
    #[once]
    pub fn forward(&mut self) {
        if self.send[0].rdy() {
            let _ = self.send[1].try_call(7);
        }
    }
}
"#,
    )];
    let cfg = EmitConfig::new("ExtFam").field_len("req", 3);
    let emitted = emit(&src, &cfg).expect("blackbox family emission");
    let groups: Vec<(&str, PortKind, bool)> = emitted
        .ports
        .iter()
        .map(|g| (g.prefix.as_str(), g.kind, g.rdy_only))
        .collect();
    assert_eq!(
        groups,
        vec![
            ("recv_0", PortKind::Callee, false),
            ("recv_1", PortKind::Callee, false),
            ("recv_2", PortKind::Callee, false),
            ("send_0_s0", PortKind::Caller, true),
            ("send_1_s0", PortKind::Caller, true),
            ("send_0_s1", PortKind::Caller, false),
            ("send_1_s1", PortKind::Caller, false),
        ],
        "shell groups (zero-site fwd is forwarded: no group)"
    );
    assert!(emitted.shapes.contains("blackbox-caller-sites"));
    assert!(emitted.sv.contains("caller send site s0: rdy in forward"));
    assert!(emitted
        .sv
        .contains("caller send site s1: try_call in forward"));
    // Return data widths ride the groups.
    assert!(emitted.ports.iter().all(|g| g.ret_width == 32));
    // Stub drives callee ready/ret and caller valid/arg, but a
    // rdy-only site has no valid to stub.
    assert!(emitted.sv.contains("assign recv_0_ready = 1'b0;"));
    assert!(emitted.sv.contains("assign send_0_s1_valid = 1'b0;"));
    assert!(!emitted.sv.contains("send_0_s0_valid"));
}

#[test]
fn sugar_rejected_and_repeated_site_noted() {
    // Assignment sugar: emitter rejects by the CL name.
    let src = vec![SourceFile::new(
        "sugar.rs",
        r#"
use ratchet::{cl_component, cl_impl, Next, Pending};
#[cl_component(synth)]
pub struct SugarSlot {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl SugarSlot { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl SugarSlot {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req = v; }
}
#[cl_component(synth)]
pub struct SugarNext {
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl SugarNext { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl SugarNext {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() { self.acc_next = self.req.consume(); }
    }
}
"#,
    )];
    let e = emit(&src, &EmitConfig::new("SugarSlot")).unwrap_err();
    assert!(
        e.0.contains("direct assignment to #[pending] field `req`; use set()"),
        "{e}"
    );
    let e = emit(&src, &EmitConfig::new("SugarNext")).unwrap_err();
    assert!(
        e.0.contains("direct assignment to #[next] field `acc_next`; use set()"),
        "{e}"
    );

    // Repeated textual caller site (loop instances): one port
    // group per instance, shape + note visibility, no
    // exclusivity assertion.
    let src = vec![SourceFile::new(
        "rep.rs",
        r#"
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(synth)]
pub struct RepStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}
impl RepStage { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl RepStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let mut i = 0u32;
            while i < 2 {
                if self.send.try_call(self.req.peek() + i as u64).is_some() {
                    break;
                }
                i += 1;
            }
            self.req.consume();
        }
    }
}
"#,
    )];
    let emitted = emit(&src, &EmitConfig::new("RepStage")).expect("repeated site emission");
    assert!(emitted.shapes.contains("caller-site-repeated"));
    assert!(
        emitted
            .notes
            .iter()
            .any(|n| n.contains("each instance has its own port group")),
        "notes: {:?}",
        emitted.notes
    );
    assert!(!emitted.sv.contains("caller_exclusive"));
    let prefixes: Vec<&str> = emitted
        .ports
        .iter()
        .filter(|g| g.kind == PortKind::Caller)
        .map(|g| g.prefix.as_str())
        .collect();
    assert_eq!(prefixes, ["send_s0", "send_s1"]);
}
