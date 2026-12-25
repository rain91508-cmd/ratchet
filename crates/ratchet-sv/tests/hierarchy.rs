//! CL-vs-SV equivalence for hierarchy emission (SV P2).
//!
//! Designs: stdlib `TopCL` (forwarded deq), stdlib
//! `TopPipelineCL` with the retire sink externalized (and, since
//! the D1 decision, also instantiated)
//! (retire becomes a top Caller port group, status a feedthrough
//! pair), and fixture designs for caller-array/family fan-in, a
//! blackbox child (lint only — the shell body is external), and a
//! mixed core+children component with a shared instance.
//!
//! Same stimulus drives the CL model and the generated SV
//! (Verilator primary, Icarus secondary); per cycle the compared
//! observations are top port transfers and hierarchical internal
//! probes (`dut.fetch.pc_q`, ...). Tool discovery and SKIP
//! semantics match `equivalence.rs`: absent tools print an
//! explicit SKIP line, `RATCHET_SV_REQUIRE_TOOLS=1` makes absence
//! a failure, emission-only tests always run.

use ratchet::{bind, cl_component, cl_impl, Caller, Pending, Sim};
use ratchet_stdlib::elastic::BufferValidReadyCL;
use ratchet_stdlib::pipeline::{demo_program, Instr, Op, RetirePkt, TopPipelineCL};
use ratchet_stdlib::TopCL;
use ratchet_sv::{
    emit, emit_design, DesignConfig, EmitConfig, EmittedDesign, PortKind, SourceFile,
};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

#[allow(dead_code)]
mod fixtures {
    include!("fixtures/hierarchy_fixtures.rs");
}
use fixtures::*;

const LIB_SRC: &str = include_str!("../../ratchet-stdlib/src/lib.rs");
const PIPE_SRC: &str = include_str!("../../ratchet-stdlib/src/pipeline.rs");
const ELASTIC_SRC: &str = include_str!("../../ratchet-stdlib/src/elastic.rs");
const FIX_SRC: &str = include_str!("fixtures/hierarchy_fixtures.rs");

fn stdlib_sources() -> Vec<SourceFile> {
    vec![
        SourceFile::new("lib.rs", LIB_SRC),
        SourceFile::new("pipeline.rs", PIPE_SRC),
    ]
}

fn fixture_sources() -> Vec<SourceFile> {
    vec![SourceFile::new("hierarchy_fixtures.rs", FIX_SRC)]
}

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

/// Generated TB: edge-aligned reset before cycle 0 (D9b); a
/// stimulus entry `rst=1` re-asserts reset for that cycle
/// (async reset clears registers at cycle start, matching a CL
/// `tick_reset` cycle).
fn gen_tb(design: &EmittedDesign, stim: &Stim, probes: &[Probe]) -> String {
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk;\n    logic rst;\n");
    for g in &design.ports {
        let p = &g.prefix;
        tb.push_str(&format!("    logic {p}_valid;\n    logic {p}_ready;\n"));
        if g.arg_width > 0 {
            tb.push_str(&format!("    logic [{}:0] {p}_arg;\n", g.arg_width - 1));
        }
        if g.ret_width > 0 {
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
        if g.rdy_only {
            tb.push_str(&format!(",\n        .{p}_ready({p}_ready)"));
            continue;
        }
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
    tb.push_str("\n    );\n");
    let mut disp: Vec<(String, String)> = Vec::new();
    for g in &design.ports {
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
    tb.push_str("        #5 clk = 1'b1;\n        #5 clk = 1'b0;\n        rst = 1'b0;\n");
    for (cycle, cyc_stim) in stim.iter().enumerate() {
        let rst = cyc_stim.get("rst").map(|s| s.as_str()).unwrap_or("0");
        tb.push_str(&format!("        rst = 1'b{rst};\n"));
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

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-sv-hier-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_verilator(
    name: &str,
    design: &EmittedDesign,
    stim: &Stim,
    probes: &[Probe],
) -> Option<Vec<Obs>> {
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

fn run_icarus(
    name: &str,
    design: &EmittedDesign,
    stim: &Stim,
    probes: &[Probe],
) -> Option<Vec<Obs>> {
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
    std::fs::write(dir.join("dut.sv"), &design.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(design, stim, probes)).unwrap();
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

/// Emit + run both tools + compare. Returns (design, SV obs from
/// whichever tool ran, for sequence assertions).
fn check(
    name: &str,
    sources: &[SourceFile],
    cfg: &DesignConfig,
    stim: &Stim,
    probes: &[Probe],
    cl: &[Obs],
    seed: u64,
) -> (EmittedDesign, Option<Vec<Obs>>) {
    let design =
        emit_design(sources, cfg).unwrap_or_else(|e| panic!("{name}: emission failed: {e}"));
    let mut verilator_status = "skip";
    let mut sv_obs = None;
    if let Some(obs) = run_verilator(name, &design, stim, probes) {
        compare(name, cl, &obs).unwrap_or_else(|e| panic!("{e}"));
        verilator_status = "ok";
        sv_obs = Some(obs);
    }
    let mut icarus_status = "skip";
    if let Some(obs) = run_icarus(name, &design, stim, probes) {
        compare(&format!("{name} (icarus)"), cl, &obs).unwrap_or_else(|e| panic!("{e}"));
        icarus_status = "ok";
        if sv_obs.is_none() {
            sv_obs = Some(obs);
        }
    }
    eprintln!(
        "hier-equiv {name}: {} cycles seed={seed:#x} verilator={verilator_status} icarus={icarus_status} modules={:?} ports={:?} shapes={}",
        stim.len(),
        design.modules,
        design
            .ports
            .iter()
            .map(|p| p.prefix.clone())
            .collect::<Vec<_>>(),
        design.shapes.len()
    );
    (design, sv_obs)
}

fn stim_cycle(pairs: &[(&str, u128)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(k, v)| (k.to_string(), hx(*v))).collect()
}

/// Ready-gated TB sink for unbound caller interfaces.
#[cl_component]
pub struct U64Sink {
    #[pending]
    pub req: Pending<u64>,
    #[state(default = true)]
    pub ready: bool,
    #[state(default = 0)]
    pub count: u64,
}
impl U64Sink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl U64Sink {
    #[callee(rdy = self.ready)]
    pub fn recv(&mut self, msg: u64) {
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

// ------------------------- TopCL -------------------------

#[test]
fn hier_topcl_forwarded_deq() {
    let seed = 0x709C_0001;
    let mut rng = Rng::new(seed);
    let cycles = 160;
    let mut stim = Vec::new();
    for _ in 0..cycles {
        stim.push(stim_cycle(&[("send_valid", rng.bit(70) as u128)]));
    }
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 100, 25);
    let send = top.borrow().send.clone();
    let send_id = sim.declare_external(&send);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["send_valid"] == "1";
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "send_ready", send.rdy() as u128);
            if valid {
                if let Some(v) = send.try_call(()) {
                    obs_put(&mut o, "send_ret", v as u128);
                }
            }
        };
        sim.tick_parts(&mut [(send_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(
            &mut o,
            "source_cur_q",
            top.borrow().source.borrow().cur as u128,
        );
        obs_put(
            &mut o,
            "stage_val_q",
            top.borrow().stage.borrow().val as u128,
        );
        obs_put(
            &mut o,
            "queue_count_q",
            top.borrow().queue.borrow().count as u128,
        );
        cl.push(o);
    }
    let probes = vec![
        ("source_cur_q".into(), "dut.source.cur_q".into(), 64),
        ("stage_val_q".into(), "dut.stage.val_q".into(), 64),
        ("queue_count_q".into(), "dut.queue.count_q".into(), 32),
    ];
    let cfg = DesignConfig::new("TopCL").instance(
        "source",
        EmitConfig::new("SourceCL")
            .config_value("base", "100")
            .config_value("limit", "25"),
    );
    let (design, _) = check("topcl", &stdlib_sources(), &cfg, &stim, &probes, &cl, seed);
    // Forwarded deq plus the queue's unbound peek callee.
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["send", "queue_peek"]);
    assert_eq!(design.ports[0].kind, PortKind::Callee);
    assert!(design.shapes.contains("forwarded-interface"));
    assert!(design.shapes.contains("child-instance"));
}

// ------------------- BufferValidReadyCL (tranche) -------------------

#[test]
fn hier_buffer_valid_ready() {
    // Tranche block that is a composition: PipeValid -> PipeReady,
    // forwarded enq/deq/peek. Closes the corpus named-hole now
    // that hierarchy emission exists.
    let seed = 0xB0FF_0001;
    let mut rng = Rng::new(seed);
    let cycles = 190;
    let mut stim = Vec::new();
    let mut arg = 0u128;
    for c in 0..cycles {
        let enq_valid = if c < 6 { true } else { rng.bit(70) };
        if enq_valid {
            arg += 1;
        }
        stim.push(stim_cycle(&[
            ("enq_valid", enq_valid as u128),
            ("enq_arg", arg),
            ("deq_valid", if c < 3 { false } else { rng.bit(60) } as u128),
            ("peek_valid", rng.bit(80) as u128),
        ]));
    }
    let mut sim = Sim::new();
    let top = BufferValidReadyCL::<u64>::construct(&mut sim);
    let enq = top.borrow().enq.clone();
    let deq = top.borrow().deq.clone();
    let peek = top.borrow().peek.clone();
    let enq_id = sim.declare_external(&enq);
    let deq_id = sim.declare_external(&deq);
    let peek_id = sim.declare_external(&peek);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let (o1, o2, o3) = (obs.clone(), obs.clone(), obs.clone());
        let enq_valid = cyc["enq_valid"] == "1";
        let enq_arg: u64 = u128::from_str_radix(&cyc["enq_arg"], 16).unwrap() as u64;
        let deq_valid = cyc["deq_valid"] == "1";
        let peek_valid = cyc["peek_valid"] == "1";
        let mut p_peek = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "peek_ready", peek.rdy() as u128);
            if peek_valid {
                if let Some(v) = peek.try_call(()) {
                    obs_put(&mut o, "peek_ret", v as u128);
                }
            }
        };
        let mut p_deq = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "deq_ready", deq.rdy() as u128);
            if deq_valid {
                if let Some(v) = deq.try_call(()) {
                    obs_put(&mut o, "deq_ret", v as u128);
                }
            }
        };
        let mut p_enq = || {
            let mut o = o3.borrow_mut();
            obs_put(&mut o, "enq_ready", enq.rdy() as u128);
            if enq_valid {
                let _ = enq.try_call(enq_arg);
            }
        };
        sim.tick_parts(&mut [
            (peek_id, &mut p_peek as &mut dyn FnMut()),
            (deq_id, &mut p_deq as &mut dyn FnMut()),
            (enq_id, &mut p_enq as &mut dyn FnMut()),
        ]);
        cl.push(obs.borrow().clone());
    }
    let mut cfg = DesignConfig::new("BufferValidReadyCL");
    cfg.top.type_params.insert("T".into(), "u64".into());
    let sources = vec![
        SourceFile::new("lib.rs", LIB_SRC),
        SourceFile::new("elastic.rs", ELASTIC_SRC),
    ];
    let (design, _) = check("buffer_valid_ready", &sources, &cfg, &stim, &[], &cl, seed);
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["enq", "deq", "peek", "pipe_valid_peek"]);
}

// ------------------------- pipeline -------------------------

fn pack_retire(p: &RetirePkt) -> u128 {
    ((p.pc as u128) << 65) | (((p.result as u64) as u128) << 1) | (p.halt as u128)
}

fn pack_instr(i: &Instr) -> (u128, u32) {
    // Instr { op: enum 3 bits tag, rd u8, rs1 u8, rs2 u8,
    // imm i64, target u32 } MSB-first, 123 bits.
    let tag = match i.op {
        Op::Addi => 0u128,
        Op::Add => 1,
        Op::Sub => 2,
        Op::Div => 3,
        Op::Beq => 4,
        Op::Bne => 5,
        Op::Halt => 6,
    };
    let v = (tag << 120)
        | ((i.rd as u128) << 112)
        | ((i.rs1 as u128) << 104)
        | ((i.rs2 as u128) << 96)
        | (((i.imm as u64) as u128) << 32)
        | (i.target as u128);
    (v, 123)
}

fn imem_literal() -> String {
    let prog = demo_program();
    // [Instr; 16] packed element 0 at LSB.
    let mut acc: Vec<u8> = vec![0; (1968 + 7) / 8];
    let mut shift = 1968u32;
    for i in prog.iter().rev() {
        let (v, w) = pack_instr(i);
        shift -= w;
        for b in 0..w {
            if (v >> b) & 1 == 1 {
                let bit = shift + b;
                acc[(bit / 8) as usize] |= 1 << (bit % 8);
            }
        }
    }
    let hex: String = acc.iter().rev().map(|b| format!("{b:02x}")).collect();
    format!("1968'h{hex}")
}

const EXPECTED_TRACE: &[(u32, i64)] = &[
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

fn pipeline_cfg() -> DesignConfig {
    DesignConfig::new("TopPipelineCL")
        .externalize("sink")
        .instance(
            "fetch",
            EmitConfig::new("FetchCL").config_value("imem", &imem_literal()),
        )
}

fn pipeline_probes() -> Vec<Probe> {
    vec![
        ("fetch_pc_q".into(), "dut.fetch.pc_q".into(), 32),
        ("fetch_issued_q".into(), "dut.fetch.issued_q".into(), 64),
        (
            "fetch_stall_q".into(),
            "dut.fetch.stall_cycles_q".into(),
            64,
        ),
        (
            "decode_forwarded_q".into(),
            "dut.decode.forwarded_q".into(),
            64,
        ),
        (
            "exec_completed_q".into(),
            "dut.execute.completed_q".into(),
            64,
        ),
        ("exec_dropped_q".into(), "dut.execute.dropped_q".into(), 64),
        ("exec_div_rem_q".into(), "dut.execute.div_rem_q".into(), 32),
        ("fd_count_q".into(), "dut.fd_queue.count_q".into(), 32),
        ("de_count_q".into(), "dut.de_queue.count_q".into(), 32),
        ("exec_r1_q".into(), "dut.execute.regs_q[127:64]".into(), 64),
        ("exec_r7_q".into(), "dut.execute.regs_q[511:448]".into(), 64),
    ]
}

/// Run the CL pipeline for `cycles` ticks, with an optional
/// reset cycle at index `reset_at`. Returns observations and the
/// retire sequence observed on the sink slot per cycle.
fn pipeline_cl(cycles: usize, reset_at: Option<usize>) -> (Vec<Obs>, Stim) {
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status: Caller<(), u64> = top.borrow().status.clone();
    let status_id = sim.declare_external(&status);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    let mut stim = Vec::new();
    for cycle in 0..cycles {
        if reset_at == Some(cycle) {
            sim.tick_reset();
            let mut o = Obs::new();
            obs_put(&mut o, "execute_retire_valid", 0);
            obs_put(&mut o, "fetch_pc_q", 0);
            obs_put(&mut o, "fetch_issued_q", 0);
            obs_put(&mut o, "fetch_stall_q", 0);
            obs_put(&mut o, "decode_forwarded_q", 0);
            obs_put(&mut o, "exec_completed_q", 0);
            obs_put(&mut o, "exec_dropped_q", 0);
            obs_put(&mut o, "exec_div_rem_q", 0);
            obs_put(&mut o, "fd_count_q", 0);
            obs_put(&mut o, "de_count_q", 0);
            obs_put(&mut o, "exec_r1_q", 0);
            obs_put(&mut o, "exec_r7_q", 0);
            cl.push(o);
            stim.push(stim_cycle(&[
                ("rst", 1),
                ("execute_retire_ready", 1),
                ("status_req_valid", 1),
                ("status_ext_ready", 1),
                ("status_ext_ret", 0),
            ]));
            continue;
        }
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            if let Some(v) = status.try_call(()) {
                obs_put(&mut o, "status_req_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [(status_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        let sink = top.borrow().sink.clone();
        let fired = sink.borrow().req.valid();
        obs_put(&mut o, "execute_retire_valid", fired as u128);
        if fired {
            o.insert(
                "execute_retire_arg".into(),
                hx(pack_retire(&sink.borrow().req.peek())),
            );
        }
        let fetch = top.borrow().fetch.clone();
        let decode = top.borrow().decode.clone();
        let execute = top.borrow().execute.clone();
        obs_put(&mut o, "fetch_pc_q", fetch.borrow().pc as u128);
        obs_put(&mut o, "fetch_issued_q", fetch.borrow().issued as u128);
        obs_put(&mut o, "fetch_stall_q", fetch.borrow().stall_cycles as u128);
        obs_put(
            &mut o,
            "decode_forwarded_q",
            decode.borrow().forwarded as u128,
        );
        obs_put(
            &mut o,
            "exec_completed_q",
            execute.borrow().completed as u128,
        );
        obs_put(&mut o, "exec_dropped_q", execute.borrow().dropped as u128);
        obs_put(&mut o, "exec_div_rem_q", execute.borrow().div_rem as u128);
        obs_put(
            &mut o,
            "fd_count_q",
            top.borrow().fd_queue.borrow().count as u128,
        );
        obs_put(
            &mut o,
            "de_count_q",
            top.borrow().de_queue.borrow().count as u128,
        );
        obs_put(&mut o, "exec_r1_q", execute.borrow().regs[1] as u64 as u128);
        obs_put(&mut o, "exec_r7_q", execute.borrow().regs[7] as u64 as u128);
        // status feedthrough: the external sink returns the CL
        // retired count; status_req_ret must pass it through.
        let count = o
            .get("status_req_ret")
            .map(|s| u128::from_str_radix(s, 16).unwrap())
            .unwrap_or(0);
        stim.push(stim_cycle(&[
            ("execute_retire_ready", 1),
            ("status_req_valid", 1),
            ("status_ext_ready", 1),
            ("status_ext_ret", count),
        ]));
        cl.push(o);
    }
    (cl, stim)
}

#[test]
fn hier_pipeline_externalized_sink() {
    // Directed run: DIV stall, redirect flush, exact retire
    // sequence. Retire backpressure is not a meaningful variant:
    // execute asserts the sink always accepts, so ready is held
    // high exactly as the CL sink behaves.
    let cycles = 40;
    let (cl, stim) = pipeline_cl(cycles, None);
    let (design, sv_obs) = check(
        "pipeline",
        &stdlib_sources(),
        &pipeline_cfg(),
        &stim,
        &pipeline_probes(),
        &cl,
        0x919E,
    );
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(
        prefixes,
        vec![
            "execute_retire",
            "status_req",
            "status_ext",
            "fd_queue_peek",
            "de_queue_peek"
        ],
        "externalized sink ports plus unbound queue peeks"
    );
    assert!(design.shapes.contains("externalized-instance"));
    assert!(design.shapes.contains("feedthrough"));
    assert!(design.shapes.contains("forwarded-interface"));
    let sink = design
        .instances
        .iter()
        .find(|i| i.path == "sink")
        .expect("sink instance info");
    assert!(sink.external);
    // Retire sequence from the CL observations (and SV when a
    // tool ran): exact trace, halt last, flush of pcs 10/11.
    for (label, obs) in [("CL", Some(&cl)), ("SV", sv_obs.as_ref())] {
        let Some(obs) = obs else { continue };
        let mut trace = Vec::new();
        for o in obs.iter() {
            if o.get("execute_retire_valid").map(|s| s.as_str()) == Some("1") {
                let arg = u128::from_str_radix(&o["execute_retire_arg"], 16).unwrap();
                let pc = (arg >> 65) as u32;
                let result = ((arg >> 1) & 0xffff_ffff_ffff_ffff) as u64 as i64;
                trace.push((pc, result));
            }
        }
        assert_eq!(trace, EXPECTED_TRACE, "{label} retire trace");
    }
}

#[test]
fn hier_pipeline_reset_mid_run() {
    // Reset during the DIV stall (cycle 10), then re-run: the
    // post-reset retire sequence must match the directed trace.
    let cycles = 44;
    let (cl, stim) = pipeline_cl(cycles, Some(10));
    let (_design, sv_obs) = check(
        "pipeline-reset",
        &stdlib_sources(),
        &pipeline_cfg(),
        &stim,
        &pipeline_probes(),
        &cl,
        0x9E57,
    );
    if let Some(obs) = &sv_obs {
        let mut trace = Vec::new();
        for o in obs.iter().skip(11) {
            if o.get("execute_retire_valid").map(|s| s.as_str()) == Some("1") {
                let arg = u128::from_str_radix(&o["execute_retire_arg"], 16).unwrap();
                trace.push(((arg >> 65) as u32, ((arg >> 1) as u64) as i64));
            }
        }
        assert_eq!(trace, EXPECTED_TRACE, "SV post-reset retire trace");
    }
}

#[test]
fn hier_pipeline_sink_instantiated_without_externalize() {
    // D1 decision (2026-12-25): RetireSinkCL / TopPipelineCL
    // are synth-marked, so without externalize the sink is
    // instantiated as a child module, never dropped.
    let cfg = DesignConfig::new("TopPipelineCL").instance(
        "fetch",
        EmitConfig::new("FetchCL").config_value("imem", &imem_literal()),
    );
    let design = emit_design(&stdlib_sources(), &cfg)
        .expect("TopPipelineCL design with synth sink");
    let sink = design
        .instances
        .iter()
        .find(|i| i.path == "sink")
        .expect("sink instance present");
    assert_eq!(sink.component, "RetireSinkCL");
    assert!(!sink.external, "sink instantiated, not externalized");
    assert!(
        design.sv.contains("module RetireSinkCL"),
        "retire sink module emitted"
    );
}

// ------------------------- fixtures -------------------------

#[test]
fn hier_fan_caller_array_family_forwarding() {
    let seed = 0xFA11_0003;
    let mut rng = Rng::new(seed);
    let cycles = 200;
    let mut stim = Vec::new();
    for _ in 0..cycles {
        let ready = rng.bit(65) as u128;
        // ArbStage's send site sits in its arbitrate loop (N=3
        // unroll): per-instance top groups arb_send_s0..s2, all
        // driven with the same downstream ready; at most one
        // instance attempts per cycle (break on select).
        stim.push(stim_cycle(&[
            ("arb_send_ready", ready),
            ("arb_send_s0_ready", ready),
            ("arb_send_s1_ready", ready),
            ("arb_send_s2_ready", ready),
            ("status_valid", 1),
        ]));
    }
    let mut sim = Sim::new();
    let top = FanTop::construct(&mut sim);
    let status = top.borrow().status.clone();
    let status_id = sim.declare_external(&status);
    // External sink for the unbound arb.send caller interface.
    let sink = sim.add(U64Sink::construct());
    bind(
        &mut top.borrow().arb.borrow_mut().send,
        &sink,
        U64Sink::recv_ref(),
    );
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let ready = cyc["arb_send_ready"] == "1";
        sink.borrow_mut().ready = ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "status_ready", status.rdy() as u128);
            if let Some(v) = status.try_call(()) {
                obs_put(&mut o, "status_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [(status_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        if ready {
            // Under backpressure the CL interface cannot observe
            // the attempt; the held value is covered by probes
            // and the eventual fired arg.
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "arb_send_valid", fired as u128);
            if fired {
                obs_put(&mut o, "arb_send_arg", sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "dist_cur_q", top.borrow().dist.borrow().cur as u128);
        obs_put(
            &mut o,
            "arb_forwarded_q",
            top.borrow().arb.borrow().forwarded as u128,
        );
        for i in 0..3 {
            obs_put(
                &mut o,
                &format!("prod{i}_sent_q"),
                top.borrow().prods[i].borrow().sent as u128,
            );
        }
        cl.push(o);
    }
    let probes = vec![
        ("dist_cur_q".into(), "dut.dist_i.cur_q".into(), 32),
        ("arb_forwarded_q".into(), "dut.arb.forwarded_q".into(), 64),
        ("prod0_sent_q".into(), "dut.prods_0.sent_q".into(), 64),
        ("prod1_sent_q".into(), "dut.prods_1.sent_q".into(), 64),
        ("prod2_sent_q".into(), "dut.prods_2.sent_q".into(), 64),
        // Aggregate the per-instance send groups back to the
        // single CL attempt for comparison.
        (
            "arb_send_valid".into(),
            "(arb_send_s0_valid | arb_send_s1_valid | arb_send_s2_valid)".into(),
            1,
        ),
        (
            "arb_send_arg".into(),
            "(arb_send_s0_valid ? arb_send_s0_arg : (arb_send_s1_valid ? arb_send_s1_arg : arb_send_s2_arg))"
                .into(),
            64,
        ),
    ];
    let (design, _) = check(
        "fan",
        &fixture_sources(),
        &DesignConfig::new("FanTop"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert!(design.shapes.contains("caller-array"));
    assert!(design.shapes.contains("caller-array-wiring"));
    assert!(design.shapes.contains("callee-family-wiring"));
    assert!(design.shapes.contains("forwarded-interface"));
}

#[test]
fn hier_mix_core_shared_instance() {
    let seed = 0x1117_0004;
    let mut rng = Rng::new(seed);
    let cycles = 120;
    let mut stim = Vec::new();
    for cycle in 0..cycles {
        stim.push(stim_cycle(&[
            ("parent_send_0_valid", rng.bit(60) as u128),
            ("parent_send_0_arg", (cycle as u128) * 7 % 1000),
            ("status_valid", 1),
        ]));
    }
    let mut sim = Sim::new();
    let top = MixTop::construct(&mut sim);
    let status = top.borrow().status.clone();
    let status_id = sim.declare_external(&status);
    // parent.send[0] is forwarded (no site in ParentStage): the
    // CL external caller is the cloned caller field.
    let drive = top.borrow().parent.borrow().send[0].clone();
    let drive_id = sim.declare_external(&drive);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["parent_send_0_valid"] == "1";
        let arg = u128::from_str_radix(&cyc["parent_send_0_arg"], 16).unwrap() as u64;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let drive2 = drive.clone();
        let mut drive_part = || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "parent_send_0_ready", drive2.rdy() as u128);
            if valid {
                drive2.try_call(arg);
            }
        };
        let o2 = obs.clone();
        let mut status_part = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "status_ready", status.rdy() as u128);
            if let Some(v) = status.try_call(()) {
                obs_put(&mut o, "status_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [
            (drive_id, &mut drive_part as &mut dyn FnMut()),
            (status_id, &mut status_part as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        obs_put(
            &mut o,
            "parent_seen_q",
            top.borrow().parent.borrow().seen as u128,
        );
        obs_put(
            &mut o,
            "child_n_q",
            top.borrow().children[0].borrow().n as u128,
        );
        cl.push(o);
    }
    let probes = vec![
        ("parent_seen_q".into(), "dut.parent.seen_q".into(), 64),
        ("child_n_q".into(), "dut.child.n_q".into(), 64),
    ];
    let (design, _) = check(
        "mix",
        &fixture_sources(),
        &DesignConfig::new("MixTop"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    assert!(design.shapes.contains("shared-instance"));
    assert!(
        design.modules.iter().any(|m| m == "ParentStage_core"),
        "mixed component core module: {:?}",
        design.modules
    );
    // Shared child instantiated once.
    assert_eq!(
        design
            .instances
            .iter()
            .filter(|i| i.component == "ChildStage")
            .count(),
        1
    );
}

#[test]
fn hier_blackbox_child_lint() {
    let design = emit_design(&fixture_sources(), &DesignConfig::new("BbTop"))
        .expect("blackbox child emission");
    assert!(design.shapes.contains("blackbox-child"));
    assert!(design.shapes.contains("blackbox-shell"));
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert!(prefixes.contains(&"prod_recv"), "ports: {prefixes:?}");
    assert!(prefixes.contains(&"ext_send"), "ports: {prefixes:?}");
    // Lint/elaborate only: the blackbox body is external, so
    // CL-vs-SV equivalence does not apply to the shell stub.
    let stim = vec![stim_cycle(&[("prod_recv_valid", 1), ("ext_send_ready", 1)])];
    let mut any_tool = false;
    if run_verilator("bbtop", &design, &stim, &[]).is_some() {
        any_tool = true;
    }
    if run_icarus("bbtop", &design, &stim, &[]).is_some() {
        any_tool = true;
    }
    eprintln!(
        "hier-equiv bbtop: lint-only verilator/icarus ran={any_tool} modules={:?}",
        design.modules
    );
}

// ------------------------- emission-only -------------------------

#[test]
fn hier_explicit_binds_and_errors() {
    // Explicit binds supplement construct parsing (identical
    // duplicate dedupes).
    let cfg = DesignConfig::new("TopCL")
        .instance(
            "source",
            EmitConfig::new("SourceCL")
                .config_value("base", "0")
                .config_value("limit", "4"),
        )
        .bind("stage.send", "queue.enq")
        .bind("send", "queue.deq");
    let design = emit_design(&stdlib_sources(), &cfg).expect("explicit duplicate binds");
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["send", "queue_peek"]);

    // Two callers bound to one callee: named unique-calling-action
    // error.
    let cfg = DesignConfig::new("FanTop").bind("arb.send", "arb.recv[0]");
    let e = emit_design(&fixture_sources(), &cfg).unwrap_err();
    assert!(e.0.contains("unique-calling-action"), "{e}");

    // Bad explicit endpoint path.
    let cfg = DesignConfig::new("FanTop").bind("nope.send", "arb.recv[0]");
    let e = emit_design(&fixture_sources(), &cfg).unwrap_err();
    assert!(e.0.contains("no instance at path"), "{e}");

    // Single-component emit() of a hierarchy component points at
    // emit_design.
    let e = emit(&stdlib_sources(), &EmitConfig::new("TopCL")).unwrap_err();
    assert!(e.0.contains("emit_design"), "{e}");

    // Array of PendingBatch / array of Next emit (P3), as do the
    // frozen Vec forms with field_lengths.
    let src = vec![SourceFile::new(
        "holes.rs",
        r#"
use ratchet::{cl_component, cl_impl, Next, PendingBatch};
#[cl_component(synth)]
pub struct BatchArray {
    #[pending(vis = bypass)]
    pub b: [PendingBatch<u64, 2>; 2],
}
impl BatchArray { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl BatchArray {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) { self.b[1].push(v); }
    #[commit]
    pub fn apply(&mut self) { for _v in self.b[1].drain() {} }
}
#[cl_component(synth)]
pub struct NextArray {
    #[state(default = [0u64; 2])]
    pub n: [u64; 2],
    #[next]
    pub n_next: [Next<u64>; 2],
}
impl NextArray { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl NextArray {
    #[once]
    pub fn step(&mut self) { self.n_next[0].set(1); self.n_next[1].set(2); }
}
#[cl_component(synth)]
pub struct BatchVec {
    #[pending(vis = bypass)]
    pub b: Vec<PendingBatch<u64, 2>>,
    #[next]
    pub n: Vec<Next<u64>>,
}
impl BatchVec { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl BatchVec {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) { self.b[0].push(v); }
    #[once]
    pub fn step(&mut self) { self.n[0].set(3); }
    #[commit]
    pub fn apply(&mut self) { for _v in self.b[0].drain() {} }
}
"#,
    )];
    let e = emit(&src, &EmitConfig::new("BatchArray")).expect("batch array emits");
    assert!(e.shapes.contains("pending-batch-array"), "{:?}", e.shapes);
    let e = emit(&src, &EmitConfig::new("NextArray")).expect("next array emits");
    assert!(e.shapes.contains("next-array"), "{:?}", e.shapes);
    let e = emit(
        &src,
        &EmitConfig::new("BatchVec")
            .field_len("b", 2)
            .field_len("n", 2),
    )
    .expect("vec batch/next emits");
    assert!(e.shapes.contains("pending-batch-array"), "{:?}", e.shapes);
    // Frozen Vec without a length is a named error.
    let e = emit(&src, &EmitConfig::new("BatchVec")).unwrap_err();
    assert!(e.0.contains("field_lengths"), "{e}");
}

#[test]
fn hier_caller_array_leaf_emission() {
    // Caller array in a single component: per-element port groups.
    let emitted = emit(&fixture_sources(), &EmitConfig::new("DistStage"))
        .expect("caller array leaf emission");
    let prefixes: Vec<&str> = emitted.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["send_0", "send_1", "send_2"]);
    assert!(emitted.shapes.contains("caller-array"));
    assert!(emitted.shapes.contains("caller-array-len"));
    assert!(emitted
        .ports
        .iter()
        .all(|p| p.caller_index.is_some() && p.kind == PortKind::Caller));
}

// ------------------- blackbox with caller interfaces (P3) -------------------

/// Hand-written external body for the ExtStage2 / BbParent shell,
/// implementing the CL model semantics: bypass slot, rdy site
/// gates the call site, aux try_call on forward. This is the
/// body a D8 user supplies; equivalence is CL model vs design SV
/// with this body substituted for the shell stub.
fn ext_stage2_stub(module: &str) -> String {
    format!(
        r#"`timescale 1ns/1ps
`default_nettype none
module {module} (
    input logic clk,
    input logic rst,
    input logic recv_valid,
    output logic recv_ready,
    input logic [63:0] recv_arg,
    input logic send_s0_ready,
    output logic send_s1_valid,
    input logic send_s1_ready,
    output logic [63:0] send_s1_arg,
    input logic [63:0] send_s1_ret,
    output logic aux_valid,
    input logic aux_ready,
    output logic [63:0] aux_arg
);
    logic req_valid_q;
    logic [63:0] req_data_q;
    wire recv_fire = recv_valid && recv_ready;
    // Derived ready at the recv schedule point: slot free before
    // the forward consumer's claim exists (bypass refill bubble).
    assign recv_ready = !req_valid_q;
    wire cur_valid = req_valid_q || recv_fire;
    wire [63:0] cur_data = recv_fire ? recv_arg : req_data_q;
    wire fwd = cur_valid && send_s0_ready;
    assign send_s1_valid = fwd;
    assign send_s1_arg = cur_data;
    wire consume = fwd && send_s1_ready;
    // Post-ONCE slot valid version, for equivalence probing:
    // consume sets the consumed bit, valid clears at COMMIT, so
    // the version is cur_valid (the register is start-of-cycle).
    wire req_valid_v = cur_valid;
    assign aux_valid = consume;
    assign aux_arg = cur_data + 64'd1000;
    wire unused = &{{1'b0, send_s1_ret, aux_ready}};
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            req_valid_q <= 1'b0;
        end else if (consume) begin
            req_valid_q <= 1'b0;
        end else if (recv_fire) begin
            req_valid_q <= 1'b1;
            req_data_q <= recv_arg;
        end
    end
endmodule
`default_nettype wire
"#
    )
}

/// Replace the generated shell module `module` in a design's SV
/// with a hand-written body of the same name/ports.
fn substitute_blackbox_body(sv: &str, module: &str, body: &str) -> String {
    let start = sv
        .find(&format!("module {module} ("))
        .unwrap_or_else(|| panic!("shell module {module} not in design SV"));
    let end = sv[start..]
        .find("\nendmodule")
        .map(|i| start + i + "\nendmodule".len())
        .expect("shell endmodule");
    format!("{}{}{}", &sv[..start], body, &sv[end..])
}

fn check_with_stub(
    name: &str,
    mut design: EmittedDesign,
    shell_module: &str,
    stim: &Stim,
    probes: &[Probe],
    cl: &[Obs],
    seed: u64,
) -> EmittedDesign {
    design.sv = substitute_blackbox_body(&design.sv, shell_module, &ext_stage2_stub(shell_module));
    let mut verilator_status = "skip";
    if let Some(obs) = run_verilator(name, &design, stim, probes) {
        compare(name, cl, &obs).unwrap_or_else(|e| panic!("{e}"));
        verilator_status = "ok";
    }
    let mut icarus_status = "skip";
    if let Some(obs) = run_icarus(name, &design, stim, probes) {
        compare(&format!("{name} (icarus)"), cl, &obs).unwrap_or_else(|e| panic!("{e}"));
        icarus_status = "ok";
    }
    eprintln!(
        "hier-equiv {name}: {} cycles seed={seed:#x} verilator={verilator_status} icarus={icarus_status} modules={:?} ports={:?}",
        stim.len(),
        design.modules,
        design.ports.iter().map(|p| p.prefix.clone()).collect::<Vec<_>>()
    );
    design
}

#[test]
fn hier_blackbox_child_caller_equivalence() {
    // Blackbox child (two send sites: rdy + call) bound to a
    // synth sink child, aux caller to the external boundary,
    // producer synth child feeding it. Hand-written stub body
    // substituted for the shell; cycle compare vs CL.
    let seed = 0xBB0C_0001;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 1u128;
    for i in 0..220 {
        let valid = i < 6 || rng.bit(65);
        stim.push(stim_cycle(&[
            ("prod_recv_valid", valid as u128),
            ("prod_recv_arg", next_arg),
            ("ext_aux_ready", rng.bit(70) as u128),
            ("sink_total_count_valid", 1),
        ]));
        if valid {
            next_arg += 1;
        }
    }
    let mut sim = Sim::new();
    let top = BbChainTop::construct(&mut sim);
    let prod = top.borrow().prod.clone();
    let ext = top.borrow().ext.clone();
    let sink = top.borrow().sink.clone();
    let aux_sink = sim.add(U64Sink::construct());
    bind(&mut ext.borrow_mut().aux, &aux_sink, U64Sink::recv_ref());
    let mut p_prod = Caller::unbound();
    bind(&mut p_prod, &prod, ProdStage::recv_ref());
    let prod_id = sim.declare_external(&p_prod);
    let mut p_query = Caller::unbound();
    bind(&mut p_query, &sink, SinkStage2::total_count_ref());
    let query_id = sim.declare_external(&p_query);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["prod_recv_valid"] == "1";
        let arg = u64::from_str_radix(&cyc["prod_recv_arg"], 16).unwrap();
        let aux_ready = cyc["ext_aux_ready"] == "1";
        aux_sink.borrow_mut().ready = aux_ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut f_prod = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "prod_recv_ready", p_prod.rdy() as u128);
            if valid {
                p_prod.try_call(arg);
            }
        };
        let o2 = obs.clone();
        let mut f_query = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "sink_total_count_ready", p_query.rdy() as u128);
            if let Some(v) = p_query.try_call(()) {
                obs_put(&mut o, "sink_total_count_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [
            (prod_id, &mut f_prod as &mut dyn FnMut()),
            (query_id, &mut f_query as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        if aux_ready {
            let fired = aux_sink.borrow().req.valid();
            obs_put(&mut o, "ext_aux_valid", fired as u128);
            if fired {
                obs_put(&mut o, "ext_aux_arg", aux_sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "sink_total_q", sink.borrow().total as u128);
        obs_put(&mut o, "ext_req_valid_v", ext.borrow().req.valid() as u128);
        obs_put(&mut o, "prod_sent_q", prod.borrow().sent as u128);
        cl.push(o);
    }
    let probes = vec![
        ("sink_total_q".into(), "dut.sink.total_q".into(), 64),
        ("ext_req_valid_v".into(), "dut.ext.req_valid_v".into(), 1),
        ("prod_sent_q".into(), "dut.prod.sent_q".into(), 64),
    ];
    let design = emit_design(&fixture_sources(), &DesignConfig::new("BbChainTop"))
        .expect("bb chain emission");
    assert!(design.shapes.contains("blackbox-child"));
    assert!(design.shapes.contains("blackbox-caller-sites"));
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(
        prefixes,
        vec![
            "prod_recv",
            "prod_sent_count",
            "ext_aux",
            "sink_total_count"
        ],
        "top ports"
    );
    // The sink callee is specialized to two site groups chaining
    // the blackbox rdy + call sites.
    assert!(design.sv.contains("recv_s0"), "sink site chaining");
    assert!(design.sv.contains("send_s0_ready"), "rdy site group");
    check_with_stub("bbchain", design, "ExtStage2", &stim, &probes, &cl, seed);
}

#[test]
fn hier_blackbox_parent_equivalence() {
    // Blackbox parent holding a synth child: shell module is
    // BbParent_core, child instantiated in the wrapper, parent
    // caller sites wire to the child callee.
    let seed = 0xBB0C_0002;
    let mut rng = Rng::new(seed);
    let mut stim = Vec::new();
    let mut next_arg = 10u128;
    for i in 0..180 {
        let valid = i < 5 || rng.bit(60);
        stim.push(stim_cycle(&[
            ("recv_valid", valid as u128),
            ("recv_arg", next_arg),
            ("aux_ready", rng.bit(70) as u128),
            ("sink_total_count_valid", 1),
        ]));
        if valid {
            next_arg += 3;
        }
    }
    let mut sim = Sim::new();
    let top = BbParent::construct(&mut sim);
    let sink = top.borrow().sink.clone();
    let aux_sink = sim.add(U64Sink::construct());
    bind(&mut top.borrow_mut().aux, &aux_sink, U64Sink::recv_ref());
    let mut p_recv = Caller::unbound();
    bind(&mut p_recv, &top, BbParent::recv_ref());
    let recv_id = sim.declare_external(&p_recv);
    let mut p_query = Caller::unbound();
    bind(&mut p_query, &sink, SinkStage2::total_count_ref());
    let query_id = sim.declare_external(&p_query);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for cyc in &stim {
        let valid = cyc["recv_valid"] == "1";
        let arg = u64::from_str_radix(&cyc["recv_arg"], 16).unwrap();
        let aux_ready = cyc["aux_ready"] == "1";
        aux_sink.borrow_mut().ready = aux_ready;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let mut f_recv = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "recv_ready", p_recv.rdy() as u128);
            if valid {
                p_recv.try_call(arg);
            }
        };
        let o2 = obs.clone();
        let mut f_query = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "sink_total_count_ready", p_query.rdy() as u128);
            if let Some(v) = p_query.try_call(()) {
                obs_put(&mut o, "sink_total_count_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [
            (recv_id, &mut f_recv as &mut dyn FnMut()),
            (query_id, &mut f_query as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        if aux_ready {
            let fired = aux_sink.borrow().req.valid();
            obs_put(&mut o, "aux_valid", fired as u128);
            if fired {
                obs_put(&mut o, "aux_arg", aux_sink.borrow().req.peek() as u128);
            }
        }
        obs_put(&mut o, "sink_total_q", sink.borrow().total as u128);
        obs_put(&mut o, "core_req_valid_v", top.borrow().req.valid() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("sink_total_q".into(), "dut.sink.total_q".into(), 64),
        ("core_req_valid_v".into(), "dut.core.req_valid_v".into(), 1),
    ];
    let design = emit_design(&fixture_sources(), &DesignConfig::new("BbParent"))
        .expect("bb parent emission");
    assert!(
        design.modules.iter().any(|m| m == "BbParent_core"),
        "{:?}",
        design.modules
    );
    assert!(design.shapes.contains("blackbox-caller-sites"));
    check_with_stub(
        "bbparent",
        design,
        "BbParent_core",
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn hier_blackbox_forwarded_caller_and_const_wiring() {
    // Zero-site blackbox caller bound to a synth child is a
    // forwarded interface (top callee group, no shell group);
    // const-condition wiring and Option<CompHandle> (present and
    // absent) elaborate per topology-is-config ruling (a)
    // 2026-12-22; data-dependent wiring stays a named error.
    let src = vec![SourceFile::new(
        "bbfwd.rs",
        r#"
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Pending, Sim};
#[cl_component(synth)]
pub struct SinkX {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl SinkX { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl SinkX {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() { self.req.consume(); }
    }
}
#[cl_component(blackbox)]
pub struct ExtFwd {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub fwd: Caller<u64, ()>,
}
impl ExtFwd { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl ExtFwd {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
}
#[cl_component(synth)]
pub struct FwdTop {
    pub ext: CompHandle<ExtFwd>,
    pub sink: CompHandle<SinkX>,
}
impl FwdTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<FwdTop> {
        let ext = sim.add_named("ext", ExtFwd::construct());
        let sink = sim.add_named("sink", SinkX::construct());
        bind(&mut ext.borrow_mut().fwd, &sink, SinkX::recv_ref());
        sim.add_named("top", FwdTop::cl_new(ext.clone(), sink.clone()))
    }
}
#[cl_impl]
impl FwdTop {}
#[cl_component(synth)]
pub struct CondTop<const ENABLE: usize> {
    #[caller]
    pub out: Caller<u64, ()>,
    pub sink: CompHandle<SinkX>,
}
impl<const ENABLE: usize> CondTop<ENABLE> {
    pub fn construct(sim: &mut Sim) -> CompHandle<CondTop<ENABLE>> {
        let sink = sim.add_named("sink", SinkX::construct());
        let top = sim.add_named("top", CondTop::cl_new(sink.clone()));
        if ENABLE > 0 {
            bind(&mut top.borrow_mut().out, &sink, SinkX::recv_ref());
        }
        top
    }
}
#[cl_impl]
impl<const ENABLE: usize> CondTop<ENABLE> {}
#[cl_component(synth)]
pub struct OptTop {
    pub sink: Option<CompHandle<SinkX>>,
}
impl OptTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<OptTop> {
        let sink = sim.add_named("sink", SinkX::construct());
        sim.add_named("top", OptTop::cl_new(Some(sink.clone())))
    }
}
#[cl_impl]
impl OptTop {}
#[cl_component(synth)]
pub struct OptNoneTop {
    pub sink: Option<CompHandle<SinkX>>,
}
impl OptNoneTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<OptNoneTop> {
        sim.add_named("top", OptNoneTop::cl_new(None))
    }
}
#[cl_impl]
impl OptNoneTop {}
"#,
    )];
    let design = emit_design(&src, &DesignConfig::new("FwdTop")).expect("fwd emission");
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["ext_fwd", "ext_recv"], "forwarded top ports");
    assert!(design.shapes.contains("forwarded-interface"));
    assert!(
        !design.sv.contains("fwd_valid = 1'b0"),
        "no shell stub for forwarded caller"
    );

    // Const-condition wiring: ENABLE=1 binds (forwarded out),
    // ENABLE=0 leaves out unbound-forwarded (ready tied low) and
    // the sink recv unbound.
    let mut cfg1 = DesignConfig::new("CondTop");
    cfg1.top = EmitConfig::new("CondTop").const_param("ENABLE", 1);
    let d1 = emit_design(&src, &cfg1).expect("cond enable=1");
    let p1: Vec<&str> = d1.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(p1, vec!["out"], "enabled: forwarded out only");
    let mut cfg0 = DesignConfig::new("CondTop");
    cfg0.top = EmitConfig::new("CondTop").const_param("ENABLE", 0);
    let d0 = emit_design(&src, &cfg0).expect("cond enable=0");
    let p0: Vec<&str> = d0.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(
        p0,
        vec!["out", "sink_recv"],
        "disabled: sink unbound + out tied low"
    );
    assert!(d0.sv.contains("assign out_ready = 1'b0;"));

    // Unconditional Some(handle) is an ordinary child.
    let d = emit_design(&src, &DesignConfig::new("OptTop")).expect("option some");
    let prefixes: Vec<&str> = d.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["sink_recv"]);
    // Absent optional instance (topology is config, ruled (a)
    // 2026-12-22): emits as a design without the child — no
    // instance, module, ports, or tied-off stub.
    let d = emit_design(&src, &DesignConfig::new("OptNoneTop"))
        .expect("absent Option child emits without the child");
    assert!(d.instances.iter().all(|i| i.component != "SinkX"));
    assert!(!d.modules.iter().any(|m| m.contains("SinkX")), "{:?}", d.modules);
    assert!(d.ports.is_empty(), "{:?}", d.ports.iter().map(|p| &p.prefix).collect::<Vec<_>>());
    assert!(!d.sv.contains("SinkX") && !d.sv.contains("sink_recv"), "{}", d.sv);
}
