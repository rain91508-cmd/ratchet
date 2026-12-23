//! SV equivalence corpus P5: tranche 7-13+ and RAM/arith blocks.
//!
//! Same contract as `tests/corpus_tranche.rs` (directed prefix +
//! seeded randomized stimulus, per-cycle compare of callee
//! ready/ret, caller valid/arg, and query returns under Verilator
//! and Icarus; explicit SKIP when a tool is absent,
//! `RATCHET_SV_REQUIRE_TOOLS=1` makes absence a failure). The
//! harness is duplicated in miniature from `corpus_tranche.rs`;
//! keep reset alignment / sampling / compare rule identical.
//!
//! CL-vs-SV comparison is exact, including ready: the P-class
//! masked-ready convention in the library docs is about the
//! original RTL waveform, not about the SV lowering of the CL
//! contract, so no ready masking is applied here. Signals the CL
//! side cannot observe in a cycle (ret of a callee that was not
//! called / not ready, caller arg while not valid) are absent
//! from the CL observation, per the tranche corpus convention.
//!
//! Blocks are covered by equivalence tests; the one remaining
//! named-rejection test asserts the cross-module unresolved
//! error when a helper source is not supplied. Pure-helper
//! modules (bitmanip/crypto/saturating/fp/csa/rocket/const) are
//! exercised through wrapper stages defined in this file; the
//! emitter source for those is this file plus the helper module.

use ratchet::{bind, cl_component, cl_impl, Bits, Caller, CompHandle, ExternalId, Pending, Sim};
use ratchet_stdlib::arbiters::{
    ArbOut, CcArbMode, CcStreamArbiterCL, ChiselArbiterCL, ChiselLockUntilReleaseRrArbiterCL,
    ChiselLockingArbiterCL, ChiselLockingRrArbiterCL, ChiselRrArbiterCL, LockBeat,
    PrimArbiterFixedCL, ReleaseBeat,
};
use ratchet_stdlib::fifo_flagship::{
    CcFifoCL, CcFifoFallThroughCL, CcStreamFifoCL, CcStreamFifoFallThroughCL, PrimFifoPassthroughCL,
    PrimFifoSyncCL,
};
use ratchet_stdlib::gearbox::GearboxCL;
use ratchet_stdlib::keccak::{KeccakF1600CL, KeccakState};
use ratchet_stdlib::packet::{PacketArbiterCL, PacketBeat, PacketDispatcherCL};
use ratchet_stdlib::ram::{RamInit, Rdw, RegFile2r1wCL, RegFile3r2wCL, RegFileWrite};
use ratchet_stdlib::ram_banked::{BankedRamCL, RamReq as BankedReq, ReplicatedRamCL, TiledRamCL};
use ratchet_stdlib::ram_rom_ecc::{
    ParityRamCL, RamReq as EccReq, RamRsp as EccRsp, RomAsyncCL, RomSyncCL, SramArbiterCL,
};
use ratchet_stdlib::replacement::{PseudoLruCL, ReorderEnq, ReorderQueueCamCL, TrueLruCL};
use ratchet_sv::{emit, EmitConfig, Emitted, PortKind, SourceFile};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

macro_rules! stdlib_src {
    ($n:literal) => {
        include_str!(concat!("../../ratchet-stdlib/src/", $n))
    };
}
const SELF_SRC: &str = include_str!("corpus_p5.rs");

fn src1(name: &str, text: &str) -> Vec<SourceFile> {
    vec![SourceFile::new(name, text)]
}

fn src2(a: (&str, &str), b: (&str, &str)) -> Vec<SourceFile> {
    vec![SourceFile::new(a.0, a.1), SourceFile::new(b.0, b.1)]
}

// ------------------------- harness (see header) -------------------------

type Obs = BTreeMap<String, String>;
type Stim = Vec<BTreeMap<String, String>>;
type Probe = (String, String, u32);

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

fn gen_tb(emitted: &Emitted, stim: &Stim, probes: &[Probe]) -> String {
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk;\n    logic rst;\n");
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
    tb.push_str("        clk = 1'b0;\n        rst = 1'b1;\n");
    for (name, _) in &inputs {
        tb.push_str(&format!("        {name} = '0;\n"));
    }
    // Edge-aligned reset (D9(b)): rst through the first posedge,
    // released before cycle 0 is driven.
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

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-sv-corpus-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_verilator(name: &str, emitted: &Emitted, stim: &Stim, probes: &[Probe]) -> Option<Vec<Obs>> {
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
    cmd.current_dir(&dir).args([
        "--binary",
        "--timing",
        "--trace-fst",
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

/// Every CL-observed signal must match SV that cycle; signals the
/// CL side cannot observe that cycle (ret when not fired, payload
/// of an invalid slot) are absent from the CL observation and are
/// covered by the valid/ready signals and eventual transfers.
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
    if let Some(obs) = run_verilator(name, &emitted, stim, probes) {
        compare(name, cl, &obs).unwrap_or_else(|e| panic!("{e}"));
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

/// MSB-first packing of (value, width) parts into a hex string
/// (P0 layout rules; array elements are passed MSB element first
/// by the caller, element 0 at the LSB end).
fn pack_hex(parts: &[(u128, u32)]) -> String {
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

// ------------------------- external caller driver -------------------------

/// One external caller bound to a DUT callee, with its SV port
/// prefix. `part` builds the tick part that records ready (and
/// ret, when the call fires) into the cycle observation.
struct Ext<A, R> {
    caller: Caller<A, R>,
    id: ExternalId,
    name: String,
}

impl<A: Copy, R: Copy> Ext<A, R> {
    fn part<'a>(
        &'a self,
        obs: &std::rc::Rc<std::cell::RefCell<Obs>>,
        valid: bool,
        arg: A,
        pack_ret: impl Fn(R) -> String + 'a,
    ) -> (ExternalId, Box<dyn FnMut() + 'a>) {
        let caller = self.caller.clone();
        let name = self.name.clone();
        let obs = obs.clone();
        (
            self.id,
            Box::new(move || {
                let mut o = obs.borrow_mut();
                obs_put(&mut o, &format!("{name}_ready"), caller.rdy() as u128);
                if valid {
                    if let Some(ret) = caller.try_call(arg) {
                        let packed = pack_ret(ret);
                        if !packed.is_empty() {
                            o.insert(format!("{name}_ret"), packed);
                        }
                    }
                }
            }),
        )
    }
}

fn ext<A: Copy + 'static, R: Copy + 'static, C: 'static>(
    sim: &mut Sim,
    dut: &CompHandle<C>,
    name: &str,
    callee: ratchet::MethodRef<C, A, R>,
) -> Ext<A, R> {
    let mut caller = Caller::unbound();
    bind(&mut caller, dut, callee);
    let id = sim.declare_external(&caller);
    Ext {
        caller,
        id,
        name: name.to_string(),
    }
}

fn pack_u64(v: u64) -> String { hx(v as u128) }
fn pack_u32(v: u32) -> String { hx(v as u128) }
fn pack_bool(v: bool) -> String { hx(v as u128) }
fn pack_unit(_: ()) -> String { String::new() }
fn pack_bits32(v: Bits<32>) -> String { hx(v.to_u64() as u128) }
fn pack_bits<const N: usize>(v: Bits<N>) -> String { hx(v.to_u64() as u128) }
fn pack_opt_u64(v: Option<u64>) -> String {
    match v {
        Some(x) => pack_hex(&[(1, 1), (x as u128, 64)]),
        None => pack_hex(&[(0, 1), (0, 64)]),
    }
}

/// Run one cycle: build parts, tick, return the observation.
fn tick(sim: &mut Sim, parts: &mut Vec<(ExternalId, Box<dyn FnMut() + '_>)>, obs: &std::rc::Rc<std::cell::RefCell<Obs>>) -> Obs {
    let mut refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
        .iter_mut()
        .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
        .collect();
    sim.tick_parts(&mut refs);
    obs.borrow().clone()
}

fn new_obs() -> std::rc::Rc<std::cell::RefCell<Obs>> {
    std::rc::Rc::new(std::cell::RefCell::new(Obs::new()))
}

fn stim_put(cyc: &mut BTreeMap<String, String>, name: &str, valid: bool, arg_hex: Option<String>) {
    cyc.insert(format!("{name}_valid"), hx(valid as u128));
    if let Some(a) = arg_hex {
        cyc.insert(format!("{name}_arg"), a);
    }
}

/// Sink for a DUT caller port: ready is testbench-driven state,
/// the accepted beat is recorded from the pending slot after the
/// tick (same pattern as `equivalence.rs` arbiter sink).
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

// ------------------- fifo_flagship (tranche 7) -------------------

#[derive(Clone, Copy)]
struct FifoCycle {
    enq: bool,
    arg: u64,
    deq: bool,
    peek: bool,
    flush: bool,
    clr: bool,
}

fn fifo_stimulus(seed: u64, random_cycles: usize) -> Vec<FifoCycle> {
    // Directed: enq+deq+peek on empty, fill past DEPTH=4, stall at
    // full, drain+refill at full, flush with same-cycle push/pop,
    // clr, drain to empty, peek/deq on empty.
    let d: &[(bool, u64, bool, bool, bool, bool)] = &[
        (true, 10, true, true, false, false),
        (false, 0, true, true, false, false),
        (true, 11, false, true, false, false),
        (true, 12, false, false, false, false),
        (true, 13, false, true, false, false),
        (true, 14, false, false, false, false),
        (true, 15, false, true, false, false),
        (true, 16, true, true, false, false),
        (true, 17, true, true, false, false),
        (false, 0, false, true, true, false),
        (true, 18, true, true, true, false),
        (true, 19, false, true, false, false),
        (true, 20, false, false, false, true),
        (false, 0, true, true, false, false),
        (true, 21, true, true, false, false),
        (true, 22, false, true, false, false),
        (true, 23, false, false, false, false),
        (true, 24, false, true, false, false),
        (true, 25, false, false, false, false),
        (false, 0, true, true, false, false),
        (false, 0, true, true, false, false),
        (false, 0, true, true, false, false),
        (false, 0, true, true, false, false),
        (false, 0, true, true, false, false),
    ];
    let mut cycles: Vec<FifoCycle> = d
        .iter()
        .map(|&(enq, arg, deq, peek, flush, clr)| FifoCycle { enq, arg, deq, peek, flush, clr })
        .collect();
    let mut rng = Rng::new(seed);
    let mut next_arg = 1000u64;
    for _ in 0..random_cycles {
        let enq = rng.bit(60);
        let arg = next_arg;
        if enq {
            next_arg += 1;
        }
        cycles.push(FifoCycle {
            enq,
            arg,
            deq: rng.bit(50),
            peek: rng.bit(40),
            flush: rng.bit(3),
            clr: rng.bit(3),
        });
    }
    cycles
}

/// Cc* FIFO: enq/deq/peek/flush/clr + three always-on queries.
macro_rules! cc_fifo_equiv {
    ($test:ident, $comp:ty, $name:expr, $cfg:expr, $seed:expr,
     $(($qname:expr, $qmethod:ident, $qpack:expr)),+) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let cycles = fifo_stimulus(seed, 170);
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "enq", c.enq, Some(hx(c.arg as u128)));
                    stim_put(&mut m, "deq", c.deq, None);
                    stim_put(&mut m, "peek", c.peek, None);
                    stim_put(&mut m, "flush", c.flush, None);
                    stim_put(&mut m, "clr", c.clr, None);
                    $(stim_put(&mut m, $qname, true, None);)+
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(<$comp>::construct());
            let enq = ext(&mut sim, &dut, "enq", <$comp>::enq_ref());
            let deq = ext(&mut sim, &dut, "deq", <$comp>::deq_ref());
            let peek = ext(&mut sim, &dut, "peek", <$comp>::peek_ref());
            let flush = ext(&mut sim, &dut, "flush", <$comp>::flush_ref());
            let clr = ext(&mut sim, &dut, "clr", <$comp>::clr_ref());
            $(let $qmethod = ext(&mut sim, &dut, $qname, <$comp>::$qmethod());)+
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    enq.part(&obs, c.enq, c.arg, pack_unit),
                    deq.part(&obs, c.deq, (), pack_u64),
                    peek.part(&obs, c.peek, (), pack_u64),
                    flush.part(&obs, c.flush, (), pack_unit),
                    clr.part(&obs, c.clr, (), pack_unit),
                ];
                $(parts.push($qmethod.part(&obs, true, (), $qpack));)+
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check($name, &src1("fifo_flagship.rs", stdlib_src!("fifo_flagship.rs")), &$cfg, &stim, &[], &cl, seed);
        }
    };
}

cc_fifo_equiv!(
    equiv_cc_fifo, CcFifoCL<u64, 4>, "cc_fifo",
    EmitConfig::new("CcFifoCL").type_param("T", "u64").const_param("DEPTH", 4).field_len("data", 4),
    0xF1F0_0001,
    ("usage", usage_ref, pack_u32), ("full", full_ref, pack_bool), ("empty", empty_ref, pack_bool)
);
cc_fifo_equiv!(
    equiv_cc_fifo_fall_through, CcFifoFallThroughCL<u64, 4>, "cc_fifo_ft",
    EmitConfig::new("CcFifoFallThroughCL").type_param("T", "u64").const_param("DEPTH", 4).field_len("data", 4),
    0xF1F0_0002,
    ("usage", usage_ref, pack_u32), ("full", full_ref, pack_bool), ("empty", empty_ref, pack_bool)
);
cc_fifo_equiv!(
    equiv_cc_stream_fifo, CcStreamFifoCL<u64, 4>, "cc_stream_fifo",
    EmitConfig::new("CcStreamFifoCL").type_param("T", "u64").const_param("DEPTH", 4).field_len("data", 4),
    0xF1F0_0003,
    ("usage", usage_ref, pack_u32), ("ready", ready_ref, pack_bool), ("valid", valid_ref, pack_bool)
);
cc_fifo_equiv!(
    equiv_cc_stream_fifo_fall_through, CcStreamFifoFallThroughCL<u64, 4>, "cc_stream_fifo_ft",
    EmitConfig::new("CcStreamFifoFallThroughCL").type_param("T", "u64").const_param("DEPTH", 4).field_len("data", 4),
    0xF1F0_0004,
    ("usage", usage_ref, pack_u32), ("ready", ready_ref, pack_bool), ("valid", valid_ref, pack_bool)
);

/// PrimFifoSyncCL<32,4,PASS,OUTPUT_ZERO,SECURE>: Bits<32> payload,
/// clr claim (no flush), six always-on queries. The under-reset
/// cycles at the start are part of the directed prefix (the CL
/// model counts them; SV reset alignment matches per harness).
macro_rules! prim_fifo_sync_equiv {
    ($test:ident, $pass:expr, $name:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let cycles = fifo_stimulus(seed, 170);
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "enq", c.enq, Some(hx((c.arg & 0xffff_ffff) as u128)));
                    stim_put(&mut m, "deq", c.deq, None);
                    stim_put(&mut m, "peek", c.peek, None);
                    stim_put(&mut m, "clr", c.clr, None);
                    for q in ["wready", "rvalid", "rdata", "full", "depth", "err"] {
                        stim_put(&mut m, q, true, None);
                    }
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(PrimFifoSyncCL::<32, 4, $pass, false, false>::construct());
            let enq = ext(&mut sim, &dut, "enq", PrimFifoSyncCL::<32, 4, $pass, false, false>::enq_ref());
            let deq = ext(&mut sim, &dut, "deq", PrimFifoSyncCL::<32, 4, $pass, false, false>::deq_ref());
            let peek = ext(&mut sim, &dut, "peek", PrimFifoSyncCL::<32, 4, $pass, false, false>::peek_ref());
            let clr = ext(&mut sim, &dut, "clr", PrimFifoSyncCL::<32, 4, $pass, false, false>::clr_ref());
            let wready = ext(&mut sim, &dut, "wready", PrimFifoSyncCL::<32, 4, $pass, false, false>::wready_ref());
            let rvalid = ext(&mut sim, &dut, "rvalid", PrimFifoSyncCL::<32, 4, $pass, false, false>::rvalid_ref());
            let rdata = ext(&mut sim, &dut, "rdata", PrimFifoSyncCL::<32, 4, $pass, false, false>::rdata_ref());
            let full = ext(&mut sim, &dut, "full", PrimFifoSyncCL::<32, 4, $pass, false, false>::full_ref());
            let depth = ext(&mut sim, &dut, "depth", PrimFifoSyncCL::<32, 4, $pass, false, false>::depth_ref());
            let err = ext(&mut sim, &dut, "err", PrimFifoSyncCL::<32, 4, $pass, false, false>::err_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    enq.part(&obs, c.enq, Bits::<32>::from_u64(c.arg & 0xffff_ffff), pack_unit),
                    deq.part(&obs, c.deq, (), pack_bits32),
                    peek.part(&obs, c.peek, (), pack_bits32),
                    clr.part(&obs, c.clr, (), pack_unit),
                    wready.part(&obs, true, (), pack_bool),
                    rvalid.part(&obs, true, (), pack_bool),
                    rdata.part(&obs, true, (), pack_bits32),
                    full.part(&obs, true, (), pack_bool),
                    depth.part(&obs, true, (), pack_u32),
                    err.part(&obs, true, (), pack_bool),
                ];
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check(
                $name,
                &src1("fifo_flagship.rs", stdlib_src!("fifo_flagship.rs")),
                &EmitConfig::new("PrimFifoSyncCL")
                    .const_param("W", 32).const_param("DEPTH", 4)
                    .const_param("PASS", $pass as i64)
                    .const_param("OUTPUT_ZERO", 0).const_param("SECURE", 0)
                    .field_len("data", 4),
                &stim, &[], &cl, seed,
            );
        }
    };
}
prim_fifo_sync_equiv!(equiv_prim_fifo_sync, false, "prim_fifo_sync", 0xF1F0_0005);
prim_fifo_sync_equiv!(equiv_prim_fifo_sync_pass, true, "prim_fifo_sync_pass", 0xF1F0_0006);

/// PrimFifoPassthroughCL<32> (P-class vs prim RTL; CL-vs-SV exact):
/// enq/deq/peek + wready/rvalid/full/depth/err queries.
#[test]
fn equiv_prim_fifo_passthrough() {
    let seed = 0xF1F0_0007u64;
    let cycles = fifo_stimulus(seed, 170);
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            stim_put(&mut m, "enq", c.enq, Some(hx((c.arg & 0xffff_ffff) as u128)));
            stim_put(&mut m, "deq", c.deq, None);
            stim_put(&mut m, "peek", c.peek, None);
            for q in ["wready", "rvalid", "full", "depth", "err"] {
                stim_put(&mut m, q, true, None);
            }
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(PrimFifoPassthroughCL::<32>::construct());
    let enq = ext(&mut sim, &dut, "enq", PrimFifoPassthroughCL::<32>::enq_ref());
    let deq = ext(&mut sim, &dut, "deq", PrimFifoPassthroughCL::<32>::deq_ref());
    let peek = ext(&mut sim, &dut, "peek", PrimFifoPassthroughCL::<32>::peek_ref());
    let wready = ext(&mut sim, &dut, "wready", PrimFifoPassthroughCL::<32>::wready_ref());
    let rvalid = ext(&mut sim, &dut, "rvalid", PrimFifoPassthroughCL::<32>::rvalid_ref());
    let full = ext(&mut sim, &dut, "full", PrimFifoPassthroughCL::<32>::full_ref());
    let depth = ext(&mut sim, &dut, "depth", PrimFifoPassthroughCL::<32>::depth_ref());
    let err = ext(&mut sim, &dut, "err", PrimFifoPassthroughCL::<32>::err_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            enq.part(&obs, c.enq, Bits::<32>::from_u64(c.arg & 0xffff_ffff), pack_unit),
            deq.part(&obs, c.deq, (), pack_bits32),
            peek.part(&obs, c.peek, (), pack_bits32),
            wready.part(&obs, true, (), pack_bool),
            rvalid.part(&obs, true, (), pack_bool),
            full.part(&obs, true, (), pack_bool),
            depth.part(&obs, true, (), pack_u32),
            err.part(&obs, true, (), pack_bool),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "prim_fifo_passthrough",
        &src1("fifo_flagship.rs", stdlib_src!("fifo_flagship.rs")),
        &EmitConfig::new("PrimFifoPassthroughCL").const_param("W", 32),
        &stim, &[], &cl, seed,
    );
}
// ------------------- arbiters (tranche 8) -------------------
//
// N=3 requesters, send caller into a ready-driven sink. Directed
// prefix: single requester, all requesters (priority/RR order),
// downstream stall with requests held, lock beats (wants_lock /
// release flags cycle through patterns), idle gap. Randomized
// tail: per-requester valid ~55%, send_ready ~60%.

sink_comp!(ArbSink, ArbOut<u64>);

#[derive(Clone, Copy)]
struct ArbCycle {
    valid: [bool; 3],
    data: [u64; 3],
    flag: [bool; 3],
    send_ready: bool,
}

fn arb_stimulus(seed: u64, random_cycles: usize) -> Vec<ArbCycle> {
    let d: &[([bool; 3], [bool; 3], bool)] = &[
        ([false, false, false], [false, false, false], true),
        ([true, false, false], [true, false, false], true),
        ([true, true, true], [true, true, true], true),
        ([true, true, true], [true, true, true], true),
        ([true, true, true], [false, false, false], false),
        ([true, true, true], [false, false, false], false),
        ([true, true, true], [true, false, true], true),
        ([false, true, true], [false, true, true], true),
        ([false, false, true], [false, false, true], true),
        ([true, false, true], [true, false, false], true),
        ([true, true, false], [false, true, false], true),
        ([false, false, false], [false, false, false], true),
        ([true, true, true], [true, true, true], true),
        ([true, true, true], [true, true, true], true),
        ([true, true, true], [true, true, true], true),
        ([true, true, true], [false, true, false], true),
        ([false, true, false], [false, false, false], false),
        ([false, true, false], [false, true, false], true),
    ];
    let mut cycles = Vec::new();
    let mut next_data = 100u64;
    for &(valid, flag, send_ready) in d {
        let mut data = [0u64; 3];
        for i in 0..3 {
            data[i] = next_data + i as u64;
        }
        next_data += 10;
        cycles.push(ArbCycle { valid, data, flag, send_ready });
    }
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        let mut valid = [false; 3];
        let mut data = [0u64; 3];
        let mut flag = [false; 3];
        for i in 0..3 {
            valid[i] = rng.bit(55);
            data[i] = next_data + i as u64;
            flag[i] = rng.bit(50);
        }
        next_data += 10;
        cycles.push(ArbCycle { valid, data, flag, send_ready: rng.bit(60) });
    }
    cycles
}

fn pack_arb_out(v: ArbOut<u64>) -> String {
    pack_hex(&[(v.data as u128, 64), (v.idx as u128, 32)])
}

/// Arbiter family: recv_0..2 (family callee), chosen/out_valid/
/// out_data queries, send caller. `$mk` builds the recv argument
/// from (data, flag); `$pack_arg` packs it for the SV stimulus.
macro_rules! arb_equiv {
    ($test:ident, $comp:ty, $construct:expr, $name:expr, $cfg:expr, $seed:expr,
     $mk:expr, $pack_arg:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let cycles = arb_stimulus(seed, 160);
            let mk: &dyn Fn(u64, bool) -> _ = &$mk;
            let pack_arg: &dyn Fn(u64, bool) -> String = &$pack_arg;
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    for i in 0..3 {
                        stim_put(&mut m, &format!("recv_{i}"), c.valid[i], Some(pack_arg(c.data[i], c.flag[i])));
                    }
                    for q in ["chosen", "out_valid", "out_data"] {
                        stim_put(&mut m, q, true, None);
                    }
                    m.insert("send_ready".to_string(), hx(c.send_ready as u128));
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add($construct);
            let sink = sim.add(ArbSink::construct());
            bind(&mut dut.borrow_mut().send, &sink, ArbSink::recv_ref());
            let recv0 = ext(&mut sim, &dut, "recv_0", <$comp>::recv_ref(0));
            let recv1 = ext(&mut sim, &dut, "recv_1", <$comp>::recv_ref(1));
            let recv2 = ext(&mut sim, &dut, "recv_2", <$comp>::recv_ref(2));
            let chosen = ext(&mut sim, &dut, "chosen", <$comp>::chosen_ref());
            let out_valid = ext(&mut sim, &dut, "out_valid", <$comp>::out_valid_ref());
            let out_data = ext(&mut sim, &dut, "out_data", <$comp>::out_data_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                sink.borrow_mut().ready = c.send_ready;
                let obs = new_obs();
                let mut parts = vec![
                    recv0.part(&obs, c.valid[0], mk(c.data[0], c.flag[0]), pack_unit),
                    recv1.part(&obs, c.valid[1], mk(c.data[1], c.flag[1]), pack_unit),
                    recv2.part(&obs, c.valid[2], mk(c.data[2], c.flag[2]), pack_unit),
                    chosen.part(&obs, true, (), pack_u32),
                    out_valid.part(&obs, true, (), pack_bool),
                    out_data.part(&obs, true, (), pack_opt_u64),
                ];
                let mut o = tick(&mut sim, &mut parts, &obs);
                if c.send_ready {
                    let fired = sink.borrow().req.valid();
                    obs_put(&mut o, "send_valid", fired as u128);
                    if fired {
                        o.insert("send_arg".to_string(), pack_arb_out(sink.borrow().req.peek()));
                    }
                }
                cl.push(o);
            }
            check($name, &src1("arbiters.rs", stdlib_src!("arbiters.rs")), &$cfg, &stim, &[], &cl, seed);
        }
    };
}

arb_equiv!(
    equiv_chisel_arbiter, ChiselArbiterCL<u64, 3>, ChiselArbiterCL::<u64, 3>::construct(),
    "chisel_arbiter",
    EmitConfig::new("ChiselArbiterCL").type_param("T", "u64").const_param("N", 3).field_len("req", 3),
    0xA2B0_0001,
    |data: u64, _flag: bool| data,
    |data: u64, _flag: bool| hx(data as u128)
);
arb_equiv!(
    equiv_chisel_rr_arbiter, ChiselRrArbiterCL<u64, 3>, ChiselRrArbiterCL::<u64, 3>::construct(),
    "chisel_rr_arbiter",
    EmitConfig::new("ChiselRrArbiterCL").type_param("T", "u64").const_param("N", 3).field_len("req", 3),
    0xA2B0_0002,
    |data: u64, _flag: bool| data,
    |data: u64, _flag: bool| hx(data as u128)
);
arb_equiv!(
    equiv_prim_arbiter_fixed, PrimArbiterFixedCL<u64, 3>, PrimArbiterFixedCL::<u64, 3>::construct(),
    "prim_arbiter_fixed",
    EmitConfig::new("PrimArbiterFixedCL").type_param("T", "u64").const_param("N", 3).field_len("req", 3),
    0xA2B0_0003,
    |data: u64, _flag: bool| data,
    |data: u64, _flag: bool| hx(data as u128)
);
arb_equiv!(
    equiv_chisel_locking_arbiter, ChiselLockingArbiterCL<u64, 3, 2>,
    ChiselLockingArbiterCL::<u64, 3, 2>::construct(),
    "chisel_locking_arbiter",
    EmitConfig::new("ChiselLockingArbiterCL").type_param("T", "u64").const_param("N", 3).const_param("COUNT", 2).field_len("req", 3),
    0xA2B0_0004,
    |data: u64, flag: bool| LockBeat { data, wants_lock: flag },
    |data: u64, flag: bool| pack_hex(&[(data as u128, 64), (flag as u128, 1)])
);
arb_equiv!(
    equiv_chisel_locking_rr_arbiter, ChiselLockingRrArbiterCL<u64, 3, 2>,
    ChiselLockingRrArbiterCL::<u64, 3, 2>::construct(),
    "chisel_locking_rr_arbiter",
    EmitConfig::new("ChiselLockingRrArbiterCL").type_param("T", "u64").const_param("N", 3).const_param("COUNT", 2).field_len("req", 3),
    0xA2B0_0005,
    |data: u64, flag: bool| LockBeat { data, wants_lock: flag },
    |data: u64, flag: bool| pack_hex(&[(data as u128, 64), (flag as u128, 1)])
);
arb_equiv!(
    equiv_chisel_lock_until_release_rr, ChiselLockUntilReleaseRrArbiterCL<u64, 3>,
    ChiselLockUntilReleaseRrArbiterCL::<u64, 3>::construct(),
    "chisel_lock_until_release_rr",
    EmitConfig::new("ChiselLockUntilReleaseRrArbiterCL").type_param("T", "u64").const_param("N", 3).field_len("req", 3),
    0xA2B0_0006,
    |data: u64, flag: bool| ReleaseBeat { data, release: flag },
    |data: u64, flag: bool| pack_hex(&[(data as u128, 64), (flag as u128, 1)])
);
arb_equiv!(
    equiv_cc_stream_arbiter_rr, CcStreamArbiterCL<u64, 3>,
    CcStreamArbiterCL::<u64, 3>::construct(CcArbMode::RoundRobin),
    "cc_stream_arbiter_rr",
    EmitConfig::new("CcStreamArbiterCL").type_param("T", "u64").const_param("N", 3).field_len("req", 3)
        .config_value("mode", "CcArbMode::RoundRobin"),
    0xA2B0_0007,
    |data: u64, _flag: bool| data,
    |data: u64, _flag: bool| hx(data as u128)
);
arb_equiv!(
    equiv_cc_stream_arbiter_prio, CcStreamArbiterCL<u64, 3>,
    CcStreamArbiterCL::<u64, 3>::construct(CcArbMode::Priority),
    "cc_stream_arbiter_prio",
    EmitConfig::new("CcStreamArbiterCL").type_param("T", "u64").const_param("N", 3).field_len("req", 3)
        .config_value("mode", "CcArbMode::Priority"),
    0xA2B0_0008,
    |data: u64, _flag: bool| data,
    |data: u64, _flag: bool| hx(data as u128)
);
// ------------------- packet (tranche 9) -------------------
//
// PacketBeat<u64,u32> packs {first,last,payload,param} MSB-first.
// Directed prefix is packet-shaped: multi-beat packets from
// competing masters / to changing routes, single-beat packets,
// downstream stall mid-packet; randomized tail keeps beats
// mostly well-formed (first..last runs) with occasional
// back-to-back packets.

fn pack_beat(b: PacketBeat<u64, u32>) -> String {
    pack_hex(&[
        (b.first as u128, 1),
        (b.last as u128, 1),
        (b.payload as u128, 64),
        (b.param as u128, 32),
    ])
}

#[derive(Clone, Copy)]
struct PktArbCycle {
    valid: [bool; 3],
    beat: [PacketBeat<u64, u32>; 3],
    deq: bool,
    peek: bool,
}

fn pkt_arb_stimulus(seed: u64, random_cycles: usize) -> Vec<PktArbCycle> {
    // (valid mask, first mask, last mask, deq)
    let d: &[(u8, u8, u8, bool)] = &[
        (0b000, 0, 0, true),
        (0b001, 0b001, 0, true),
        (0b111, 0b110, 0, true),
        (0b111, 0, 0b001, true),
        (0b111, 0, 0, false),
        (0b111, 0, 0b010, true),
        (0b101, 0b100, 0, true),
        (0b101, 0, 0b101, true),
        (0b010, 0b010, 0b010, true),
        (0b111, 0b111, 0b111, true),
        (0b111, 0b111, 0, true),
        (0b111, 0, 0b111, true),
        (0b000, 0, 0, true),
        (0b100, 0b100, 0, false),
        (0b100, 0, 0b100, true),
    ];
    let mut cycles = Vec::new();
    let mut seq = 0u64;
    for &(vm, fm, lm, deq) in d {
        let mut valid = [false; 3];
        let mut beat = [PacketBeat::new(false, false, 0, 0); 3];
        for i in 0..3 {
            valid[i] = vm >> i & 1 == 1;
            beat[i] = PacketBeat::new(fm >> i & 1 == 1, lm >> i & 1 == 1, 0x1000 + seq * 16 + i as u64, seq as u32);
        }
        seq += 1;
        cycles.push(PktArbCycle { valid, beat, deq, peek: true });
    }
    let mut rng = Rng::new(seed);
    // Per-master packet state for well-formed randomized beats.
    let mut in_pkt = [false; 3];
    for _ in 0..random_cycles {
        let mut valid = [false; 3];
        let mut beat = [PacketBeat::new(false, false, 0, 0); 3];
        for i in 0..3 {
            valid[i] = rng.bit(60);
            let first = !in_pkt[i];
            let last = rng.bit(40);
            beat[i] = PacketBeat::new(first, last, 0x2000 + seq * 16 + i as u64, (seq % 251) as u32);
            if valid[i] {
                in_pkt[i] = !last;
            }
        }
        seq += 1;
        cycles.push(PktArbCycle { valid, beat, deq: rng.bit(70), peek: rng.bit(50) });
    }
    cycles
}

#[test]
fn equiv_packet_arbiter() {
    let seed = 0x9A70_0001u64;
    let cycles = pkt_arb_stimulus(seed, 170);
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            for i in 0..3 {
                stim_put(&mut m, &format!("enq_{i}"), c.valid[i], Some(pack_beat(c.beat[i])));
            }
            stim_put(&mut m, "deq", c.deq, None);
            stim_put(&mut m, "peek", c.peek, None);
            stim_put(&mut m, "grant", true, None);
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(PacketArbiterCL::<u64, u32, 3>::construct());
    let enq0 = ext(&mut sim, &dut, "enq_0", PacketArbiterCL::<u64, u32, 3>::enq_ref(0));
    let enq1 = ext(&mut sim, &dut, "enq_1", PacketArbiterCL::<u64, u32, 3>::enq_ref(1));
    let enq2 = ext(&mut sim, &dut, "enq_2", PacketArbiterCL::<u64, u32, 3>::enq_ref(2));
    let deq = ext(&mut sim, &dut, "deq", PacketArbiterCL::<u64, u32, 3>::deq_ref());
    let peek = ext(&mut sim, &dut, "peek", PacketArbiterCL::<u64, u32, 3>::peek_ref());
    let grant = ext(&mut sim, &dut, "grant", PacketArbiterCL::<u64, u32, 3>::grant_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            enq0.part(&obs, c.valid[0], c.beat[0], pack_unit),
            enq1.part(&obs, c.valid[1], c.beat[1], pack_unit),
            enq2.part(&obs, c.valid[2], c.beat[2], pack_unit),
            deq.part(&obs, c.deq, (), pack_beat),
            peek.part(&obs, c.peek, (), pack_beat),
            grant.part(&obs, true, (), pack_u32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "packet_arbiter",
        &src1("packet.rs", stdlib_src!("packet.rs")),
        &EmitConfig::new("PacketArbiterCL")
            .type_param("T", "u64").type_param("P", "u32").const_param("N", 3)
            .field_len("req", 3).field_len("ongoing", 3),
        &stim, &[], &cl, seed,
    );
}

#[derive(Clone, Copy)]
struct PktDispCycle {
    sel: Option<u32>,
    enq: bool,
    beat: PacketBeat<u64, u32>,
    deq: [bool; 3],
    peek: [bool; 3],
}

fn pkt_disp_stimulus(seed: u64, random_cycles: usize) -> Vec<PktDispCycle> {
    // (sel, first, last, deq mask); sel=None: no set_sel this cycle
    // (route held / invalid-route sink path), sel=3: out-of-range
    // route for N=3 (invalid, sunk).
    let d: &[(Option<u32>, bool, bool, u8)] = &[
        (Some(0), true, false, 0b001),
        (Some(1), false, false, 0b111),
        (Some(2), false, true, 0b111),
        (Some(2), true, true, 0b100),
        (Some(3), true, false, 0b111),
        (None, false, true, 0b111),
        (Some(1), true, false, 0b000),
        (Some(1), false, false, 0b010),
        (Some(0), false, true, 0b111),
        (Some(0), true, true, 0b001),
        (None, true, true, 0b111),
        (Some(2), true, false, 0b100),
        (Some(2), false, true, 0b000),
        (Some(2), true, true, 0b100),
    ];
    let mut cycles = Vec::new();
    let mut seq = 0u64;
    for &(sel, first, last, dm) in d {
        cycles.push(PktDispCycle {
            sel,
            enq: true,
            beat: PacketBeat::new(first, last, 0x3000 + seq, seq as u32),
            deq: [dm & 1 != 0, dm & 2 != 0, dm & 4 != 0],
            peek: [true, true, true],
        });
        seq += 1;
    }
    let mut rng = Rng::new(seed);
    let mut in_pkt = false;
    for _ in 0..random_cycles {
        let sel = if rng.bit(85) { Some(rng.range(4) as u32) } else { None };
        let enq = rng.bit(80);
        let first = !in_pkt;
        let last = rng.bit(40);
        if enq {
            in_pkt = !last;
        }
        cycles.push(PktDispCycle {
            sel,
            enq,
            beat: PacketBeat::new(first, last, 0x4000 + seq, (seq % 251) as u32),
            deq: [rng.bit(60), rng.bit(60), rng.bit(60)],
            peek: [rng.bit(50), rng.bit(50), rng.bit(50)],
        });
        seq += 1;
    }
    cycles
}

macro_rules! packet_dispatcher_equiv {
    ($test:ident, $one_hot:expr, $name:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let cycles = pkt_disp_stimulus(seed, 170);
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "set_sel", c.sel.is_some(), Some(hx(c.sel.unwrap_or(0) as u128)));
                    stim_put(&mut m, "enq", c.enq, Some(pack_beat(c.beat)));
                    for i in 0..3 {
                        stim_put(&mut m, &format!("deq_{i}"), c.deq[i], None);
                        stim_put(&mut m, &format!("peek_{i}"), c.peek[i], None);
                    }
                    stim_put(&mut m, "route", true, None);
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(PacketDispatcherCL::<u64, u32, 3, $one_hot>::construct());
            let set_sel = ext(&mut sim, &dut, "set_sel", PacketDispatcherCL::<u64, u32, 3, $one_hot>::set_sel_ref());
            let enq = ext(&mut sim, &dut, "enq", PacketDispatcherCL::<u64, u32, 3, $one_hot>::enq_ref());
            let deq0 = ext(&mut sim, &dut, "deq_0", PacketDispatcherCL::<u64, u32, 3, $one_hot>::deq_ref(0));
            let deq1 = ext(&mut sim, &dut, "deq_1", PacketDispatcherCL::<u64, u32, 3, $one_hot>::deq_ref(1));
            let deq2 = ext(&mut sim, &dut, "deq_2", PacketDispatcherCL::<u64, u32, 3, $one_hot>::deq_ref(2));
            let peek0 = ext(&mut sim, &dut, "peek_0", PacketDispatcherCL::<u64, u32, 3, $one_hot>::peek_ref(0));
            let peek1 = ext(&mut sim, &dut, "peek_1", PacketDispatcherCL::<u64, u32, 3, $one_hot>::peek_ref(1));
            let peek2 = ext(&mut sim, &dut, "peek_2", PacketDispatcherCL::<u64, u32, 3, $one_hot>::peek_ref(2));
            let route = ext(&mut sim, &dut, "route", PacketDispatcherCL::<u64, u32, 3, $one_hot>::route_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    set_sel.part(&obs, c.sel.is_some(), c.sel.unwrap_or(0), pack_unit),
                    enq.part(&obs, c.enq, c.beat, pack_unit),
                    deq0.part(&obs, c.deq[0], (), pack_beat),
                    deq1.part(&obs, c.deq[1], (), pack_beat),
                    deq2.part(&obs, c.deq[2], (), pack_beat),
                    peek0.part(&obs, c.peek[0], (), pack_beat),
                    peek1.part(&obs, c.peek[1], (), pack_beat),
                    peek2.part(&obs, c.peek[2], (), pack_beat),
                    route.part(&obs, true, (), pack_u32),
                ];
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check(
                $name,
                &src1("packet.rs", stdlib_src!("packet.rs")),
                &EmitConfig::new("PacketDispatcherCL")
                    .type_param("T", "u64").type_param("P", "u32").const_param("N", 3)
                    .const_param("ONE_HOT", $one_hot as i64)
                    .field_len("sel_mark", 3).field_len("taken", 3)
                    .field_len("peek", 3).field_len("deq", 3),
                &stim, &[], &cl, seed,
            );
        }
    };
}
packet_dispatcher_equiv!(equiv_packet_dispatcher, false, "packet_dispatcher", 0x9A70_0002);
packet_dispatcher_equiv!(equiv_packet_dispatcher_one_hot, true, "packet_dispatcher_oh", 0x9A70_0003);

// ------------------- gearbox (tranche 9) -------------------

macro_rules! gearbox_equiv {
    ($test:ident, $i_dw:expr, $o_dw:expr, $msb:expr, $name:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            // Directed: fill to full (level == LCM-I_DW boundary),
            // enq attempts while full, deq+enq same cycle, drain
            // past empty; then randomized enq/deq/peek.
            let mut cycles: Vec<(bool, u64, bool, bool)> = Vec::new();
            let mut seq = 0xA0u64;
            for i in 0..10 {
                cycles.push((true, seq + i, i >= 6, true));
            }
            for i in 0..8 {
                cycles.push((i % 2 == 0, seq + 0x40 + i, true, true));
            }
            cycles.push((false, 0, true, true));
            cycles.push((false, 0, true, true));
            seq += 0x100;
            let mut rng = Rng::new(seed);
            for _ in 0..170 {
                let enq = rng.bit(60);
                cycles.push((enq, seq, rng.bit(55), rng.bit(50)));
                if enq {
                    seq += 1;
                }
            }
            let i_mask: u64 = if $i_dw >= 64 { u64::MAX } else { (1u64 << $i_dw) - 1 };
            let stim: Stim = cycles
                .iter()
                .map(|&(enq, arg, deq, peek)| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "enq", enq, Some(hx((arg & i_mask) as u128)));
                    stim_put(&mut m, "deq", deq, None);
                    stim_put(&mut m, "peek", peek, None);
                    stim_put(&mut m, "level", true, None);
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(GearboxCL::<$i_dw, $o_dw, 64, $msb>::construct());
            let enq = ext(&mut sim, &dut, "enq", GearboxCL::<$i_dw, $o_dw, 64, $msb>::enq_ref());
            let deq = ext(&mut sim, &dut, "deq", GearboxCL::<$i_dw, $o_dw, 64, $msb>::deq_ref());
            let peek = ext(&mut sim, &dut, "peek", GearboxCL::<$i_dw, $o_dw, 64, $msb>::peek_ref());
            let level = ext(&mut sim, &dut, "level", GearboxCL::<$i_dw, $o_dw, 64, $msb>::level_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for &(enqv, arg, deqv, peekv) in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    enq.part(&obs, enqv, Bits::<$i_dw>::from_u64(arg & i_mask), pack_unit),
                    deq.part(&obs, deqv, (), pack_bits::<$o_dw>),
                    peek.part(&obs, peekv, (), pack_bits::<$o_dw>),
                    level.part(&obs, true, (), pack_u32),
                ];
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check(
                $name,
                &src1("gearbox.rs", stdlib_src!("gearbox.rs")),
                &EmitConfig::new("GearboxCL")
                    .const_param("I_DW", $i_dw).const_param("O_DW", $o_dw)
                    .const_param("LCM", 64).const_param("MSB_FIRST", $msb as i64),
                &stim, &[], &cl, seed,
            );
        }
    };
}
// deq/peek return Bits<O_DW>; pack_bits32 is exact for O_DW=32 and
// for O_DW=8 the value is < 256 so the hex compare still holds.
gearbox_equiv!(equiv_gearbox_8_32, 8, 32, false, "gearbox_8_32", 0x6EA2_0001);
gearbox_equiv!(equiv_gearbox_32_8_msb, 32, 8, true, "gearbox_32_8_msb", 0x6EA2_0002);
// ------------------- replacement (tranche 10) -------------------

macro_rules! lru_equiv {
    ($test:ident, $comp:ty, $name:expr, $cfg:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            // Directed: touch every way in order, reverse order,
            // repeated same way, victim-way touches; randomized
            // touches (WAYS=4, touch in 0..4) with idle cycles.
            let mut cycles: Vec<Option<u32>> = vec![
                Some(0), Some(1), Some(2), Some(3),
                Some(3), Some(2), Some(1), Some(0),
                Some(0), Some(0), None, Some(2), Some(2), None,
            ];
            let mut rng = Rng::new(seed);
            for _ in 0..170 {
                cycles.push(if rng.bit(85) { Some(rng.range(4) as u32) } else { None });
            }
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "access", c.is_some(), Some(hx(c.unwrap_or(0) as u128)));
                    stim_put(&mut m, "way", true, None);
                    stim_put(&mut m, "state_read", true, None);
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(<$comp>::construct());
            let access = ext(&mut sim, &dut, "access", <$comp>::access_ref());
            let way = ext(&mut sim, &dut, "way", <$comp>::way_ref());
            let state_read = ext(&mut sim, &dut, "state_read", <$comp>::state_read_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    access.part(&obs, c.is_some(), c.unwrap_or(0), pack_unit),
                    way.part(&obs, true, (), pack_u32),
                    state_read.part(&obs, true, (), pack_bits32),
                ];
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check($name, &src1("replacement.rs", stdlib_src!("replacement.rs")), &$cfg, &stim, &[], &cl, seed);
        }
    };
}
lru_equiv!(
    equiv_pseudo_lru, PseudoLruCL<4>, "pseudo_lru4",
    EmitConfig::new("PseudoLruCL").const_param("WAYS", 4), 0x12A0_0001
);
lru_equiv!(
    equiv_true_lru, TrueLruCL<4>, "true_lru4",
    EmitConfig::new("TrueLruCL").const_param("WAYS", 4), 0x12A0_0002
);

/// ReorderQueueCamCL<u64,4>: enq{tag,data} / query(tag) / deq(tag),
/// Option<u64> returns. Directed: fill all 4 slots, enq while full
/// (ready low), query hit/miss, deq hit/miss, tag reuse after deq;
/// randomized enq/query/deq over a small tag space (collisions).
#[test]
fn equiv_reorder_queue_cam() {
    let seed = 0x12A0_0003u64;
    #[derive(Clone, Copy)]
    struct Cyc {
        enq: Option<(u32, u64)>,
        query: u32,
        deq: Option<u32>,
    }
    let mut cycles: Vec<Cyc> = vec![
        Cyc { enq: Some((1, 0x11)), query: 1, deq: None },
        Cyc { enq: Some((2, 0x22)), query: 2, deq: Some(9) },
        Cyc { enq: Some((3, 0x33)), query: 9, deq: None },
        Cyc { enq: Some((4, 0x44)), query: 4, deq: None },
        Cyc { enq: Some((5, 0x55)), query: 5, deq: Some(2) },
        Cyc { enq: Some((5, 0x55)), query: 5, deq: None },
        Cyc { enq: None, query: 2, deq: Some(2) },
        Cyc { enq: Some((2, 0x222)), query: 2, deq: Some(1) },
        Cyc { enq: None, query: 1, deq: Some(3) },
        Cyc { enq: None, query: 3, deq: Some(4) },
        Cyc { enq: None, query: 4, deq: Some(5) },
        Cyc { enq: None, query: 5, deq: Some(2) },
        Cyc { enq: None, query: 2, deq: Some(2) },
    ];
    let mut rng = Rng::new(seed);
    let mut seq = 0x1000u64;
    for _ in 0..170 {
        seq += 1;
        cycles.push(Cyc {
            enq: if rng.bit(55) { Some((rng.range(8) as u32, seq)) } else { None },
            query: rng.range(8) as u32,
            deq: if rng.bit(55) { Some(rng.range(8) as u32) } else { None },
        });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            let (tag, data) = c.enq.unwrap_or((0, 0));
            stim_put(&mut m, "enq", c.enq.is_some(),
                Some(pack_hex(&[(tag as u128, 32), (data as u128, 64)])));
            stim_put(&mut m, "query", true, Some(hx(c.query as u128)));
            stim_put(&mut m, "deq", c.deq.is_some(), Some(hx(c.deq.unwrap_or(0) as u128)));
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(ReorderQueueCamCL::<u64, 4>::construct());
    let enq = ext(&mut sim, &dut, "enq", ReorderQueueCamCL::<u64, 4>::enq_ref());
    let query = ext(&mut sim, &dut, "query", ReorderQueueCamCL::<u64, 4>::query_ref());
    let deq = ext(&mut sim, &dut, "deq", ReorderQueueCamCL::<u64, 4>::deq_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let (tag, data) = c.enq.unwrap_or((0, 0));
        let mut parts = vec![
            enq.part(&obs, c.enq.is_some(), ReorderEnq { tag, data }, pack_unit),
            query.part(&obs, true, c.query, pack_opt_u64),
            deq.part(&obs, c.deq.is_some(), c.deq.unwrap_or(0), pack_opt_u64),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "reorder_queue_cam",
        &src1("replacement.rs", stdlib_src!("replacement.rs")),
        &EmitConfig::new("ReorderQueueCamCL")
            .type_param("T", "u64").const_param("N", 4)
            .field_len("data", 4).field_len("tags", 4).field_len("free", 4),
        &stim, &[], &cl, seed,
    );
}

// ------------------- keccak (arith round 3) -------------------

fn pack_keccak_state(s: &KeccakState) -> String {
    // [u64; 25] array: element 0 at the LSB end.
    let parts: Vec<(u128, u32)> = (0..25).rev().map(|i| (s.lanes[i] as u128, 64)).collect();
    pack_hex(&parts)
}

/// KeccakF1600CL: issue(state) when ready, 24-round engine,
/// ready/busy/valid/state_out queries every cycle. Directed:
/// zero state, single-lane state, issue attempts while busy,
/// back-to-back issues; randomized states with idle gaps.
/// state_out is compared every cycle (holds last result).
#[test]
fn equiv_keccak_f1600() {
    let seed = 0xCECC_0001u64;
    let mut rng = Rng::new(seed);
    let mut cycles: Vec<Option<KeccakState>> = Vec::new();
    let zero = KeccakState { lanes: [0; 25] };
    let mut one = KeccakState { lanes: [0; 25] };
    one.lanes[0] = 1;
    one.lanes[24] = 0x8000_0000_0000_0000;
    // Issue, busy-issue attempts, wait out 24 rounds, re-issue.
    cycles.push(Some(zero));
    cycles.push(Some(one));
    for _ in 0..26 {
        cycles.push(None);
    }
    cycles.push(Some(one));
    for _ in 0..26 {
        cycles.push(None);
    }
    for _ in 0..5 {
        let mut st = KeccakState { lanes: [0; 25] };
        for lane in st.lanes.iter_mut() {
            *lane = rng.next();
        }
        cycles.push(Some(st));
        // Random idle gap 20..30 cycles (sometimes issue-early
        // attempts are covered by the directed prefix).
        let gap = 20 + rng.range(10) as usize;
        for _ in 0..gap {
            cycles.push(None);
        }
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            stim_put(&mut m, "issue", c.is_some(),
                Some(c.as_ref().map(pack_keccak_state).unwrap_or_else(|| "0".to_string())));
            for q in ["ready", "busy", "valid", "state_out"] {
                stim_put(&mut m, q, true, None);
            }
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(KeccakF1600CL::construct());
    let issue = ext(&mut sim, &dut, "issue", KeccakF1600CL::issue_ref());
    let ready = ext(&mut sim, &dut, "ready", KeccakF1600CL::ready_ref());
    let busy = ext(&mut sim, &dut, "busy", KeccakF1600CL::busy_ref());
    let valid = ext(&mut sim, &dut, "valid", KeccakF1600CL::valid_ref());
    let state_out = ext(&mut sim, &dut, "state_out", KeccakF1600CL::state_out_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(), c.unwrap_or(zero), pack_unit),
            ready.part(&obs, true, (), pack_bool),
            busy.part(&obs, true, (), pack_bool),
            valid.part(&obs, true, (), pack_bool),
            state_out.part(&obs, true, (), |s: KeccakState| pack_keccak_state(&s)),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "keccak_f1600",
        &src1("keccak.rs", stdlib_src!("keccak.rs")),
        &EmitConfig::new("KeccakF1600CL"),
        &stim, &[], &cl, seed,
    );
}
// ------------------- ram / ram_rom_ecc / ram_banked -------------------

fn pack_reg_write(w: RegFileWrite<32>) -> String {
    pack_hex(&[(w.addr as u128, 32), (w.data.to_u64() as u128, 32)])
}

/// RegFile2r1wCL<32,16,true> with Rdw::New forwarding (config
/// specialized in SV): write claim + two async reads per cycle.
/// Directed: zero-reg write/read, same-cycle write->read forward
/// on both ports, overwrite; randomized addr/data.
#[test]
fn equiv_regfile_2r1w_new() {
    let seed = 0x2A00_0001u64;
    #[derive(Clone, Copy)]
    struct Cyc { wr: Option<(u32, u64)>, r0: u32, r1: u32 }
    // Fill first: SV state init is the poison default (the
    // RamInit::Zero construct seeding has no SV counterpart), so
    // every entry is written before any read of it.
    let mut cycles: Vec<Cyc> = (0..16u32)
        .map(|i| Cyc { wr: Some((i, 0x1000 + i as u64)), r0: i, r1: 0 })
        .collect();
    cycles.extend([
        Cyc { wr: Some((0, 0xdead)), r0: 0, r1: 1 },
        Cyc { wr: Some((1, 0x1111)), r0: 1, r1: 0 },
        Cyc { wr: None, r0: 1, r1: 2 },
        Cyc { wr: Some((1, 0x9999)), r0: 1, r1: 1 },
        Cyc { wr: None, r0: 15, r1: 0 },
        Cyc { wr: Some((15, 0xffff)), r0: 15, r1: 15 },
        Cyc { wr: None, r0: 15, r1: 2 },
    ]);
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            wr: if rng.bit(70) { Some((rng.range(16) as u32, rng.next() & 0xffff_ffff)) } else { None },
            r0: rng.range(16) as u32,
            r1: rng.range(16) as u32,
        });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            let (a, d) = c.wr.unwrap_or((0, 0));
            stim_put(&mut m, "write", c.wr.is_some(),
                Some(pack_reg_write(RegFileWrite { addr: a, data: Bits::<32>::from_u64(d) })));
            stim_put(&mut m, "read0", true, Some(hx(c.r0 as u128)));
            stim_put(&mut m, "read1", true, Some(hx(c.r1 as u128)));
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(RegFile2r1wCL::<32, 16, true>::construct_with(Rdw::New, RamInit::Zero));
    let write = ext(&mut sim, &dut, "write", RegFile2r1wCL::<32, 16, true>::write_ref());
    let read0 = ext(&mut sim, &dut, "read0", RegFile2r1wCL::<32, 16, true>::read0_ref());
    let read1 = ext(&mut sim, &dut, "read1", RegFile2r1wCL::<32, 16, true>::read1_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let (a, d) = c.wr.unwrap_or((0, 0));
        let mut parts = vec![
            write.part(&obs, c.wr.is_some(), RegFileWrite { addr: a, data: Bits::<32>::from_u64(d) }, pack_unit),
            read0.part(&obs, true, c.r0, pack_bits32),
            read1.part(&obs, true, c.r1, pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "regfile_2r1w_new",
        &src1("ram.rs", stdlib_src!("ram.rs")),
        &EmitConfig::new("RegFile2r1wCL")
            .const_param("W", 32).const_param("DEPTH", 16).const_param("ZERO_REG", 1)
            .config_value("rdw", "Rdw::New").config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
        &stim, &[], &cl, seed,
    );
}

/// RegFile3r2wCL<32,16,true>, Rdw::Old + Ww::HighWins defaults:
/// two write claims (same-address WW directed) + three reads.
#[test]
fn equiv_regfile_3r2w() {
    let seed = 0x2A00_0002u64;
    #[derive(Clone, Copy)]
    struct Cyc { w0: Option<(u32, u64)>, w1: Option<(u32, u64)>, r: [u32; 3] }
    // Fill first (SV poison-default valid bits; see 2r1w test).
    let mut cycles: Vec<Cyc> = (0..8u32)
        .map(|i| Cyc {
            w0: Some((i, 0x1000 + i as u64)),
            w1: Some((i + 8, 0x2000 + i as u64)),
            r: [0, 0, 0],
        })
        .collect();
    cycles.extend([
        Cyc { w0: Some((3, 0x3333)), w1: Some((3, 0x4444)), r: [3, 3, 0] },
        Cyc { w0: None, w1: None, r: [3, 0, 1] },
        Cyc { w0: Some((0, 0xdead)), w1: Some((1, 0x1111)), r: [0, 1, 3] },
        Cyc { w0: Some((5, 0x5555)), w1: Some((6, 0x6666)), r: [5, 6, 5] },
        Cyc { w0: None, w1: Some((5, 0x7777)), r: [5, 5, 6] },
        Cyc { w0: None, w1: None, r: [5, 6, 1] },
    ]);
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            w0: if rng.bit(60) { Some((rng.range(16) as u32, rng.next() & 0xffff_ffff)) } else { None },
            w1: if rng.bit(60) { Some((rng.range(16) as u32, rng.next() & 0xffff_ffff)) } else { None },
            r: [rng.range(16) as u32, rng.range(16) as u32, rng.range(16) as u32],
        });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            for (name, w) in [("write0", c.w0), ("write1", c.w1)] {
                let (a, d) = w.unwrap_or((0, 0));
                stim_put(&mut m, name, w.is_some(),
                    Some(pack_reg_write(RegFileWrite { addr: a, data: Bits::<32>::from_u64(d) })));
            }
            for i in 0..3 {
                stim_put(&mut m, &format!("read{i}"), true, Some(hx(c.r[i] as u128)));
            }
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(RegFile3r2wCL::<32, 16, true>::construct());
    let write0 = ext(&mut sim, &dut, "write0", RegFile3r2wCL::<32, 16, true>::write0_ref());
    let write1 = ext(&mut sim, &dut, "write1", RegFile3r2wCL::<32, 16, true>::write1_ref());
    let read0 = ext(&mut sim, &dut, "read0", RegFile3r2wCL::<32, 16, true>::read0_ref());
    let read1 = ext(&mut sim, &dut, "read1", RegFile3r2wCL::<32, 16, true>::read1_ref());
    let read2 = ext(&mut sim, &dut, "read2", RegFile3r2wCL::<32, 16, true>::read2_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let (a0, d0) = c.w0.unwrap_or((0, 0));
        let (a1, d1) = c.w1.unwrap_or((0, 0));
        let mut parts = vec![
            write0.part(&obs, c.w0.is_some(), RegFileWrite { addr: a0, data: Bits::<32>::from_u64(d0) }, pack_unit),
            write1.part(&obs, c.w1.is_some(), RegFileWrite { addr: a1, data: Bits::<32>::from_u64(d1) }, pack_unit),
            read0.part(&obs, true, c.r[0], pack_bits32),
            read1.part(&obs, true, c.r[1], pack_bits32),
            read2.part(&obs, true, c.r[2], pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "regfile_3r2w",
        &src1("ram.rs", stdlib_src!("ram.rs")),
        &EmitConfig::new("RegFile3r2wCL")
            .const_param("W", 32).const_param("DEPTH", 16).const_param("ZERO_REG", 1)
            .config_value("rdw", "Rdw::Old").config_value("ww", "Ww::HighWins")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
        &stim, &[], &cl, seed,
    );
}

const ROM_CONTENTS: [u64; 8] = [
    0x1000_0000, 0x2000_0001, 0x3000_0002, 0x4000_0003,
    0x5000_0004, 0x6000_0005, 0x7000_0006, 0x8000_0007,
];

fn rom_contents() -> [Bits<32>; 8] {
    ROM_CONTENTS.map(Bits::<32>::from_u64)
}

fn rom_config_literal() -> String {
    // [Bits<32>; 8] packed element 0 at the LSB end.
    let parts: Vec<(u128, u32)> = (0..8).rev().map(|i| (ROM_CONTENTS[i] as u128, 32)).collect();
    format!("256'h{}", pack_hex(&parts))
}

/// RomAsyncCL<32,8>: combinational read over construct contents
/// (packed-literal config). Directed sweep of all addresses,
/// then randomized reads.
#[test]
fn equiv_rom_async() {
    let seed = 0x2A00_0003u64;
    let mut addrs: Vec<u32> = (0..8).collect();
    addrs.extend([7, 0, 3, 3]);
    let mut rng = Rng::new(seed);
    for _ in 0..120 {
        addrs.push(rng.range(8) as u32);
    }
    let stim: Stim = addrs
        .iter()
        .map(|a| {
            let mut m = BTreeMap::new();
            stim_put(&mut m, "read", true, Some(hx(*a as u128)));
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(RomAsyncCL::<32, 8>::construct(rom_contents()));
    let read = ext(&mut sim, &dut, "read", RomAsyncCL::<32, 8>::read_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for a in &addrs {
        let obs = new_obs();
        let mut parts = vec![read.part(&obs, true, *a, pack_bits32)];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "rom_async",
        &src1("ram_rom_ecc.rs", stdlib_src!("ram_rom_ecc.rs")),
        &EmitConfig::new("RomAsyncCL")
            .const_param("W", 32).const_param("DEPTH", 8)
            .config_value("contents", &rom_config_literal())
            .field_len("contents", 8),
        &stim, &[], &cl, seed,
    );
}

/// RomSyncCL<32,8>: req/rsp pulse + rvalid/rdata queries.
#[test]
fn equiv_rom_sync() {
    let seed = 0x2A00_0004u64;
    #[derive(Clone, Copy)]
    struct Cyc { req: Option<u32>, rsp: bool }
    let mut cycles: Vec<Cyc> = vec![
        Cyc { req: None, rsp: true },
        Cyc { req: Some(0), rsp: false },
        Cyc { req: Some(1), rsp: true },
        Cyc { req: None, rsp: true },
        Cyc { req: None, rsp: true },
        Cyc { req: Some(7), rsp: false },
        Cyc { req: Some(7), rsp: false },
        Cyc { req: None, rsp: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..150 {
        cycles.push(Cyc {
            req: if rng.bit(70) { Some(rng.range(8) as u32) } else { None },
            rsp: rng.bit(70),
        });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            stim_put(&mut m, "req", c.req.is_some(), Some(hx(c.req.unwrap_or(0) as u128)));
            stim_put(&mut m, "rsp", c.rsp, None);
            stim_put(&mut m, "rvalid", true, None);
            stim_put(&mut m, "rdata", true, None);
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(RomSyncCL::<32, 8>::construct(rom_contents()));
    let req = ext(&mut sim, &dut, "req", RomSyncCL::<32, 8>::req_ref());
    let rsp = ext(&mut sim, &dut, "rsp", RomSyncCL::<32, 8>::rsp_ref());
    let rvalid = ext(&mut sim, &dut, "rvalid", RomSyncCL::<32, 8>::rvalid_ref());
    let rdata = ext(&mut sim, &dut, "rdata", RomSyncCL::<32, 8>::rdata_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req.part(&obs, c.req.is_some(), c.req.unwrap_or(0), pack_unit),
            rsp.part(&obs, c.rsp, (), pack_bits32),
            rvalid.part(&obs, true, (), pack_bool),
            rdata.part(&obs, true, (), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "rom_sync",
        &src1("ram_rom_ecc.rs", stdlib_src!("ram_rom_ecc.rs")),
        &EmitConfig::new("RomSyncCL")
            .const_param("W", 32).const_param("DEPTH", 8)
            .config_value("contents", &rom_config_literal())
            .field_len("contents", 8),
        &stim, &[], &cl, seed,
    );
}

fn pack_ecc_req(r: EccReq<32>) -> String {
    pack_hex(&[
        (r.write as u128, 1),
        (r.addr as u128, 32),
        (r.wdata.to_u64() as u128, 32),
        (r.wmask.to_u64() as u128, 32),
    ])
}

fn pack_ecc_rsp(r: EccRsp<32>) -> String {
    pack_hex(&[(r.rdata.to_u64() as u128, 32), (r.rerror.to_u64() as u128, 2)])
}

/// ParityRamCL<32,36,16,IN_PIPE,OUT_PIPE>: req/rsp + queries.
/// Directed: write/read-back, masked write, read unwritten
/// (zero-init), back-to-back reads; randomized addr/write/mask.
macro_rules! parity_ram_equiv {
    ($test:ident, $in_pipe:expr, $out_pipe:expr, $name:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            #[derive(Clone, Copy)]
            struct Cyc { req: Option<EccReq<32>>, rsp: bool }
            let wr = |addr: u32, wdata: u64, wmask: u64| EccReq {
                write: true, addr,
                wdata: Bits::<32>::from_u64(wdata),
                wmask: Bits::<32>::from_u64(wmask),
            };
            let rd = |addr: u32| EccReq {
                write: false, addr,
                wdata: Bits::<32>::ZERO, wmask: Bits::<32>::ZERO,
            };
            let mut cycles: Vec<Cyc> = vec![
                Cyc { req: Some(rd(0)), rsp: false },
                Cyc { req: Some(wr(0, 0xaaaa_aaaa, 0xffff_ffff)), rsp: true },
                Cyc { req: Some(rd(0)), rsp: true },
                Cyc { req: None, rsp: true },
                Cyc { req: Some(wr(0, 0x0000_ffff, 0x0000_ffff)), rsp: false },
                Cyc { req: Some(rd(0)), rsp: false },
                Cyc { req: Some(rd(1)), rsp: true },
                Cyc { req: Some(wr(15, 0x1234_5678, 0xffff_ffff)), rsp: true },
                Cyc { req: Some(rd(15)), rsp: true },
                Cyc { req: None, rsp: true },
                Cyc { req: None, rsp: true },
            ];
            let mut rng = Rng::new(seed);
            for _ in 0..170 {
                let addr = rng.range(16) as u32;
                let req = if rng.bit(80) {
                    Some(if rng.bit(50) {
                        // Parity RAM masks are per-byte 00/FF only.
                        let mut mask = 0u64;
                        for byte in 0..4 {
                            if rng.bit(70) {
                                mask |= 0xffu64 << (byte * 8);
                            }
                        }
                        wr(addr, rng.next() & 0xffff_ffff, mask)
                    } else {
                        rd(addr)
                    })
                } else {
                    None
                };
                cycles.push(Cyc { req, rsp: rng.bit(80) });
            }
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "req", c.req.is_some(),
                        Some(c.req.map(pack_ecc_req).unwrap_or_else(|| "0".to_string())));
                    stim_put(&mut m, "rsp", c.rsp, None);
                    for q in ["rvalid", "rdata", "rerror"] {
                        stim_put(&mut m, q, true, None);
                    }
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(ParityRamCL::<32, 36, 16, $in_pipe, $out_pipe>::construct());
            let req = ext(&mut sim, &dut, "req", ParityRamCL::<32, 36, 16, $in_pipe, $out_pipe>::req_ref());
            let rsp = ext(&mut sim, &dut, "rsp", ParityRamCL::<32, 36, 16, $in_pipe, $out_pipe>::rsp_ref());
            let rvalid = ext(&mut sim, &dut, "rvalid", ParityRamCL::<32, 36, 16, $in_pipe, $out_pipe>::rvalid_ref());
            let rdata = ext(&mut sim, &dut, "rdata", ParityRamCL::<32, 36, 16, $in_pipe, $out_pipe>::rdata_ref());
            let rerror = ext(&mut sim, &dut, "rerror", ParityRamCL::<32, 36, 16, $in_pipe, $out_pipe>::rerror_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    req.part(&obs, c.req.is_some(), c.req.unwrap_or(rd(0)), pack_unit),
                    rsp.part(&obs, c.rsp, (), pack_ecc_rsp),
                    rvalid.part(&obs, true, (), pack_bool),
                    rdata.part(&obs, true, (), pack_bits32),
                    rerror.part(&obs, true, (), pack_bits::<2>),
                ];
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check(
                $name,
                &src1("ram_rom_ecc.rs", stdlib_src!("ram_rom_ecc.rs")),
                &EmitConfig::new("ParityRamCL")
                    .const_param("W", 32).const_param("TW", 36).const_param("DEPTH", 16)
                    .const_param("IN_PIPE", $in_pipe as i64)
                    .const_param("OUT_PIPE", $out_pipe as i64)
                    .field_len("mem", 16),
                &stim, &[], &cl, seed,
            );
        }
    };
}
parity_ram_equiv!(equiv_parity_ram, false, false, "parity_ram", 0x2A00_0005);
parity_ram_equiv!(equiv_parity_ram_piped, true, true, "parity_ram_piped", 0x2A00_0006);

fn pack_banked_req(r: BankedReq) -> String {
    pack_hex(&[
        (r.addr as u128, 32),
        (r.we as u128, 1),
        (r.wdata as u128, 64),
        (r.wmask as u128, 8),
    ])
}

/// BankedRamCL<4,64>: two req ports (grant return), rsp slots +
/// rsp_take. Directed: same-bank conflict (port0 wins), diff-bank
/// parallel grants, rsp slot occupied denial, masked write;
/// randomized two-port traffic over 64 words.
#[test]
fn equiv_banked_ram() {
    let seed = 0x2A00_0007u64;
    #[derive(Clone, Copy)]
    struct Cyc { req: [Option<BankedReq>; 2], take: [bool; 2] }
    let wr = |addr: u32, wdata: u64, wmask: u8| BankedReq { addr, we: true, wdata, wmask };
    let rd = |addr: u32| BankedReq { addr, we: false, wdata: 0, wmask: 0 };
    let mut cycles: Vec<Cyc> = vec![
        Cyc { req: [Some(wr(0, 0x1111, 0xff)), Some(wr(4, 0x2222, 0xff))], take: [false, false] },
        Cyc { req: [Some(rd(0)), Some(rd(1))], take: [true, true] },
        Cyc { req: [None, None], take: [true, true] },
        Cyc { req: [Some(wr(8, 0x3333, 0x0f)), Some(rd(8))], take: [false, false] },
        Cyc { req: [Some(rd(8)), None], take: [true, true] },
        Cyc { req: [None, None], take: [true, false] },
        Cyc { req: [Some(rd(4)), Some(rd(4))], take: [false, false] },
        Cyc { req: [None, Some(rd(4))], take: [true, true] },
        Cyc { req: [None, None], take: [true, true] },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        let mut req = [None, None];
        for slot in req.iter_mut() {
            if rng.bit(65) {
                let addr = rng.range(64) as u32;
                *slot = Some(if rng.bit(50) {
                    wr(addr, rng.next(), rng.range(256) as u8)
                } else {
                    rd(addr)
                });
            }
        }
        cycles.push(Cyc { req, take: [rng.bit(70), rng.bit(70)] });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            for i in 0..2 {
                stim_put(&mut m, &format!("req_{i}"), c.req[i].is_some(),
                    Some(c.req[i].map(pack_banked_req).unwrap_or_else(|| "0".to_string())));
                stim_put(&mut m, &format!("rsp_{i}"), true, None);
                stim_put(&mut m, &format!("rsp_take_{i}"), c.take[i], None);
            }
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(BankedRamCL::<4, 64>::construct());
    let req0 = ext(&mut sim, &dut, "req_0", BankedRamCL::<4, 64>::req_ref(0));
    let req1 = ext(&mut sim, &dut, "req_1", BankedRamCL::<4, 64>::req_ref(1));
    let rsp0 = ext(&mut sim, &dut, "rsp_0", BankedRamCL::<4, 64>::rsp_ref(0));
    let rsp1 = ext(&mut sim, &dut, "rsp_1", BankedRamCL::<4, 64>::rsp_ref(1));
    let take0 = ext(&mut sim, &dut, "rsp_take_0", BankedRamCL::<4, 64>::rsp_take_ref(0));
    let take1 = ext(&mut sim, &dut, "rsp_take_1", BankedRamCL::<4, 64>::rsp_take_ref(1));
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req0.part(&obs, c.req[0].is_some(), c.req[0].unwrap_or(rd(0)), pack_bool),
            req1.part(&obs, c.req[1].is_some(), c.req[1].unwrap_or(rd(0)), pack_bool),
            rsp0.part(&obs, true, (), pack_opt_u64),
            rsp1.part(&obs, true, (), pack_opt_u64),
            take0.part(&obs, c.take[0], (), pack_unit),
            take1.part(&obs, c.take[1], (), pack_unit),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "banked_ram",
        &src1("ram_banked.rs", stdlib_src!("ram_banked.rs")),
        &EmitConfig::new("BankedRamCL")
            .const_param("BANKS", 4).const_param("DEPTH", 64)
            .field_len("req_p", 2).field_len("take_p", 2)
            .field_len("req", 2).field_len("rsp", 2).field_len("rsp_take", 2),
        &stim, &[], &cl, seed,
    );
}

/// TiledRamCL<16,64>: single req port + rsp/rsp_tile/rsp_take.
#[test]
fn equiv_tiled_ram() {
    let seed = 0x2A00_0008u64;
    #[derive(Clone, Copy)]
    struct Cyc { req: Option<BankedReq>, take: bool }
    let wr = |addr: u32, wdata: u64, wmask: u8| BankedReq { addr, we: true, wdata, wmask };
    let rd = |addr: u32| BankedReq { addr, we: false, wdata: 0, wmask: 0 };
    let mut cycles: Vec<Cyc> = vec![
        Cyc { req: Some(wr(0, 0xaaaa, 0xff)), take: false },
        Cyc { req: Some(wr(16, 0xbbbb, 0xff)), take: true },
        Cyc { req: Some(rd(0)), take: true },
        Cyc { req: Some(rd(16)), take: false },
        Cyc { req: Some(rd(32)), take: false },
        Cyc { req: None, take: true },
        Cyc { req: Some(wr(63, 0xcccc, 0x3c)), take: true },
        Cyc { req: Some(rd(63)), take: true },
        Cyc { req: None, take: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        let addr = rng.range(64) as u32;
        cycles.push(Cyc {
            req: if rng.bit(75) {
                Some(if rng.bit(50) { wr(addr, rng.next(), rng.range(256) as u8) } else { rd(addr) })
            } else {
                None
            },
            take: rng.bit(75),
        });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            stim_put(&mut m, "req", c.req.is_some(),
                Some(c.req.map(pack_banked_req).unwrap_or_else(|| "0".to_string())));
            stim_put(&mut m, "rsp", true, None);
            stim_put(&mut m, "rsp_tile", true, None);
            stim_put(&mut m, "rsp_take", c.take, None);
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(TiledRamCL::<16, 64>::construct());
    let req = ext(&mut sim, &dut, "req", TiledRamCL::<16, 64>::req_ref());
    let rsp = ext(&mut sim, &dut, "rsp", TiledRamCL::<16, 64>::rsp_ref());
    let rsp_tile = ext(&mut sim, &dut, "rsp_tile", TiledRamCL::<16, 64>::rsp_tile_ref());
    let rsp_take = ext(&mut sim, &dut, "rsp_take", TiledRamCL::<16, 64>::rsp_take_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req.part(&obs, c.req.is_some(), c.req.unwrap_or(rd(0)), pack_bool),
            rsp.part(&obs, true, (), pack_opt_u64),
            rsp_tile.part(&obs, true, (), pack_u32),
            rsp_take.part(&obs, c.take, (), pack_unit),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "tiled_ram",
        &src1("ram_banked.rs", stdlib_src!("ram_banked.rs")),
        &EmitConfig::new("TiledRamCL").const_param("TILE_DEPTH", 16).const_param("DEPTH", 64),
        &stim, &[], &cl, seed,
    );
}

/// ReplicatedRamCL<16,true>: two write ports (grant return),
/// async read_a/read_b + live_copy queries. Directed: same-addr
/// dual write (B wins, selector flip), zero-reg write drop;
/// randomized writes/reads (addr wraps mod DEPTH in the model,
/// stimulus stays in range).
#[test]
fn equiv_replicated_ram() {
    let seed = 0x2A00_0009u64;
    #[derive(Clone, Copy)]
    struct Cyc { wr: [Option<BankedReq>; 2], ra: u32, rb: u32, lc: u32 }
    let wr = |addr: u32, wdata: u64| BankedReq { addr, we: true, wdata, wmask: 0xff };
    let mut cycles: Vec<Cyc> = vec![
        Cyc { wr: [Some(wr(1, 0x1111)), None], ra: 1, rb: 1, lc: 1 },
        Cyc { wr: [None, None], ra: 1, rb: 0, lc: 1 },
        Cyc { wr: [Some(wr(1, 0x2222)), Some(wr(1, 0x3333))], ra: 1, rb: 1, lc: 1 },
        Cyc { wr: [None, None], ra: 1, rb: 1, lc: 1 },
        Cyc { wr: [Some(wr(0, 0xdead)), Some(wr(2, 0x4444))], ra: 0, rb: 2, lc: 0 },
        Cyc { wr: [None, None], ra: 0, rb: 2, lc: 2 },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        let mut wrp = [None, None];
        for slot in wrp.iter_mut() {
            if rng.bit(55) {
                *slot = Some(wr(rng.range(16) as u32, rng.next()));
            }
        }
        cycles.push(Cyc {
            wr: wrp,
            ra: rng.range(16) as u32,
            rb: rng.range(16) as u32,
            lc: rng.range(16) as u32,
        });
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            for i in 0..2 {
                stim_put(&mut m, &format!("write_{i}"), c.wr[i].is_some(),
                    Some(c.wr[i].map(pack_banked_req).unwrap_or_else(|| "0".to_string())));
            }
            stim_put(&mut m, "read_a", true, Some(hx(c.ra as u128)));
            stim_put(&mut m, "read_b", true, Some(hx(c.rb as u128)));
            stim_put(&mut m, "live_copy", true, Some(hx(c.lc as u128)));
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(ReplicatedRamCL::<16, true>::construct());
    let write0 = ext(&mut sim, &dut, "write_0", ReplicatedRamCL::<16, true>::write_ref(0));
    let write1 = ext(&mut sim, &dut, "write_1", ReplicatedRamCL::<16, true>::write_ref(1));
    let read_a = ext(&mut sim, &dut, "read_a", ReplicatedRamCL::<16, true>::read_a_ref());
    let read_b = ext(&mut sim, &dut, "read_b", ReplicatedRamCL::<16, true>::read_b_ref());
    let live_copy = ext(&mut sim, &dut, "live_copy", ReplicatedRamCL::<16, true>::live_copy_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            write0.part(&obs, c.wr[0].is_some(), c.wr[0].unwrap_or(wr(0, 0)), pack_bool),
            write1.part(&obs, c.wr[1].is_some(), c.wr[1].unwrap_or(wr(0, 0)), pack_bool),
            read_a.part(&obs, true, c.ra, pack_u64),
            read_b.part(&obs, true, c.rb, pack_u64),
            live_copy.part(&obs, true, c.lc, pack_u32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check(
        "replicated_ram",
        &src1("ram_banked.rs", stdlib_src!("ram_banked.rs")),
        &EmitConfig::new("ReplicatedRamCL")
            .const_param("DEPTH", 16).const_param("ZERO_REG", 1)
            .field_len("wr_p", 2).field_len("write", 2),
        &stim, &[], &cl, seed,
    );
}

sink_comp!(SramReqSink, EccReq<32>);

/// Downstream SRAM response source for SramArbiterCL: ready and
/// payload are testbench-driven state, set before each tick
/// (mirrors the SV sram_rsp_ready / sram_rsp_ret stimulus).
#[cl_component]
pub struct SramRspSource {
    #[state(default = false)]
    pub ready: bool,
    #[state(default = Bits::<32>::ZERO)]
    pub rdata: Bits<32>,
    #[state(default = Bits::<2>::ZERO)]
    pub rerror: Bits<2>,
}
impl SramRspSource {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl SramRspSource {
    #[callee(rdy = self.ready)]
    pub fn rsp(&self) -> EccRsp<32> {
        EccRsp { rdata: self.rdata, rerror: self.rerror }
    }
}

/// SramArbiterCL<32,3,4,true>: recv_0..2 / rsp_0..2 + queries,
/// sram_req caller into a ready-driven sink, sram_rsp caller
/// from a pulse source. Stimulus is spaced so at most one read
/// is outstanding when a response pulses (the model asserts on
/// a response with no outstanding read): each directed/random
/// burst presents requests for a few cycles with downstream
/// ready mostly high, then pulses one response per granted
/// read is NOT tracked -- instead bursts are write-only or
/// single-read, with the response pulse two cycles after the
/// read burst. Steering-full backpressure is covered by a
/// read burst with no responses until the FIFO fills, then
/// drained by spaced response pulses.
#[test]
fn equiv_sram_arbiter() {
    let seed = 0x2A00_000au64;
    #[derive(Clone, Copy)]
    struct Cyc {
        recv: [Option<EccReq<32>>; 3],
        rsp_take: [bool; 3],
        sram_ready: bool,
        rsp_pulse: Option<u64>,
    }
    let wr = |addr: u32, wdata: u64| EccReq {
        write: true, addr,
        wdata: Bits::<32>::from_u64(wdata),
        wmask: Bits::<32>::from_u64(0xffff_ffff),
    };
    let rd = |addr: u32| EccReq {
        write: false, addr,
        wdata: Bits::<32>::ZERO, wmask: Bits::<32>::ZERO,
    };
    let idle = Cyc { recv: [None, None, None], rsp_take: [true, true, true], sram_ready: true, rsp_pulse: None };
    let mut cycles: Vec<Cyc> = Vec::new();
    // Write burst: all three requesters, downstream stall cycle.
    cycles.push(Cyc { recv: [Some(wr(0, 0x10)), Some(wr(1, 0x11)), Some(wr(2, 0x12))], ..idle });
    cycles.push(Cyc { sram_ready: false, ..idle });
    cycles.push(idle);
    cycles.push(idle);
    cycles.push(idle);
    // Single reads, response pulse two cycles later.
    for i in 0..3 {
        let mut c = idle;
        c.recv[i] = Some(rd(i as u32));
        cycles.push(c);
        cycles.push(idle);
        cycles.push(Cyc { rsp_pulse: Some(0x5000 + i as u64), ..idle });
        cycles.push(idle);
    }
    // Steering fill: 6 read bursts (STEER_DEPTH=4) with no
    // responses, then 4 spaced response pulses. Reads that are
    // backpressured stay in their holding slots and grant as
    // steering drains; extra pulses are only issued while a
    // read is certainly outstanding (first 4 grants), and the
    // tail idles with rsp_take high.
    for i in 0..6 {
        let mut c = idle;
        c.recv[i % 3] = Some(rd(10 + i as u32));
        cycles.push(c);
        cycles.push(idle);
    }
    for i in 0..4 {
        cycles.push(Cyc { rsp_pulse: Some(0x6000 + i as u64), ..idle });
        cycles.push(idle);
        cycles.push(idle);
    }
    // Randomized write-only bursts (no steering state) with
    // downstream stalls; reads are covered above.
    let mut rng = Rng::new(seed);
    for _ in 0..40 {
        let mut c = idle;
        for slot in c.recv.iter_mut() {
            if rng.bit(60) {
                *slot = Some(wr(rng.range(16) as u32, rng.next() & 0xffff_ffff));
            }
        }
        c.sram_ready = rng.bit(75);
        cycles.push(c);
        if rng.bit(50) {
            cycles.push(Cyc { sram_ready: rng.bit(75), ..idle });
        }
    }
    for _ in 0..6 {
        cycles.push(idle);
    }
    let stim: Stim = cycles
        .iter()
        .map(|c| {
            let mut m = BTreeMap::new();
            for i in 0..3 {
                stim_put(&mut m, &format!("recv_{i}"), c.recv[i].is_some(),
                    Some(c.recv[i].map(pack_ecc_req).unwrap_or_else(|| "0".to_string())));
                stim_put(&mut m, &format!("rsp_{i}"), c.rsp_take[i], None);
            }
            for q in ["grant_idx", "sram_valid", "rsp_rvalid", "rsp_rdata", "rsp_error", "steer_occupancy"] {
                stim_put(&mut m, q, true, None);
            }
            m.insert("sram_req_ready".to_string(), hx(c.sram_ready as u128));
            m.insert("sram_rsp_ready".to_string(), hx(c.rsp_pulse.is_some() as u128));
            m.insert("sram_rsp_ret".to_string(),
                pack_ecc_rsp(EccRsp {
                    rdata: Bits::<32>::from_u64(c.rsp_pulse.unwrap_or(0)),
                    rerror: Bits::<2>::ZERO,
                }));
            m
        })
        .collect();
    let mut sim = Sim::new();
    let dut = sim.add(SramArbiterCL::<32, 3, 4, true>::construct());
    let sink = sim.add(SramReqSink::construct());
    let source = sim.add(SramRspSource::construct());
    bind(&mut dut.borrow_mut().sram_req, &sink, SramReqSink::recv_ref());
    bind(&mut dut.borrow_mut().sram_rsp, &source, SramRspSource::rsp_ref());
    let recv0 = ext(&mut sim, &dut, "recv_0", SramArbiterCL::<32, 3, 4, true>::recv_ref(0));
    let recv1 = ext(&mut sim, &dut, "recv_1", SramArbiterCL::<32, 3, 4, true>::recv_ref(1));
    let recv2 = ext(&mut sim, &dut, "recv_2", SramArbiterCL::<32, 3, 4, true>::recv_ref(2));
    let rsp0 = ext(&mut sim, &dut, "rsp_0", SramArbiterCL::<32, 3, 4, true>::rsp_ref(0));
    let rsp1 = ext(&mut sim, &dut, "rsp_1", SramArbiterCL::<32, 3, 4, true>::rsp_ref(1));
    let rsp2 = ext(&mut sim, &dut, "rsp_2", SramArbiterCL::<32, 3, 4, true>::rsp_ref(2));
    let grant_idx = ext(&mut sim, &dut, "grant_idx", SramArbiterCL::<32, 3, 4, true>::grant_idx_ref());
    let sram_valid = ext(&mut sim, &dut, "sram_valid", SramArbiterCL::<32, 3, 4, true>::sram_valid_ref());
    let rsp_rvalid = ext(&mut sim, &dut, "rsp_rvalid", SramArbiterCL::<32, 3, 4, true>::rsp_rvalid_ref());
    let rsp_rdata = ext(&mut sim, &dut, "rsp_rdata", SramArbiterCL::<32, 3, 4, true>::rsp_rdata_ref());
    let rsp_error = ext(&mut sim, &dut, "rsp_error", SramArbiterCL::<32, 3, 4, true>::rsp_error_ref());
    let steer_occ = ext(&mut sim, &dut, "steer_occupancy", SramArbiterCL::<32, 3, 4, true>::steer_occupancy_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        sink.borrow_mut().ready = c.sram_ready;
        source.borrow_mut().ready = c.rsp_pulse.is_some();
        source.borrow_mut().rdata = Bits::<32>::from_u64(c.rsp_pulse.unwrap_or(0));
        source.borrow_mut().rerror = Bits::<2>::ZERO;
        let obs = new_obs();
        let mut parts = vec![
            recv0.part(&obs, c.recv[0].is_some(), c.recv[0].unwrap_or(rd(0)), pack_unit),
            recv1.part(&obs, c.recv[1].is_some(), c.recv[1].unwrap_or(rd(0)), pack_unit),
            recv2.part(&obs, c.recv[2].is_some(), c.recv[2].unwrap_or(rd(0)), pack_unit),
            rsp0.part(&obs, c.rsp_take[0], (), pack_ecc_rsp),
            rsp1.part(&obs, c.rsp_take[1], (), pack_ecc_rsp),
            rsp2.part(&obs, c.rsp_take[2], (), pack_ecc_rsp),
            grant_idx.part(&obs, true, (), |v: Option<u32>| match v {
                Some(x) => pack_hex(&[(1, 1), (x as u128, 32)]),
                None => pack_hex(&[(0, 1), (0, 32)]),
            }),
            sram_valid.part(&obs, true, (), pack_bool),
            rsp_rvalid.part(&obs, true, (), pack_bits::<64>),
            rsp_rdata.part(&obs, true, (), pack_bits32),
            rsp_error.part(&obs, true, (), pack_bits::<2>),
            steer_occ.part(&obs, true, (), pack_u32),
        ];
        let mut o = tick(&mut sim, &mut parts, &obs);
        if c.sram_ready {
            let fired = sink.borrow().req.valid();
            obs_put(&mut o, "sram_req_valid", fired as u128);
            if fired {
                o.insert("sram_req_arg".to_string(), pack_ecc_req(sink.borrow().req.peek()));
            }
        }
        cl.push(o);
    }
    check(
        "sram_arbiter",
        &src1("ram_rom_ecc.rs", stdlib_src!("ram_rom_ecc.rs")),
        &EmitConfig::new("SramArbiterCL")
            .const_param("W", 32).const_param("N", 3)
            .const_param("STEER_DEPTH", 4).const_param("EN_MASK", 1)
            .field_len("req", 3).field_len("rsp_out", 3).field_len("taken", 3)
            .field_len("rsp", 3).field_len("recv", 3),
        &stim, &[], &cl, seed,
    );
}
// ------------------- pure-helper wrapper stages -------------------
//
// Each stage is a synth component in its own module (so the
// `pure::` spelling resolves to that module's helper pack),
// defined in this file; the emitter receives this file plus the
// helper module source. `compute` evaluates the helper pack
// combinationally, `acc` folds one result per cycle into state
// so the commit path is compared too.



macro_rules! pure_equiv {
    ($test:ident, $stage:path, $in_ty:ty, $name:expr, $src:expr, $seed:expr,
     $directed:expr, $mk_random:expr, $pack_in:expr, $pack_out:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let mut cycles: Vec<$in_ty> = $directed;
            let mk_random: &dyn Fn(&mut Rng) -> $in_ty = &$mk_random;
            let pack_in: &dyn Fn(&$in_ty) -> String = &$pack_in;
            let mut rng = Rng::new(seed);
            for _ in 0..150 {
                cycles.push(mk_random(&mut rng));
            }
            let stim: Stim = cycles
                .iter()
                .map(|c| {
                    let mut m = BTreeMap::new();
                    stim_put(&mut m, "compute", true, Some(pack_in(c)));
                    stim_put(&mut m, "acc", true, None);
                    m
                })
                .collect();
            let mut sim = Sim::new();
            let dut = sim.add(<$stage>::construct());
            let compute = ext(&mut sim, &dut, "compute", <$stage>::compute_ref());
            let acc = ext(&mut sim, &dut, "acc", <$stage>::acc_ref());
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = new_obs();
                let mut parts = vec![
                    compute.part(&obs, true, *c, |o| ($pack_out)(&o)),
                    acc.part(&obs, true, (), pack_u64),
                ];
                cl.push(tick(&mut sim, &mut parts, &obs));
            }
            check($name, &$src, &EmitConfig::new(stringify!($stage).rsplit("::").next().unwrap()),
                &stim, &[], &cl, seed);
        }
    };
}

fn stage_src(lib: &str, text: &str) -> Vec<SourceFile> {
    src2(("corpus_p5.rs", SELF_SRC), (lib, text))
}

// ---- bitmanip (cpop excluded: it calls crate::helpers::pure::
// pop_count, a cross-module pure call the emitter cannot resolve;
// covered by bitmanip_cpop_is_named_rejection below) ----
pub mod bitmanip_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::bitmanip::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct BmIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
        pub sh: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct BmOut {
        pub clz: u32,
        pub ctz: u32,
        pub lzc_n: u32,
        pub lzc_z: bool,
        pub tzc_n: u32,
        pub tzc_z: bool,
        pub log2_floor: u32,
        pub log2_ceil: u32,
        pub scan_up: Bits<32>,
        pub scan_down: Bits<32>,
        pub low_mask: Bits<32>,
        pub min_u: Bits<32>,
        pub max_u: Bits<32>,
        pub min_s: Bits<32>,
        pub max_s: Bits<32>,
        pub sext_b: Bits<32>,
        pub sext_h: Bits<32>,
        pub sext_w: Bits<32>,
        pub zext_b: Bits<32>,
        pub zext_h: Bits<32>,
        pub zext_w: Bits<32>,
        pub rol: Bits<32>,
        pub ror: Bits<32>,
        pub orc_b: Bits<32>,
        pub rev8: Bits<32>,
        pub brev8: Bits<32>,
        pub bclr: Bits<32>,
        pub bset: Bits<32>,
        pub binv: Bits<32>,
        pub bext: bool,
        pub andn: Bits<32>,
        pub orn: Bits<32>,
        pub xnor: Bits<32>,
        pub pack: Bits<32>,
        pub packh: Bits<32>,
    }
    #[cl_component(synth)]
    pub struct BitmanipStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<BmIn>,
    }
    impl BitmanipStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl BitmanipStage {
        #[callee]
        pub fn compute(&mut self, inp: BmIn) -> BmOut {
            self.req.set(inp);
            {
                    let (lzc_n, lzc_z) = pure::lzc(inp.a);
                    let (tzc_n, tzc_z) = pure::tzc(inp.a);
                    BmOut {
                        clz: pure::clz(inp.a),
                        ctz: pure::ctz(inp.a),
                        lzc_n, lzc_z, tzc_n, tzc_z,
                        log2_floor: pure::log2_floor(inp.a),
                        log2_ceil: pure::log2_ceil(inp.a),
                        scan_up: pure::scan_or_up(inp.a),
                        scan_down: pure::scan_or_down(inp.a),
                        low_mask: pure::low_mask(inp.sh % 33),
                        min_u: pure::min_u(inp.a, inp.b),
                        max_u: pure::max_u(inp.a, inp.b),
                        min_s: pure::min_s(inp.a, inp.b),
                        max_s: pure::max_s(inp.a, inp.b),
                        sext_b: pure::sext_b(inp.a),
                        sext_h: pure::sext_h(inp.a),
                        sext_w: pure::sext_w(inp.a),
                        zext_b: pure::zext_b(inp.a),
                        zext_h: pure::zext_h(inp.a),
                        zext_w: pure::zext_w(inp.a),
                        rol: pure::rol(inp.a, inp.sh),
                        ror: pure::ror(inp.a, inp.sh),
                        orc_b: pure::orc_b(inp.a),
                        rev8: pure::rev8(inp.a),
                        brev8: pure::brev8(inp.a),
                        bclr: pure::bclr(inp.a, inp.sh % 32),
                        bset: pure::bset(inp.a, inp.sh % 32),
                        binv: pure::binv(inp.a, inp.sh % 32),
                        bext: pure::bext(inp.a, inp.sh % 32),
                        andn: pure::andn(inp.a, inp.b),
                        orn: pure::orn(inp.a, inp.b),
                        xnor: pure::xnor(inp.a, inp.b),
                        pack: pure::pack(inp.a, inp.b),
                        packh: pure::packh(inp.a, inp.b),
                    }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::clz(inp.a) as u64);
            }
        }
    }
}
use bitmanip_stage::{BitmanipStage, BmIn, BmOut};

fn pack_bm_in(i: &BmIn) -> String {
    pack_hex(&[(i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32), (i.sh as u128, 32)])
}
fn pack_bm_out(o: &BmOut) -> String {
    let b32 = |v: Bits<32>| (v.to_u64() as u128, 32);
    pack_hex(&[
        (o.clz as u128, 32), (o.ctz as u128, 32),
        (o.lzc_n as u128, 32), (o.lzc_z as u128, 1),
        (o.tzc_n as u128, 32), (o.tzc_z as u128, 1),
        (o.log2_floor as u128, 32), (o.log2_ceil as u128, 32),
        b32(o.scan_up), b32(o.scan_down), b32(o.low_mask),
        b32(o.min_u), b32(o.max_u), b32(o.min_s), b32(o.max_s),
        b32(o.sext_b), b32(o.sext_h), b32(o.sext_w),
        b32(o.zext_b), b32(o.zext_h), b32(o.zext_w),
        b32(o.rol), b32(o.ror), b32(o.orc_b), b32(o.rev8), b32(o.brev8),
        b32(o.bclr), b32(o.bset), b32(o.binv), (o.bext as u128, 1),
        b32(o.andn), b32(o.orn), b32(o.xnor), b32(o.pack), b32(o.packh),
    ])
}

pure_equiv!(
    equiv_bitmanip_stage, BitmanipStage, BmIn, "bitmanip_stage",
    stage_src("bitmanip.rs", stdlib_src!("bitmanip.rs")), 0xB170_0001,
    vec![
        BmIn { a: Bits::<32>::from_u64(0), b: Bits::<32>::from_u64(0), sh: 0 },
        BmIn { a: Bits::<32>::from_u64(1), b: Bits::<32>::from_u64(0xffff_ffff), sh: 31 },
        BmIn { a: Bits::<32>::from_u64(0x8000_0000), b: Bits::<32>::from_u64(0x7fff_ffff), sh: 32 },
        BmIn { a: Bits::<32>::from_u64(0xdead_beef), b: Bits::<32>::from_u64(0x1234_5678), sh: 7 },
        BmIn { a: Bits::<32>::from_u64(0x0000_00ff), b: Bits::<32>::from_u64(0xff00_0000), sh: 8 },
        BmIn { a: Bits::<32>::from_u64(0x5555_5555), b: Bits::<32>::from_u64(0xaaaa_aaaa), sh: 63 },
    ],
    |rng: &mut Rng| BmIn {
        a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        b: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        sh: rng.range(64) as u32,
    },
    pack_bm_in, pack_bm_out
);

// ---- crypto_rounds ----
pub mod crypto_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::crypto_rounds::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CrIn {
        pub a: u8,
        pub b: u8,
        pub x: u64,
        pub y: u64,
        pub w: u32,
        pub s32: [u32; 8],
        pub s64: [u64; 8],
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CrOut {
        pub gf_xtime: u8,
        pub gf_mul8: u8,
        pub aes_rcon: u32,
        pub sha256_ch: u32,
        pub sha256_maj: u32,
        pub sha256_sig0: u32,
        pub sha256_sig1: u32,
        pub sha256_sum0: u32,
        pub sha256_sum1: u32,
        pub sha256_sched: u32,
        pub sha512_ch: u64,
        pub sha512_maj: u64,
        pub sha512_sig0: u64,
        pub sha512_sig1: u64,
        pub sha512_sum0: u64,
        pub sha512_sum1: u64,
        pub sha512_sched: u64,
    }
    #[cl_component(synth)]
    pub struct CryptoStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CrIn>,
    }
    impl CryptoStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl CryptoStage {
        #[callee]
        pub fn compute(&mut self, inp: CrIn) -> CrOut {
            self.req.set(inp);
            CrOut {
        gf_xtime: pure::gf_xtime(inp.a),
        gf_mul8: pure::gf_mul8(inp.a, inp.b),
        aes_rcon: pure::aes_rcon(5),
        sha256_ch: pure::sha256_ch(inp.s32[0], inp.s32[1], inp.s32[2]),
        sha256_maj: pure::sha256_maj(inp.s32[0], inp.s32[1], inp.s32[2]),
        sha256_sig0: pure::sha256_sig0(inp.s32[0]),
        sha256_sig1: pure::sha256_sig1(inp.s32[0]),
        sha256_sum0: pure::sha256_sum0(inp.s32[0]),
        sha256_sum1: pure::sha256_sum1(inp.s32[0]),
        sha256_sched: pure::sha256_schedule_word(inp.s32[0], inp.s32[1], inp.s32[2], inp.s32[3]),
        sha512_ch: pure::sha512_ch(inp.s64[0], inp.s64[1], inp.s64[2]),
        sha512_maj: pure::sha512_maj(inp.s64[0], inp.s64[1], inp.s64[2]),
        sha512_sig0: pure::sha512_sig0(inp.s64[0]),
        sha512_sig1: pure::sha512_sig1(inp.s64[0]),
        sha512_sum0: pure::sha512_sum0(inp.s64[0]),
        sha512_sum1: pure::sha512_sum1(inp.s64[0]),
        sha512_sched: pure::sha512_schedule_word(inp.s64[0], inp.s64[1], inp.s64[2], inp.s64[3]),
    }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::gf_xtime(inp.a) as u64);
            }
        }
    }
}
use crypto_stage::{CrIn, CrOut, CryptoStage};

fn pack_cr_in(i: &CrIn) -> String {
    let mut parts = vec![
        (i.a as u128, 8), (i.b as u128, 8),
        (i.x as u128, 64), (i.y as u128, 64), (i.w as u128, 32),
    ];
    for k in (0..8).rev() { parts.push((i.s32[k] as u128, 32)); }
    for k in (0..8).rev() { parts.push((i.s64[k] as u128, 64)); }
    pack_hex(&parts)
}
fn pack_cr_out(o: &CrOut) -> String {
    let mut parts = vec![
        (o.gf_xtime as u128, 8), (o.gf_mul8 as u128, 8),
        (o.aes_rcon as u128, 32),
        ];
    for v in [o.sha256_ch, o.sha256_maj, o.sha256_sig0, o.sha256_sig1,
              o.sha256_sum0, o.sha256_sum1, o.sha256_sched] {
        parts.push((v as u128, 32));
    }
    for v in [o.sha512_ch, o.sha512_maj, o.sha512_sig0, o.sha512_sig1,
              o.sha512_sum0, o.sha512_sum1, o.sha512_sched] {
        parts.push((v as u128, 64));
    }
    pack_hex(&parts)
}

pure_equiv!(
    equiv_crypto_stage, CryptoStage, CrIn, "crypto_stage",
    stage_src("crypto_rounds.rs", stdlib_src!("crypto_rounds.rs")), 0xC270_0001,
    vec![
        CrIn { a: 0, b: 0, x: 0, y: 0, w: 0, s32: [0; 8], s64: [0; 8] },
        CrIn { a: 0x53, b: 0xca, x: 0x0123_4567_89ab_cdef, y: 0xfedc_ba98_7654_3210,
               w: 0xdead_beef, s32: [1, 2, 3, 4, 5, 6, 7, 8], s64: [1, 2, 3, 4, 5, 6, 7, 8] },
        CrIn { a: 0xff, b: 0x02, x: u64::MAX, y: 0x5555_5555_5555_5555, w: 10,
               s32: [0xffff_ffff; 8], s64: [u64::MAX; 8] },
    ],
    |rng: &mut Rng| {
        let mut s32 = [0u32; 8];
        let mut s64 = [0u64; 8];
        for k in 0..8 { s32[k] = rng.next() as u32; s64[k] = rng.next(); }
        CrIn {
            a: rng.range(256) as u8, b: rng.range(256) as u8,
            x: rng.next(), y: rng.next(), w: rng.next() as u32, s32, s64,
        }
    },
    pack_cr_in, pack_cr_out
);

// ---- saturating ----
pub mod saturating_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::saturating::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct SatIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
        pub c: Bits<32>,
        pub sh: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct SatOut {
        pub sat_add_u: Bits<32>,
        pub sat_sub_u: Bits<32>,
        pub sat_add_s: Bits<32>,
        pub sat_sub_s: Bits<32>,
        pub sat_neg_s: Bits<32>,
        pub sat_abs_s: Bits<32>,
        pub clamp_u: Bits<32>,
        pub clamp_s: Bits<32>,
        pub sra: Bits<32>,
    }
    #[cl_component(synth)]
    pub struct SaturatingStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<SatIn>,
    }
    impl SaturatingStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl SaturatingStage {
        #[callee]
        pub fn compute(&mut self, inp: SatIn) -> SatOut {
            self.req.set(inp);
            SatOut {
        sat_add_u: pure::sat_add_u(inp.a, inp.b),
        sat_sub_u: pure::sat_sub_u(inp.a, inp.b),
        sat_add_s: pure::sat_add_s(inp.a, inp.b),
        sat_sub_s: pure::sat_sub_s(inp.a, inp.b),
        sat_neg_s: pure::sat_neg_s(inp.a),
        sat_abs_s: pure::sat_abs_s(inp.a),
        clamp_u: pure::clamp_u(inp.a, inp.b, inp.c),
        clamp_s: pure::clamp_s(inp.a, inp.b, inp.c),
        sra: pure::sra(inp.a, inp.sh % 32),
    }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::sat_add_u(inp.a, inp.b).to_u64());
            }
        }
    }
}
use saturating_stage::{SatIn, SatOut, SaturatingStage};

fn pack_sat_in(i: &SatIn) -> String {
    pack_hex(&[
        (i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32),
        (i.c.to_u64() as u128, 32), (i.sh as u128, 32),
    ])
}
fn pack_sat_out(o: &SatOut) -> String {
    let b32 = |v: Bits<32>| (v.to_u64() as u128, 32);
    pack_hex(&[
        b32(o.sat_add_u), b32(o.sat_sub_u), b32(o.sat_add_s), b32(o.sat_sub_s),
        b32(o.sat_neg_s), b32(o.sat_abs_s), b32(o.clamp_u), b32(o.clamp_s),
        b32(o.sra), ])
}

pure_equiv!(
    equiv_saturating_stage, SaturatingStage, SatIn, "saturating_stage",
    stage_src("saturating.rs", stdlib_src!("saturating.rs")), 0x5A70_0001,
    vec![
        SatIn { a: Bits::<32>::from_u64(0x7fff_ffff), b: Bits::<32>::from_u64(1),
                c: Bits::<32>::from_u64(0xffff_ffff), sh: 1 },
        SatIn { a: Bits::<32>::from_u64(0x8000_0000), b: Bits::<32>::from_u64(0x8000_0000),
                c: Bits::<32>::from_u64(0), sh: 31 },
        SatIn { a: Bits::<32>::from_u64(0xffff_ffff), b: Bits::<32>::from_u64(0xffff_ffff),
                c: Bits::<32>::from_u64(0x0001_0000), sh: 16 },
        SatIn { a: Bits::<32>::from_u64(0x0000_8000), b: Bits::<32>::from_u64(0x0000_7fff),
                c: Bits::<32>::from_u64(0x0000_ffff), sh: 0 },
    ],
    |rng: &mut Rng| SatIn {
        a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        b: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        c: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        sh: rng.range(40) as u32,
    },
    pack_sat_in, pack_sat_out
);

// ---- fp_foundation ----
pub mod fp_foundation_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::fp_foundation::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FpIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
        pub c: Bits<64>,
        pub d: Bits<64>,
        pub h: Bits<16>,
        pub rm: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FpOut {
        pub sgnj32: Bits<32>,
        pub sgnjn32: Bits<32>,
        pub sgnjx32: Bits<32>,
        pub sgnj64: Bits<64>,
        pub sgnjn64: Bits<64>,
        pub sgnjx64: Bits<64>,
        pub fmv_x_w: u64,
        pub fmv_w_x: Bits<32>,
        pub fmv_x_d: u64,
        pub fmv_d_x: Bits<64>,
    }
    #[cl_component(synth)]
    pub struct FpFoundationStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<FpIn>,
    }
    impl FpFoundationStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl FpFoundationStage {
        #[callee]
        pub fn compute(&mut self, inp: FpIn) -> FpOut {
            self.req.set(inp);
            {
                    FpOut {
                        sgnj32: pure::f32_sgnj(inp.a, inp.b),
                        sgnjn32: pure::f32_sgnjn(inp.a, inp.b),
                        sgnjx32: pure::f32_sgnjx(inp.a, inp.b),
                        sgnj64: pure::f64_sgnj(inp.c, inp.d),
                        sgnjn64: pure::f64_sgnjn(inp.c, inp.d),
                        sgnjx64: pure::f64_sgnjx(inp.c, inp.d),
                        fmv_x_w: pure::fmv_x_w(inp.a),
                        fmv_w_x: pure::fmv_w_x(inp.c.to_u64()),
                        fmv_x_d: pure::fmv_x_d(inp.c),
                        fmv_d_x: pure::fmv_d_x(inp.c.to_u64()),
                    }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::f32_sgnj(inp.a, inp.b).to_u64());
            }
        }
    }
}
use fp_foundation_stage::{FpFoundationStage, FpIn, FpOut};

fn pack_fp_in(i: &FpIn) -> String {
    pack_hex(&[
        (i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32),
        (i.c.to_u64() as u128, 64), (i.d.to_u64() as u128, 64),
        (i.h.to_u64() as u128, 16), (i.rm as u128, 32),
    ])
}
fn pack_fp_out(o: &FpOut) -> String {
    let b32 = |v: Bits<32>| (v.to_u64() as u128, 32);
    let b64 = |v: Bits<64>| (v.to_u64() as u128, 64);
    pack_hex(&[
        b32(o.sgnj32), b32(o.sgnjn32), b32(o.sgnjx32),
        b64(o.sgnj64), b64(o.sgnjn64), b64(o.sgnjx64),
        (o.fmv_x_w as u128, 64), b32(o.fmv_w_x),
        (o.fmv_x_d as u128, 64), b64(o.fmv_d_x),
        ])
}

fn fp_in(a: u64, b: u64, c: u64, d: u64, h: u64, rm: u32) -> FpIn {
    FpIn {
        a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(b),
        c: Bits::<64>::from_u64(c), d: Bits::<64>::from_u64(d),
        h: Bits::<16>::from_u64(h), rm,
    }
}

pure_equiv!(
    equiv_fp_foundation_stage, FpFoundationStage, FpIn, "fp_foundation_stage",
    stage_src("fp_foundation.rs", stdlib_src!("fp_foundation.rs")), 0xF900_0001,
    vec![
        // +0/-0, 1.0, -1.0, inf, qNaN, sNaN, subnormal, max finite
        fp_in(0x0000_0000, 0x8000_0000, 0x0000_0000_0000_0000, 0x8000_0000_0000_0000, 0x0000, 0),
        fp_in(0x3f80_0000, 0xbf80_0000, 0x3ff0_0000_0000_0000, 0xbff0_0000_0000_0000, 0x3c00, 1),
        fp_in(0x7f80_0000, 0xff80_0000, 0x7ff0_0000_0000_0000, 0xfff0_0000_0000_0000, 0x7c00, 2),
        fp_in(0x7fc0_0000, 0x7f80_0001, 0x7ff8_0000_0000_0000, 0x7ff0_0000_0000_0001, 0x7e00, 3),
        fp_in(0x0000_0001, 0x007f_ffff, 0x0000_0000_0000_0001, 0x000f_ffff_ffff_ffff, 0x0001, 4),
        fp_in(0x7f7f_ffff, 0x4b00_0001, 0x7fef_ffff_ffff_ffff, 0x43e0_0000_0000_0001, 0x7bff, 0),
        fp_in(0x8000_0001, 0x3dcc_cccd, 0x8000_0000_0000_0001, 0x3fb9_9999_9999_999a, 0x3555, 2),
    ],
    |rng: &mut Rng| {
        // Bias exponents toward interesting ranges half the time.
        let mk32 = |rng: &mut Rng| {
            if rng.bit(50) {
                rng.next() & 0xffff_ffff
            } else {
                ((rng.range(2) << 31) | (rng.range(256) << 23) | rng.range(1 << 23)) as u64
            }
        };
        let mk64 = |rng: &mut Rng| {
            if rng.bit(50) {
                rng.next()
            } else {
                (rng.range(2) << 63) | (rng.range(2048) << 52) | rng.range(1 << 52)
            }
        };
        fp_in(mk32(rng), mk32(rng), mk64(rng), mk64(rng), rng.range(65536), rng.range(5) as u32)
    },
    pack_fp_in, pack_fp_out
);

// ---- fp_divsqrt pure helpers (component is a named rejection:
// FpDivSqrtState::IDLE associated const) ----
pub mod fp_divsqrt_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::fp_divsqrt::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FdIn {
        pub a: Bits<32>,
        pub sign: bool,
        pub exp: i32,
        pub quo: u64,
        pub sticky: bool,
        pub rm: Bits<3>,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FdOut {
        pub cls_sign: bool,
        pub cls_exp: u32,
        pub cls_man: u64,
        pub cls_zero: bool,
        pub cls_sub: bool,
        pub cls_norm: bool,
        pub cls_inf: bool,
        pub cls_nan: bool,
        pub cls_snan: bool,
        pub round_result: Bits<32>,
        pub round_fflags: Bits<5>,
    }
    #[cl_component(synth)]
    pub struct FpDivSqrtStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<FdIn>,
    }
    impl FpDivSqrtStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl FpDivSqrtStage {
        #[callee]
        pub fn compute(&mut self, inp: FdIn) -> FdOut {
            self.req.set(inp);
            {
                    let cls = pure::fp_classify::<32, 8, 23>(inp.a);
                    let resp = pure::fp_round::<32, 8, 23>(inp.sign, inp.exp, inp.quo, inp.sticky, inp.rm);
                    FdOut {
                        cls_sign: cls.sign, cls_exp: cls.exp_field, cls_man: cls.man,
                        cls_zero: cls.is_zero, cls_sub: cls.is_subnormal, cls_norm: cls.is_normal,
                        cls_inf: cls.is_inf, cls_nan: cls.is_nan, cls_snan: cls.is_snan,
                        round_result: resp.result, round_fflags: resp.fflags,
                    }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::fp_classify::<32, 8, 23>(inp.a).exp_field as u64);
            }
        }
    }
}
use fp_divsqrt_stage::{FdIn, FdOut, FpDivSqrtStage};

fn pack_fd_in(i: &FdIn) -> String {
    pack_hex(&[
        (i.a.to_u64() as u128, 32), (i.sign as u128, 1),
        ((i.exp as u32) as u128, 32), (i.quo as u128, 64),
        (i.sticky as u128, 1), (i.rm.to_u64() as u128, 3),
    ])
}
fn pack_fd_out(o: &FdOut) -> String {
    pack_hex(&[
        (o.cls_sign as u128, 1), (o.cls_exp as u128, 32), (o.cls_man as u128, 64),
        (o.cls_zero as u128, 1), (o.cls_sub as u128, 1), (o.cls_norm as u128, 1),
        (o.cls_inf as u128, 1), (o.cls_nan as u128, 1), (o.cls_snan as u128, 1),
        (o.round_result.to_u64() as u128, 32), (o.round_fflags.to_u64() as u128, 5),
    ])
}

fn fd_in(a: u64, sign: bool, exp: i32, quo: u64, sticky: bool, rm: u64) -> FdIn {
    FdIn { a: Bits::<32>::from_u64(a), sign, exp, quo, sticky, rm: Bits::<3>::from_u64(rm) }
}

// fp_round overflow: exp=128 (> emax) directed cases below
// cover overflow-to-inf (RNE) and overflow-to-max-finite
// (RTZ); the former SV=0 divergence is fixed (helper-call
// return-type inference in if branches).
pure_equiv!(
    equiv_fp_divsqrt_pure_stage, FpDivSqrtStage, FdIn, "fp_divsqrt_pure_stage",
    stage_src("fp_divsqrt.rs", stdlib_src!("fp_divsqrt.rs")), 0xF900_0002,
    vec![
        fd_in(0x0000_0000, false, 0, 0x800_0000, false, 0),
        fd_in(0x7fc0_0000, true, 127, 0x7ff_ffff, true, 1),
        fd_in(0x0000_0001, false, -149, 0x800_0001, true, 2),
        fd_in(0x7f80_0000, false, 126, 0x100_0000, false, 3),
        fd_in(0x3f80_0000, true, -140, 0x123_4567, true, 4),
        fd_in(0xbf80_0000, false, 120, 0x800_0000, false, 0),
        fd_in(0x3f80_0000, false, 128, 0x800_0000, false, 0),
        fd_in(0xbf80_0000, true, 128, 0x800_0000, true, 0),
        fd_in(0x3f80_0000, false, 128, 0x800_0000, false, 1),
        fd_in(0x3f80_0000, false, 200, 0x7ff_ffff, true, 3),
    ],
    |rng: &mut Rng| fd_in(
        rng.next() & 0xffff_ffff,
        rng.bit(50),
        (rng.range(280) as i32) - 160,
        rng.next() & 0x7ff_ffff,
        rng.bit(50),
        rng.range(5),
    ),
    pack_fd_in, pack_fd_out
);

// ---- csa_prefix ----
pub mod csa_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::csa_prefix::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CsaIn {
        pub ops: [Bits<32>; 4],
        pub cin: bool,
        pub k: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CsaOut {
        pub ha_sum: bool,
        pub ha_carry: bool,
        pub fa_sum: bool,
        pub fa_carry: bool,
        pub c32_sum: Bits<32>,
        pub c32_carry: Bits<32>,
        pub c42_sum: Bits<32>,
        pub c42_carry: Bits<32>,
        pub c42_cout: Bits<32>,
    }
    #[cl_component(synth)]
    pub struct CsaStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CsaIn>,
    }
    impl CsaStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl CsaStage {
        #[callee]
        pub fn compute(&mut self, inp: CsaIn) -> CsaOut {
            self.req.set(inp);
            {
                    let (ha_sum, ha_carry) = pure::half_adder(inp.cin, inp.ops[0].get(0));
                    let (fa_sum, fa_carry) = pure::full_adder(inp.cin, inp.ops[0].get(0), inp.ops[1].get(0));
                    let (c32_sum, c32_carry) = pure::compress_3_2(inp.ops[0], inp.ops[1], inp.ops[2]);
                    let (c42_sum, c42_carry, c42_cout) =
                        pure::compress_4_2(inp.ops[0], inp.ops[1], inp.ops[2], inp.ops[3], inp.cin);
                    CsaOut {
                        ha_sum, ha_carry, fa_sum, fa_carry,
                        c32_sum, c32_carry, c42_sum, c42_carry, c42_cout,
                        
                        
                        
                    }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::compress_3_2(inp.ops[0], inp.ops[1], inp.ops[2]).0.to_u64());
            }
        }
    }
}
use csa_stage::{CsaIn, CsaOut, CsaStage};

fn pack_csa_in(i: &CsaIn) -> String {
    let mut parts = Vec::new();
    for k in (0..4).rev() { parts.push((i.ops[k].to_u64() as u128, 32)); }
    parts.push((i.cin as u128, 1));
    parts.push((i.k as u128, 32));
    pack_hex(&parts)
}
fn pack_csa_out(o: &CsaOut) -> String {
    let b32 = |v: Bits<32>| (v.to_u64() as u128, 32);
    pack_hex(&[
        (o.ha_sum as u128, 1), (o.ha_carry as u128, 1),
        (o.fa_sum as u128, 1), (o.fa_carry as u128, 1),
        b32(o.c32_sum), b32(o.c32_carry),
        b32(o.c42_sum), b32(o.c42_carry), b32(o.c42_cout),
        ])
}

fn csa_in(ops: [u64; 4], cin: bool, k: u32) -> CsaIn {
    CsaIn { ops: ops.map(Bits::<32>::from_u64), cin, k }
}

pure_equiv!(
    equiv_csa_stage, CsaStage, CsaIn, "csa_stage",
    stage_src("csa_prefix.rs", stdlib_src!("csa_prefix.rs")), 0xC5A0_0001,
    vec![
        csa_in([0, 0, 0, 0], false, 0),
        csa_in([0xffff_ffff; 4], true, 4),
        csa_in([0x8000_0000, 0x7fff_ffff, 1, 0xffff_ffff], true, 16),
        csa_in([0x5555_5555, 0xaaaa_aaaa, 0x1234_5678, 0x9abc_def0], false, 3),
    ],
    |rng: &mut Rng| csa_in(
        [rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff,
         rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff],
        rng.bit(50), rng.range(20) as u32,
    ),
    pack_csa_in, pack_csa_out
);

// ---- rocket_alu (amo/store/load; alu itself calls
// crate::helpers::pure::pop_count -- named rejection below) ----
pub mod rocket_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::rocket_alu::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct RkIn {
        pub mask: u32,
        pub cmd: u32,
        pub lhs: Bits<64>,
        pub rhs: Bits<64>,
        pub typ: u32,
        pub addr: Bits<64>,
        pub signed: bool,
        pub zero: bool,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct RkOut {
        pub amo_out: Bits<64>,
        pub amo_unmasked: Bits<64>,
    }
    #[cl_component(synth)]
    pub struct RocketStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<RkIn>,
    }
    impl RocketStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl RocketStage {
        #[callee]
        pub fn compute(&mut self, inp: RkIn) -> RkOut {
            self.req.set(inp);
            {
                    let (amo_out, amo_unmasked) = pure::amoalu::<64>(inp.mask, inp.cmd % 32, inp.lhs, inp.rhs);
                    RkOut {
                        amo_out, amo_unmasked,
                    }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::amoalu::<64>(inp.mask, inp.cmd % 32, inp.lhs, inp.rhs).0.to_u64());
            }
        }
    }
}





// ---- const_arith ----
pub mod const_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::const_arith::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CaIn {
        pub x: u64,
        pub y: u32,
        pub s: i64,
        pub t: i32,
        pub i: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CaOut {
        pub mul_lo32: u32,
        pub mul_lo64: u64,
    }
    #[cl_component(synth)]
    pub struct ConstStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CaIn>,
    }
    impl ConstStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl ConstStage {
        #[callee]
        pub fn compute(&mut self, inp: CaIn) -> CaOut {
            self.req.set(inp);
            CaOut {
        mul_lo32: pure::const_mul_csd_lo32::<65_537>(inp.y),
        mul_lo64: pure::const_mul_csd_lo64::<1_000_003>(inp.x),
    }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::const_mul_csd_lo32::<65_537>(inp.y) as u64);
            }
        }
    }
}



// ------------------- named expected rejections -------------------
//
// Every synth-marked block not covered above must fail emission
// with a named error, asserted here by substring -- never a
// silent skip. If a future emitter change makes one of these
// emit, this test fails and the block must move into the
// equivalence corpus above.

fn expect_reject(name: &str, sources: &[SourceFile], cfg: &EmitConfig, needle: &str) {
    // catch_unwind: one current failure mode is an emitter panic
    // (FIR coeffs), which is recorded as a named rejection too.
    let result = std::panic::catch_unwind(|| emit(sources, cfg));
    match result {
        Ok(Ok(e)) => panic!(
            "{name}: expected named rejection ({needle}), but emission succeeded \
             (module {}); move it into the equivalence corpus",
            e.module_name
        ),
        Ok(Err(e)) => {
            let msg = e.to_string();
            assert!(
                msg.contains(needle),
                "{name}: expected rejection containing {needle:?}, got: {msg}"
            );
            eprintln!("reject {name}: {msg}");
        }
        Err(_) => {
            assert_eq!(
                needle, "<panic>",
                "{name}: emitter panicked, expected rejection containing {needle:?}"
            );
            eprintln!("reject {name}: emitter panic (recorded)");
        }
    }
}



// Wrapper stages whose helper pack contains a cross-module
// `crate::<mod>::pure::*` call: emission must reject by name.
pub mod bitmanip_cpop_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::bitmanip::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CpopIn {
        pub a: Bits<32>,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CpopOut {
        pub cpop: u32,
    }
    #[cl_component(synth)]
    pub struct BitmanipCpopStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CpopIn>,
    }
    impl BitmanipCpopStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl BitmanipCpopStage {
        #[callee]
        pub fn compute(&mut self, inp: CpopIn) -> CpopOut {
            self.req.set(inp);
            CpopOut { cpop: pure::cpop(inp.a) }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::cpop(inp.a) as u64);
            }
        }
    }
}
pub mod fp_addmul_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::fp_addmul::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FaIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
        pub c: Bits<32>,
        pub rm: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FaOut {
        pub add: Bits<32>,
        pub add_f: u32,
        pub sub: Bits<32>,
        pub sub_f: u32,
        pub mul: Bits<32>,
        pub mul_f: u32,
        pub fmadd: Bits<32>,
        pub fmadd_f: u32,
    }
    #[cl_component(synth)]
    pub struct FpAddmulStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<FaIn>,
    }
    impl FpAddmulStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl FpAddmulStage {
        #[callee]
        pub fn compute(&mut self, inp: FaIn) -> FaOut {
            self.req.set(inp);
            {
                    let (add, add_f) = pure::f32_add(inp.a, inp.b, inp.rm % 5);
                    let (sub, sub_f) = pure::f32_sub(inp.a, inp.b, inp.rm % 5);
                    let (mul, mul_f) = pure::f32_mul(inp.a, inp.b, inp.rm % 5);
                    let (fmadd, fmadd_f) = pure::f32_fmadd(inp.a, inp.b, inp.c, inp.rm % 5);
                    FaOut { add, add_f, sub, sub_f, mul, mul_f, fmadd, fmadd_f }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::f32_add(inp.a, inp.b, inp.rm % 5).1 as u64);
            }
        }
    }
}
pub mod rocket_alu_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::rocket_alu::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct RaIn {
        pub func: u32,
        pub in1: Bits<64>,
        pub in2: Bits<64>,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct RaOut {
        pub out: Bits<64>,
        pub adder_out: Bits<64>,
        pub cmp_out: bool,
    }
    #[cl_component(synth)]
    pub struct RocketAluStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<RaIn>,
    }
    impl RocketAluStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl RocketAluStage {
        #[callee]
        pub fn compute(&mut self, inp: RaIn) -> RaOut {
            self.req.set(inp);
            {
                    let (out, adder_out, cmp_out) =
                        pure::alu::<64>(true, inp.func % 32, inp.in1, inp.in2, true, true, true);
                    RaOut { out, adder_out, cmp_out }
                }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::alu::<64>(true, inp.func % 32, inp.in1, inp.in2, true, true, true).2 as u64);
            }
        }
    }
}



// More wrapper stages for helper subsets whose emission fails
// inside the helper pack (named, not skipped), plus the rocket
// store/load-gen stage split from the amo stage above.
pub mod saturating_resize_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::saturating::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct SrIn {
        pub a: Bits<32>,
        pub sh: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct SrOut {
        pub sat_resize_u: Bits<16>,
        pub q_rne_u: Bits<16>,
        pub sat_mul_u: Bits<32>,
    }
    #[cl_component(synth)]
    pub struct SaturatingResizeStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<SrIn>,
    }
    impl SaturatingResizeStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl SaturatingResizeStage {
        #[callee]
        pub fn compute(&mut self, inp: SrIn) -> SrOut {
            self.req.set(inp);
            SrOut {
                sat_resize_u: pure::sat_resize_u::<32, 16>(inp.a),
                q_rne_u: pure::q_resize_rne_u::<32, 16>(inp.a, inp.sh % 32),
                sat_mul_u: pure::sat_mul_u::<32, 64>(inp.a, inp.a),
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::sat_resize_u::<32, 16>(inp.a).to_u64());
            }
        }
    }
}
pub mod csa_reduce_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::csa_prefix::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CrdIn {
        pub ops: [Bits<32>; 4],
        pub cin: bool,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CrdOut {
        pub red_sum: Bits<34>,
        pub red_carry: Bits<34>,
        pub moa: Bits<34>,
        pub moa_cout: bool,
    }
    #[cl_component(synth)]
    pub struct CsaReduceStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CrdIn>,
    }
    impl CsaReduceStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl CsaReduceStage {
        #[callee]
        pub fn compute(&mut self, inp: CrdIn) -> CrdOut {
            self.req.set(inp);
            let (red_sum, red_carry) = pure::csa_reduce_wallace::<32, 4, 34>(inp.ops);
            let (moa, moa_cout) = pure::multi_operand_add_wallace::<32, 4, 34>(inp.ops, inp.cin);
            CrdOut { red_sum, red_carry, moa, moa_cout }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::csa_reduce_wallace::<32, 4, 34>(inp.ops).0.to_u64());
            }
        }
    }
}
pub mod fp_classify_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::fp_foundation::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FcIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
        pub rm: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct FcOut {
        pub classify: u32,
        pub min: Bits<32>,
        pub min_f: u32,
        pub cmp_lt: bool,
        pub cmp_lt_f: u32,
        pub fcvt_w_s: Bits<32>,
        pub fcvt_w_s_f: u32,
    }
    #[cl_component(synth)]
    pub struct FpClassifyStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<FcIn>,
    }
    impl FpClassifyStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl FpClassifyStage {
        #[callee]
        pub fn compute(&mut self, inp: FcIn) -> FcOut {
            self.req.set(inp);
            let (min, min_f) = pure::f32_min(inp.a, inp.b);
            let (cmp_lt, cmp_lt_f) = pure::f32_cmp_lt(inp.a, inp.b);
            let (fcvt_w_s, fcvt_w_s_f) = pure::fcvt_w_s(inp.a, inp.rm % 5);
            FcOut {
                classify: pure::f32_classify(inp.a),
                min, min_f, cmp_lt, cmp_lt_f, fcvt_w_s, fcvt_w_s_f,
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::f32_classify(inp.a) as u64);
            }
        }
    }
}
pub mod rocket_mem_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::rocket_alu::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct RmIn {
        pub typ: u32,
        pub addr: Bits<64>,
        pub dat: Bits<64>,
        pub signed: bool,
        pub zero: bool,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct RmOut {
        pub store_mask: u32,
        pub store_data: Bits<64>,
        pub store_mis: bool,
        pub storew_mask: u32,
        pub storew_data: Bits<64>,
        pub storew_mis: bool,
        pub load_out: Bits<64>,
        pub loadw_out: Bits<64>,
    }
    #[cl_component(synth)]
    pub struct RocketMemStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<RmIn>,
    }
    impl RocketMemStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl RocketMemStage {
        #[callee]
        pub fn compute(&mut self, inp: RmIn) -> RmOut {
            self.req.set(inp);
            let (store_mask, store_data, store_mis) =
                pure::store_gen::<64>(inp.typ % 4, inp.addr, inp.dat);
            let (storew_mask, storew_data, storew_mis) =
                pure::store_gen_word::<64>(inp.typ % 4, inp.addr, inp.dat);
            RmOut {
                store_mask, store_data, store_mis,
                storew_mask, storew_data, storew_mis,
                load_out: pure::load_gen::<64>(inp.typ % 4, inp.signed, inp.addr, inp.dat, inp.zero),
                loadw_out: pure::load_gen_word::<64>(inp.typ % 4, inp.signed, inp.addr, inp.dat, inp.zero),
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(
                    pure::store_gen::<64>(inp.typ % 4, inp.addr, inp.dat).0 as u64,
                );
            }
        }
    }
}






pub mod const_mul_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::const_arith::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CmIn {
        pub x: u64,
        pub i: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CmOut {
        pub csd_digit: i32,
        pub mul_csd: u128,
    }
    #[cl_component(synth)]
    pub struct ConstMulStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CmIn>,
    }
    impl ConstMulStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl ConstMulStage {
        #[callee]
        pub fn compute(&mut self, inp: CmIn) -> CmOut {
            self.req.set(inp);
            CmOut {
                csd_digit: pure::csd_digit::<1_000_003>(inp.i % 64),
                mul_csd: pure::const_mul_csd::<1_000_003>(inp.x),
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::csd_digit::<1_000_003>(inp.i % 64) as u64);
            }
        }
    }
}
pub mod csa_prefix_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::csa_prefix::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CpIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
        pub cin: bool,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CpOut {
        pub ks_sum: Bits<32>,
        pub ks_cout: bool,
        pub bk_sum: Bits<32>,
        pub bk_cout: bool,
        pub wallace_levels: u32,
    }
    #[cl_component(synth)]
    pub struct CsaPrefixStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CpIn>,
    }
    impl CsaPrefixStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl CsaPrefixStage {
        #[callee]
        pub fn compute(&mut self, inp: CpIn) -> CpOut {
            self.req.set(inp);
            let (ks_sum, ks_cout) = pure::prefix_add_kogge_stone(inp.a, inp.b, inp.cin);
            let (bk_sum, bk_cout) = pure::prefix_add_brent_kung(inp.a, inp.b, inp.cin);
            CpOut { ks_sum, ks_cout, bk_sum, bk_cout, wallace_levels: pure::wallace_levels(4) }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(
                    pure::prefix_add_kogge_stone(inp.a, inp.b, inp.cin).0.to_u64(),
                );
            }
        }
    }
}


pub mod bitmanip_clmul_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::bitmanip::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct BclIn {
        pub a: Bits<32>,
        pub b: Bits<32>,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct BclOut {
        pub clmul: Bits<32>,
        pub clmulh: Bits<32>,
    }
    #[cl_component(synth)]
    pub struct BitmanipClmulStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<BclIn>,
    }
    impl BitmanipClmulStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl BitmanipClmulStage {
        #[callee]
        pub fn compute(&mut self, inp: BclIn) -> BclOut {
            self.req.set(inp);
            BclOut {
                clmul: pure::clmul::<32, 64>(inp.a, inp.b),
                clmulh: pure::clmulh::<32, 64>(inp.a, inp.b),
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::clmul::<32, 64>(inp.a, inp.b).to_u64());
            }
        }
    }
}
pub mod const_div_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::const_arith::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CdIn {
        pub x: u64,
        pub y: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct CdOut {
        pub div_u32: u32,
        pub div_u64: u64,
    }
    #[cl_component(synth)]
    pub struct ConstDivStage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<CdIn>,
    }
    impl ConstDivStage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl ConstDivStage {
        #[callee]
        pub fn compute(&mut self, inp: CdIn) -> CdOut {
            self.req.set(inp);
            CdOut {
                div_u32: pure::div_const_u32::<7>(inp.y),
                div_u64: pure::div_const_u64::<1_000_003>(inp.x),
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::div_const_u32::<7>(inp.y) as u64);
            }
        }
    }
}


// AES-64 helpers split from CryptoStage. Sbox-table helpers
// (aes_inv_sbox, aes_sub_bytes64/inv, aes64es/esm/ds/dsm,
// aes64ks1i/ks2, aes_mixcolumns64/inv, aes64im, aes_sbox,
// aes_mixcolumn32/inv) are excluded:
            // sbox helpers inline 256-arm match
// tables / gf loops and emitter time explodes (>3 min
// in-process observed for CryptoStage with sbox+mix32).
pub mod crypto_aes64_stage {
    #[allow(unused_imports)]
    use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
    use ratchet_stdlib::crypto_rounds::pure;
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct Ca64In {
        pub x: u64,
        pub y: u64,
        pub w: u32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
    pub struct Ca64Out {
        pub shift_fwd: u64,
        pub shift_inv: u64,
    }
    #[cl_component(synth)]
    pub struct CryptoAes64Stage {
        #[state(default = 0)]
        pub acc: u64,
        #[pending(vis = bypass)]
        pub req: Pending<Ca64In>,
    }
    impl CryptoAes64Stage {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl CryptoAes64Stage {
        #[callee]
        pub fn compute(&mut self, inp: Ca64In) -> Ca64Out {
            self.req.set(inp);
            Ca64Out {
                shift_fwd: pure::aes_shiftrows_fwd64(inp.x, inp.y),
                shift_inv: pure::aes_shiftrows_inv64(inp.x, inp.y),
            }
        }
        #[callee]
        pub fn acc(&self) -> u64 {
            self.acc
        }
        #[commit]
        pub fn up_state(&mut self) {
            if self.req.valid() {
                let inp = self.req.consume();
                self.acc = self.acc.wrapping_add(pure::aes_shiftrows_fwd64(inp.x, inp.y));
            }
        }
    }
}
use crypto_aes64_stage::{Ca64In, Ca64Out, CryptoAes64Stage};

fn pack_ca64_in(i: &Ca64In) -> String {
    pack_hex(&[(i.x as u128, 64), (i.y as u128, 64), (i.w as u128, 32)])
}
fn pack_ca64_out(o: &Ca64Out) -> String {
    pack_hex(&[
        (o.shift_fwd as u128, 64), (o.shift_inv as u128, 64),
        ])
}

pure_equiv!(
    equiv_crypto_aes64_stage, CryptoAes64Stage, Ca64In, "crypto_aes64_stage",
    stage_src("crypto_rounds.rs", stdlib_src!("crypto_rounds.rs")), 0xC290_0002,
    vec![
        Ca64In { x: 0, y: 0, w: 0 },
        Ca64In { x: 0x0123_4567_89ab_cdef, y: 0xfedc_ba98_7654_3210, w: 9 },
        Ca64In { x: u64::MAX, y: 0xaaaa_aaaa_aaaa_aaaa, w: 1 },
    ],
    |rng: &mut Rng| Ca64In { x: rng.next(), y: rng.next(), w: rng.range(10) as u32 },
    pack_ca64_in, pack_ca64_out
);

// ---- P5 cluster E: formerly-rejected pure stages, now
// equivalence (cross-module helpers supplied as sources) ----

fn src3(a: (&str, &str), b: (&str, &str), c: (&str, &str)) -> Vec<SourceFile> {
    vec![
        SourceFile::new(a.0, a.1),
        SourceFile::new(b.0, b.1),
        SourceFile::new(c.0, c.1),
    ]
}

use bitmanip_cpop_stage::{BitmanipCpopStage, CpopIn, CpopOut};
fn pack_cpop_in(i: &CpopIn) -> String { pack_hex(&[(i.a.to_u64() as u128, 32)]) }
fn pack_cpop_out(o: &CpopOut) -> String { pack_hex(&[(o.cpop as u128, 32)]) }
pure_equiv!(
    equiv_bitmanip_cpop_stage, BitmanipCpopStage, CpopIn, "bitmanip_cpop_stage",
    src3(("corpus_p5.rs", SELF_SRC), ("bitmanip.rs", stdlib_src!("bitmanip.rs")),
         ("helpers.rs", stdlib_src!("helpers.rs"))),
    0xE500_0001,
    vec![
        CpopIn { a: Bits::<32>::from_u64(0) },
        CpopIn { a: Bits::<32>::from_u64(0xffff_ffff) },
        CpopIn { a: Bits::<32>::from_u64(0x8000_0001) },
        CpopIn { a: Bits::<32>::from_u64(0x5555_aaaa) },
    ],
    |rng: &mut Rng| CpopIn { a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff) },
    pack_cpop_in, pack_cpop_out
);

use fp_addmul_stage::{FaIn, FaOut, FpAddmulStage};
fn pack_fa_in(i: &FaIn) -> String {
    pack_hex(&[
        (i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32),
        (i.c.to_u64() as u128, 32), (i.rm as u128, 32),
    ])
}
fn pack_fa_out(o: &FaOut) -> String {
    pack_hex(&[
        (o.add.to_u64() as u128, 32), (o.add_f as u128, 32),
        (o.sub.to_u64() as u128, 32), (o.sub_f as u128, 32),
        (o.mul.to_u64() as u128, 32), (o.mul_f as u128, 32),
        (o.fmadd.to_u64() as u128, 32), (o.fmadd_f as u128, 32),
    ])
}
fn fa_in(a: u64, b: u64, c: u64, rm: u32) -> FaIn {
    FaIn {
        a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(b),
        c: Bits::<32>::from_u64(c), rm,
    }
}
pure_equiv!(
    equiv_fp_addmul_stage, FpAddmulStage, FaIn, "fp_addmul_stage",
    src3(("corpus_p5.rs", SELF_SRC), ("fp_addmul.rs", stdlib_src!("fp_addmul.rs")),
         ("fp_foundation.rs", stdlib_src!("fp_foundation.rs"))),
    0xE500_0002,
    vec![
        fa_in(0x3f80_0000, 0x4000_0000, 0x4040_0000, 0),
        fa_in(0x7f80_0000, 0xff80_0000, 0x0000_0000, 0),
        fa_in(0x7fc0_0000, 0x3f80_0000, 0xbf80_0000, 1),
        fa_in(0x0000_0001, 0x7f7f_ffff, 0x0080_0000, 2),
        fa_in(0xbf80_0000, 0x3f80_0000, 0x7f7f_ffff, 3),
        fa_in(0x7f7f_ffff, 0x4000_0000, 0x7f7f_ffff, 4),
    ],
    |rng: &mut Rng| fa_in(
        rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff,
        rng.next() & 0xffff_ffff, rng.range(5) as u32,
    ),
    pack_fa_in, pack_fa_out
);

use rocket_alu_stage::{RaIn, RaOut, RocketAluStage};
fn pack_ra_in(i: &RaIn) -> String {
    pack_hex(&[
        (i.func as u128, 32), (i.in1.to_u64() as u128, 64),
        (i.in2.to_u64() as u128, 64),
    ])
}
fn pack_ra_out(o: &RaOut) -> String {
    pack_hex(&[
        (o.out.to_u64() as u128, 64), (o.adder_out.to_u64() as u128, 64),
        (o.cmp_out as u128, 1),
    ])
}
pure_equiv!(
    equiv_rocket_alu_stage, RocketAluStage, RaIn, "rocket_alu_stage",
    src3(("corpus_p5.rs", SELF_SRC), ("rocket_alu.rs", stdlib_src!("rocket_alu.rs")),
         ("helpers.rs", stdlib_src!("helpers.rs"))),
    0xE500_0003,
    vec![
        RaIn { func: 0, in1: Bits::<64>::from_u64(0), in2: Bits::<64>::from_u64(0) },
        RaIn { func: 1, in1: Bits::<64>::from_u64(u64::MAX), in2: Bits::<64>::from_u64(1) },
        RaIn { func: 31, in1: Bits::<64>::from_u64(0x8000_0000_0000_0000), in2: Bits::<64>::from_u64(63) },
    ],
    |rng: &mut Rng| RaIn {
        func: rng.range(32) as u32,
        in1: Bits::<64>::from_u64(rng.next()),
        in2: Bits::<64>::from_u64(rng.next()),
    },
    pack_ra_in, pack_ra_out
);

use saturating_resize_stage::{SaturatingResizeStage, SrIn, SrOut};
fn pack_sr_in(i: &SrIn) -> String {
    pack_hex(&[(i.a.to_u64() as u128, 32), (i.sh as u128, 32)])
}
fn pack_sr_out(o: &SrOut) -> String {
    pack_hex(&[
        (o.sat_resize_u.to_u64() as u128, 16), (o.q_rne_u.to_u64() as u128, 16),
        (o.sat_mul_u.to_u64() as u128, 32),
    ])
}
pure_equiv!(
    equiv_saturating_resize_stage, SaturatingResizeStage, SrIn, "saturating_resize_stage",
    stage_src("saturating.rs", stdlib_src!("saturating.rs")), 0xE500_0004,
    vec![
        SrIn { a: Bits::<32>::from_u64(0), sh: 0 },
        SrIn { a: Bits::<32>::from_u64(0xffff_ffff), sh: 31 },
        SrIn { a: Bits::<32>::from_u64(0x0001_8000), sh: 16 },
        SrIn { a: Bits::<32>::from_u64(0x8000_0000), sh: 1 },
    ],
    |rng: &mut Rng| SrIn {
        a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        sh: rng.range(32) as u32,
    },
    pack_sr_in, pack_sr_out
);

use csa_reduce_stage::{CrdIn, CrdOut, CsaReduceStage};
fn pack_crd_in(i: &CrdIn) -> String {
    let mut parts = Vec::new();
    for k in (0..4).rev() { parts.push((i.ops[k].to_u64() as u128, 32)); }
    parts.push((i.cin as u128, 1));
    pack_hex(&parts)
}
fn pack_crd_out(o: &CrdOut) -> String {
    pack_hex(&[
        (o.red_sum.to_u64() as u128, 34), (o.red_carry.to_u64() as u128, 34),
        (o.moa.to_u64() as u128, 34), (o.moa_cout as u128, 1),
    ])
}
pure_equiv!(
    equiv_csa_reduce_stage, CsaReduceStage, CrdIn, "csa_reduce_stage",
    stage_src("csa_prefix.rs", stdlib_src!("csa_prefix.rs")), 0xE500_0005,
    vec![
        CrdIn { ops: [Bits::<32>::from_u64(0); 4], cin: false },
        CrdIn { ops: [Bits::<32>::from_u64(0xffff_ffff); 4], cin: true },
        CrdIn {
            ops: [0x8000_0000, 0x7fff_ffff, 1, 0xffff_ffff]
                .map(Bits::<32>::from_u64),
            cin: true,
        },
    ],
    |rng: &mut Rng| CrdIn {
        ops: [
            Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
            Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
            Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
            Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        ],
        cin: rng.bit(50),
    },
    pack_crd_in, pack_crd_out
);

use fp_classify_stage::{FcIn, FcOut, FpClassifyStage};
fn pack_fc_in(i: &FcIn) -> String {
    pack_hex(&[
        (i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32),
        (i.rm as u128, 32),
    ])
}
fn pack_fc_out(o: &FcOut) -> String {
    pack_hex(&[
        (o.classify as u128, 32), (o.min.to_u64() as u128, 32),
        (o.min_f as u128, 32), (o.cmp_lt as u128, 1), (o.cmp_lt_f as u128, 32),
        (o.fcvt_w_s.to_u64() as u128, 32), (o.fcvt_w_s_f as u128, 32),
    ])
}
pure_equiv!(
    equiv_fp_classify_stage, FpClassifyStage, FcIn, "fp_classify_stage",
    stage_src("fp_foundation.rs", stdlib_src!("fp_foundation.rs")), 0xE500_0006,
    vec![
        FcIn { a: Bits::<32>::from_u64(0), b: Bits::<32>::from_u64(0x8000_0000), rm: 0 },
        FcIn { a: Bits::<32>::from_u64(0x7fc0_0000), b: Bits::<32>::from_u64(0x3f80_0000), rm: 1 },
        FcIn { a: Bits::<32>::from_u64(0x7f80_0000), b: Bits::<32>::from_u64(0xff80_0000), rm: 2 },
        FcIn { a: Bits::<32>::from_u64(0x0000_0001), b: Bits::<32>::from_u64(0x4f00_0000), rm: 3 },
    ],
    |rng: &mut Rng| FcIn {
        a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        b: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        rm: rng.range(5) as u32,
    },
    pack_fc_in, pack_fc_out
);

use rocket_mem_stage::{RmIn, RmOut, RocketMemStage};
fn pack_rm_in(i: &RmIn) -> String {
    pack_hex(&[
        (i.typ as u128, 32), (i.addr.to_u64() as u128, 64),
        (i.dat.to_u64() as u128, 64), (i.signed as u128, 1),
        (i.zero as u128, 1),
    ])
}
fn pack_rm_out(o: &RmOut) -> String {
    pack_hex(&[
        (o.store_mask as u128, 32), (o.store_data.to_u64() as u128, 64),
        (o.store_mis as u128, 1), (o.storew_mask as u128, 32),
        (o.storew_data.to_u64() as u128, 64), (o.storew_mis as u128, 1),
        (o.load_out.to_u64() as u128, 64), (o.loadw_out.to_u64() as u128, 64),
    ])
}
pure_equiv!(
    equiv_rocket_mem_stage, RocketMemStage, RmIn, "rocket_mem_stage",
    src3(("corpus_p5.rs", SELF_SRC), ("rocket_alu.rs", stdlib_src!("rocket_alu.rs")),
         ("helpers.rs", stdlib_src!("helpers.rs"))),
    0xE500_0007,
    vec![
        RmIn { typ: 0, addr: Bits::<64>::from_u64(0), dat: Bits::<64>::from_u64(0xab), signed: true, zero: false },
        RmIn { typ: 3, addr: Bits::<64>::from_u64(5), dat: Bits::<64>::from_u64(u64::MAX), signed: false, zero: true },
        RmIn { typ: 2, addr: Bits::<64>::from_u64(4), dat: Bits::<64>::from_u64(0x8000_0000), signed: true, zero: false },
    ],
    |rng: &mut Rng| RmIn {
        typ: rng.range(4) as u32,
        addr: Bits::<64>::from_u64(rng.range(16)),
        dat: Bits::<64>::from_u64(rng.next()),
        signed: rng.bit(50),
        zero: rng.bit(50),
    },
    pack_rm_in, pack_rm_out
);

use rocket_stage::{RkIn, RkOut, RocketStage};
fn pack_rk_in(i: &RkIn) -> String {
    pack_hex(&[
        (i.mask as u128, 32), (i.cmd as u128, 32),
        (i.lhs.to_u64() as u128, 64), (i.rhs.to_u64() as u128, 64),
        (i.typ as u128, 32), (i.addr.to_u64() as u128, 64),
        (i.signed as u128, 1), (i.zero as u128, 1),
    ])
}
fn pack_rk_out(o: &RkOut) -> String {
    pack_hex(&[
        (o.amo_out.to_u64() as u128, 64), (o.amo_unmasked.to_u64() as u128, 64),
    ])
}
pure_equiv!(
    equiv_rocket_stage, RocketStage, RkIn, "rocket_stage",
    src3(("corpus_p5.rs", SELF_SRC), ("rocket_alu.rs", stdlib_src!("rocket_alu.rs")),
         ("helpers.rs", stdlib_src!("helpers.rs"))),
    0xE500_0008,
    vec![
        RkIn {
            mask: 0xff, cmd: 0, lhs: Bits::<64>::from_u64(10),
            rhs: Bits::<64>::from_u64(3), typ: 0,
            addr: Bits::<64>::from_u64(0), signed: false, zero: false,
        },
        RkIn {
            mask: 0xffff_0000, cmd: 31, lhs: Bits::<64>::from_u64(u64::MAX),
            rhs: Bits::<64>::from_u64(1), typ: 3,
            addr: Bits::<64>::from_u64(4), signed: true, zero: true,
        },
    ],
    |rng: &mut Rng| RkIn {
        mask: rng.next() as u32,
        cmd: rng.range(32) as u32,
        lhs: Bits::<64>::from_u64(rng.next()),
        rhs: Bits::<64>::from_u64(rng.next()),
        typ: rng.range(4) as u32,
        addr: Bits::<64>::from_u64(rng.range(16)),
        signed: rng.bit(50),
        zero: rng.bit(50),
    },
    pack_rk_in, pack_rk_out
);

use const_mul_stage::{CmIn, CmOut, ConstMulStage};
fn pack_cm_in(i: &CmIn) -> String {
    pack_hex(&[(i.x as u128, 64), (i.i as u128, 32)])
}
fn pack_cm_out(o: &CmOut) -> String {
    pack_hex(&[((o.csd_digit as u32) as u128, 32), (o.mul_csd, 128)])
}
pure_equiv!(
    equiv_const_mul_stage, ConstMulStage, CmIn, "const_mul_stage",
    stage_src("const_arith.rs", stdlib_src!("const_arith.rs")), 0xE500_0009,
    vec![
        CmIn { x: 0, i: 0 },
        CmIn { x: u64::MAX, i: 63 },
        CmIn { x: 1, i: 20 },
    ],
    |rng: &mut Rng| CmIn { x: rng.next(), i: rng.range(64) as u32 },
    pack_cm_in, pack_cm_out
);

use csa_prefix_stage::{CpIn, CpOut, CsaPrefixStage};
fn pack_cp_in(i: &CpIn) -> String {
    pack_hex(&[
        (i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32),
        (i.cin as u128, 1),
    ])
}
fn pack_cp_out(o: &CpOut) -> String {
    pack_hex(&[
        (o.ks_sum.to_u64() as u128, 32), (o.ks_cout as u128, 1),
        (o.bk_sum.to_u64() as u128, 32), (o.bk_cout as u128, 1),
        (o.wallace_levels as u128, 32),
    ])
}
pure_equiv!(
    equiv_csa_prefix_stage, CsaPrefixStage, CpIn, "csa_prefix_stage",
    stage_src("csa_prefix.rs", stdlib_src!("csa_prefix.rs")), 0xE500_000a,
    vec![
        CpIn { a: Bits::<32>::from_u64(0), b: Bits::<32>::from_u64(0), cin: false },
        CpIn { a: Bits::<32>::from_u64(0xffff_ffff), b: Bits::<32>::from_u64(1), cin: true },
        CpIn { a: Bits::<32>::from_u64(0x5555_5555), b: Bits::<32>::from_u64(0xaaaa_aaaa), cin: false },
    ],
    |rng: &mut Rng| CpIn {
        a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        b: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        cin: rng.bit(50),
    },
    pack_cp_in, pack_cp_out
);

use bitmanip_clmul_stage::{BclIn, BclOut, BitmanipClmulStage};
fn pack_bcl_in(i: &BclIn) -> String {
    pack_hex(&[(i.a.to_u64() as u128, 32), (i.b.to_u64() as u128, 32)])
}
fn pack_bcl_out(o: &BclOut) -> String {
    pack_hex(&[(o.clmul.to_u64() as u128, 32), (o.clmulh.to_u64() as u128, 32)])
}
pure_equiv!(
    equiv_bitmanip_clmul_stage, BitmanipClmulStage, BclIn, "bitmanip_clmul_stage",
    stage_src("bitmanip.rs", stdlib_src!("bitmanip.rs")), 0xE500_000b,
    vec![
        BclIn { a: Bits::<32>::from_u64(0), b: Bits::<32>::from_u64(0xffff_ffff) },
        BclIn { a: Bits::<32>::from_u64(0xffff_ffff), b: Bits::<32>::from_u64(0xffff_ffff) },
        BclIn { a: Bits::<32>::from_u64(0x8000_0000), b: Bits::<32>::from_u64(2) },
    ],
    |rng: &mut Rng| BclIn {
        a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
        b: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
    },
    pack_bcl_in, pack_bcl_out
);

use const_div_stage::{CdIn, CdOut, ConstDivStage};
fn pack_cd_in(i: &CdIn) -> String {
    pack_hex(&[(i.x as u128, 64), (i.y as u128, 32)])
}
fn pack_cd_out(o: &CdOut) -> String {
    pack_hex(&[(o.div_u32 as u128, 32), (o.div_u64 as u128, 64)])
}
pure_equiv!(
    equiv_const_div_stage, ConstDivStage, CdIn, "const_div_stage",
    stage_src("const_arith.rs", stdlib_src!("const_arith.rs")), 0xE500_000c,
    vec![
        CdIn { x: 0, y: 0 },
        CdIn { x: u64::MAX, y: u32::MAX },
        CdIn { x: 1_000_003, y: 7 },
        CdIn { x: 1_000_002, y: 6 },
    ],
    |rng: &mut Rng| CdIn { x: rng.next(), y: rng.next() as u32 },
    pack_cd_in, pack_cd_out
);

use const_stage::{CaIn, CaOut, ConstStage};
fn pack_ca_in(i: &CaIn) -> String {
    pack_hex(&[
        (i.x as u128, 64), (i.y as u128, 32), ((i.s as u64) as u128, 64),
        ((i.t as u32) as u128, 32), (i.i as u128, 32),
    ])
}
fn pack_ca_out(o: &CaOut) -> String {
    pack_hex(&[(o.mul_lo32 as u128, 32), (o.mul_lo64 as u128, 64)])
}
pure_equiv!(
    equiv_const_stage, ConstStage, CaIn, "const_stage",
    stage_src("const_arith.rs", stdlib_src!("const_arith.rs")), 0xE500_000d,
    vec![
        CaIn { x: 0, y: 0, s: 0, t: 0, i: 0 },
        CaIn { x: u64::MAX, y: u32::MAX, s: -1, t: -1, i: 63 },
        CaIn { x: 1, y: 1, s: 1, t: 1, i: 1 },
    ],
    |rng: &mut Rng| CaIn {
        x: rng.next(), y: rng.next() as u32, s: rng.next() as i64,
        t: rng.next() as i32, i: rng.range(64) as u32,
    },
    pack_ca_in, pack_ca_out
);

// ---- P5 cluster E: component equivalence ----

use ratchet_stdlib::booth::{BoothMulCL, BoothReq};
use ratchet_stdlib::chunked_mul::{ChunkedMulReq, DigitSerialMulCL};
use ratchet_stdlib::cordic::{CordicIterCL, CordicMode, CordicPipeCL, CordicReq};
use ratchet_stdlib::fir::{FirParallelCL, FirSeqCL};
use ratchet_stdlib::fp_divsqrt::{FpDivSqrtCL, FpDivSqrtOp, FpDivSqrtReq, FpDivSqrtResp};
use ratchet_stdlib::gearbox::{PackCL, UpConverterCL};
use ratchet_stdlib::lfsr::{LfsrInputs, PrimLfsrCL};
use ratchet_stdlib::m_unit::{DivOp, DivReq, MulOp, MulReq, MultiplierCL, SerDivCL};
use ratchet_stdlib::packet::PacketFifoCL;
use ratchet_stdlib::ram::{AsyncRamCL, Ram1r1wCL, Ram2rwCL, RamAccess, RamWrite, SyncRam1rwCL};
use ratchet_stdlib::ram_banked::{MacroRam1rw1rTwinCL, MacroRam1rwTwinCL, RamReq as BankedRamReq, WidthSplitRamCL};
use ratchet_stdlib::ram_rom_ecc::EccRamCL;

fn pack_i32(v: i32) -> String { hx((v as u32) as u128) }

/// PacketFifoCL<u64,u32,4,2,false>: enq/deq/peek + levels.
#[test]
fn equiv_packet_fifo() {
    let seed = 0xE510_0001u64;
    #[derive(Clone, Copy)]
    struct Cyc { enq: Option<PacketBeat<u64, u32>>, deq: bool }
    let beat = |first: bool, last: bool, payload: u64, param: u32| {
        PacketBeat::new(first, last, payload, param)
    };
    let mut cycles = vec![
        Cyc { enq: None, deq: true },
        Cyc { enq: Some(beat(true, false, 0x11, 7)), deq: false },
        Cyc { enq: Some(beat(false, true, 0x22, 7)), deq: true },
        Cyc { enq: Some(beat(true, true, 0x33, 9)), deq: true },
        Cyc { enq: None, deq: true },
        Cyc { enq: None, deq: true },
    ];
    let mut rng = Rng::new(seed);
    let mut in_pkt = false;
    for i in 0..170u64 {
        let enq = if rng.bit(65) {
            let first = !in_pkt;
            let last = rng.bit(40);
            in_pkt = !last;
            Some(beat(first, last, 0x1000 + i, (i % 251) as u32))
        } else {
            None
        };
        cycles.push(Cyc { enq, deq: rng.bit(70) });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "enq", c.enq.is_some(),
            Some(c.enq.map(pack_beat).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "deq", c.deq, None);
        stim_put(&mut m, "peek", true, None);
        stim_put(&mut m, "payload_level", true, None);
        stim_put(&mut m, "param_level_query", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(PacketFifoCL::<u64, u32, 4, 2, false>::construct());
    let enq = ext(&mut sim, &dut, "enq", PacketFifoCL::<u64, u32, 4, 2, false>::enq_ref());
    let deq = ext(&mut sim, &dut, "deq", PacketFifoCL::<u64, u32, 4, 2, false>::deq_ref());
    let peek = ext(&mut sim, &dut, "peek", PacketFifoCL::<u64, u32, 4, 2, false>::peek_ref());
    let pl = ext(&mut sim, &dut, "payload_level", PacketFifoCL::<u64, u32, 4, 2, false>::payload_level_ref());
    let ql = ext(&mut sim, &dut, "param_level_query", PacketFifoCL::<u64, u32, 4, 2, false>::param_level_query_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            enq.part(&obs, c.enq.is_some(), c.enq.unwrap_or(beat(false, false, 0, 0)), pack_unit),
            deq.part(&obs, c.deq, (), pack_beat),
            peek.part(&obs, true, (), pack_beat),
            pl.part(&obs, true, (), pack_u32),
            ql.part(&obs, true, (), pack_u32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("packet_fifo", &src1("packet.rs", stdlib_src!("packet.rs")),
        &EmitConfig::new("PacketFifoCL")
            .type_param("T", "u64").type_param("P", "u32")
            .const_param("PAYLOAD_DEPTH", 4).const_param("PARAM_DEPTH", 2)
            .const_param("BUFFERED", 0)
            .field_len("pay_data", 4).field_len("param_data", 2),
        &stim, &[], &cl, seed);
}

fn pack_pack_out(b: PacketBeat<[Option<u64>; 3], u32>) -> String {
    let mut parts = vec![(b.first as u128, 1), (b.last as u128, 1)];
    for k in (0..3).rev() {
        match b.payload[k] {
            Some(_) => parts.push((1, 1)),
            None => parts.push((0, 1)),
        }
        parts.push((b.payload[k].unwrap_or(0) as u128, 64));
    }
    parts.push((b.param as u128, 32));
    pack_hex(&parts)
}

/// PackCL<u64,u32,3,false>: enq beats, deq/peek packed beat.
#[test]
fn equiv_pack() {
    let seed = 0xE510_0002u64;
    #[derive(Clone, Copy)]
    struct Cyc { enq: Option<PacketBeat<u64, u32>>, deq: bool }
    let beat = |first: bool, last: bool, payload: u64, param: u32| {
        PacketBeat::new(first, last, payload, param)
    };
    let mut cycles = vec![
        Cyc { enq: None, deq: true },
        Cyc { enq: Some(beat(true, false, 0x11, 7)), deq: false },
        Cyc { enq: Some(beat(false, false, 0x22, 7)), deq: false },
        Cyc { enq: Some(beat(false, true, 0x33, 7)), deq: true },
        Cyc { enq: Some(beat(true, true, 0x44, 9)), deq: true },
        Cyc { enq: None, deq: true },
    ];
    let mut rng = Rng::new(seed);
    let mut in_pkt = false;
    for i in 0..170u64 {
        let enq = if rng.bit(70) {
            let first = !in_pkt;
            let last = rng.bit(35);
            in_pkt = !last;
            Some(beat(first, last, 0x2000 + i, (i % 251) as u32))
        } else {
            None
        };
        cycles.push(Cyc { enq, deq: rng.bit(70) });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "enq", c.enq.is_some(),
            Some(c.enq.map(pack_beat).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "deq", c.deq, None);
        stim_put(&mut m, "peek", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(PackCL::<u64, u32, 3, false>::construct());
    let enq = ext(&mut sim, &dut, "enq", PackCL::<u64, u32, 3, false>::enq_ref());
    let deq = ext(&mut sim, &dut, "deq", PackCL::<u64, u32, 3, false>::deq_ref());
    let peek = ext(&mut sim, &dut, "peek", PackCL::<u64, u32, 3, false>::peek_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            enq.part(&obs, c.enq.is_some(), c.enq.unwrap_or(beat(false, false, 0, 0)), pack_unit),
            deq.part(&obs, c.deq, (), pack_pack_out),
            peek.part(&obs, true, (), pack_pack_out),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("pack",
        &src2(("gearbox.rs", stdlib_src!("gearbox.rs")), ("packet.rs", stdlib_src!("packet.rs"))),
        &EmitConfig::new("PackCL")
            .type_param("T", "u64").type_param("P", "u32")
            .const_param("N", 3).const_param("REVERSE", 0)
            .field_len("chunks", 3),
        &stim, &[], &cl, seed);
}

fn pack_up_in(b: PacketBeat<Bits<8>>) -> String {
    pack_hex(&[(b.first as u128, 1), (b.last as u128, 1), (b.payload.to_u64() as u128, 8)])
}
fn pack_up_out(b: PacketBeat<Bits<32>, u32>) -> String {
    pack_hex(&[
        (b.first as u128, 1), (b.last as u128, 1),
        (b.payload.to_u64() as u128, 32), (b.param as u128, 32),
    ])
}

/// UpConverterCL<8,32,4,false> (PacketBeat<Bits<8>> default P).
#[test]
fn equiv_up_converter() {
    let seed = 0xE510_0003u64;
    #[derive(Clone, Copy)]
    struct Cyc { enq: Option<PacketBeat<Bits<8>>>, deq: bool }
    let beat = |first: bool, last: bool, payload: u64| {
        PacketBeat::no_param(first, last, Bits::<8>::from_u64(payload))
    };
    let mut cycles = vec![
        Cyc { enq: None, deq: true },
        Cyc { enq: Some(beat(true, false, 0x11)), deq: false },
        Cyc { enq: Some(beat(false, false, 0x22)), deq: false },
        Cyc { enq: Some(beat(false, false, 0x33)), deq: false },
        Cyc { enq: Some(beat(false, true, 0x44)), deq: true },
        Cyc { enq: Some(beat(true, true, 0x55)), deq: true },
        Cyc { enq: None, deq: true },
    ];
    let mut rng = Rng::new(seed);
    let mut in_pkt = false;
    for i in 0..170u64 {
        let enq = if rng.bit(70) {
            let first = !in_pkt;
            let last = rng.bit(30);
            in_pkt = !last;
            Some(beat(first, last, i & 0xff))
        } else {
            None
        };
        cycles.push(Cyc { enq, deq: rng.bit(70) });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "enq", c.enq.is_some(),
            Some(c.enq.map(pack_up_in).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "deq", c.deq, None);
        stim_put(&mut m, "peek", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(UpConverterCL::<8, 32, 4, false>::construct());
    let enq = ext(&mut sim, &dut, "enq", UpConverterCL::<8, 32, 4, false>::enq_ref());
    let deq = ext(&mut sim, &dut, "deq", UpConverterCL::<8, 32, 4, false>::deq_ref());
    let peek = ext(&mut sim, &dut, "peek", UpConverterCL::<8, 32, 4, false>::peek_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            enq.part(&obs, c.enq.is_some(), c.enq.unwrap_or(beat(false, false, 0)), pack_unit),
            deq.part(&obs, c.deq, (), pack_up_out),
            peek.part(&obs, true, (), pack_up_out),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("up_converter",
        &src2(("gearbox.rs", stdlib_src!("gearbox.rs")), ("packet.rs", stdlib_src!("packet.rs"))),
        &EmitConfig::new("UpConverterCL")
            .const_param("FROM", 8).const_param("TO", 32)
            .const_param("RATIO", 4).const_param("REVERSE", 0),
        &stim, &[], &cl, seed);
}

/// PrimLfsrCL<16,false,8,16,false>: step/state_out/full_state.
#[test]
fn equiv_prim_lfsr() {
    let seed = 0xE510_0004u64;
    let mut cycles: Vec<LfsrInputs<16, 8>> = vec![
        LfsrInputs { seed_en: false, seed: Bits::<16>::from_u64(0), en: true, entropy: Bits::<8>::from_u64(0) },
        LfsrInputs { seed_en: true, seed: Bits::<16>::from_u64(0xace1), en: false, entropy: Bits::<8>::from_u64(0) },
        LfsrInputs { seed_en: false, seed: Bits::<16>::from_u64(0), en: true, entropy: Bits::<8>::from_u64(0x5a) },
        LfsrInputs { seed_en: false, seed: Bits::<16>::from_u64(0), en: false, entropy: Bits::<8>::from_u64(0xff) },
        LfsrInputs { seed_en: true, seed: Bits::<16>::from_u64(0), en: true, entropy: Bits::<8>::from_u64(0) },
        LfsrInputs { seed_en: false, seed: Bits::<16>::from_u64(0), en: true, entropy: Bits::<8>::from_u64(0) },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(LfsrInputs {
            seed_en: rng.bit(5),
            seed: Bits::<16>::from_u64(rng.next() & 0xffff),
            en: rng.bit(80),
            entropy: Bits::<8>::from_u64(rng.next() & 0xff),
        });
    }
    let pack_in = |i: &LfsrInputs<16, 8>| pack_hex(&[
        (i.seed_en as u128, 1), (i.seed.to_u64() as u128, 16),
        (i.en as u128, 1), (i.entropy.to_u64() as u128, 8),
    ]);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "step", true, Some(pack_in(c)));
        stim_put(&mut m, "state_out", true, None);
        stim_put(&mut m, "full_state", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(PrimLfsrCL::<16, false, 8, 16, false>::construct_with(
        Bits::<16>::from_u64(1), Bits::<16>::from_u64(0xb400)));
    let step = ext(&mut sim, &dut, "step", PrimLfsrCL::<16, false, 8, 16, false>::step_ref());
    let so = ext(&mut sim, &dut, "state_out", PrimLfsrCL::<16, false, 8, 16, false>::state_out_ref());
    let fs = ext(&mut sim, &dut, "full_state", PrimLfsrCL::<16, false, 8, 16, false>::full_state_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            step.part(&obs, true, *c, pack_unit),
            so.part(&obs, true, (), pack_bits::<16>),
            fs.part(&obs, true, (), pack_bits::<16>),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    let perm_parts: Vec<(u128, u32)> = (0..16).rev().map(|k| (k as u128, 16)).collect();
    let perm_lit = format!("256'h{}", pack_hex(&perm_parts));
    check("prim_lfsr", &src1("lfsr.rs", stdlib_src!("lfsr.rs")),
        &EmitConfig::new("PrimLfsrCL")
            .const_param("W", 16).const_param("FIB", 0)
            .const_param("ENTROPY_W", 8).const_param("OUT_W", 16)
            .const_param("PERM", 0)
            .config_value("nonlinear_out", "1'b0")
            .config_value("default_seed", "16'h1")
            .config_value("coeffs", "16'hb400")
            .config_value("perm", &perm_lit)
            .field_len("perm", 16),
        &stim, &[], &cl, seed);
}

/// FirParallelCL<4> coeffs [3,2,5,1] shift 0: issue/valid/out.
#[test]
fn equiv_fir_parallel() {
    let seed = 0xE510_0005u64;
    let mut cycles: Vec<Option<i32>> =
        vec![None, Some(100), Some(-50), Some(i32::MAX), Some(i32::MIN), None, Some(1)];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(if rng.bit(80) { Some(rng.next() as i32) } else { None });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.is_some(),
            Some(hx((c.unwrap_or(0) as u32) as u128)));
        stim_put(&mut m, "valid", true, None);
        stim_put(&mut m, "out", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(FirParallelCL::<4>::construct([3, 2, 5, 1], 0));
    let issue = ext(&mut sim, &dut, "issue", FirParallelCL::<4>::issue_ref());
    let valid = ext(&mut sim, &dut, "valid", FirParallelCL::<4>::valid_ref());
    let out = ext(&mut sim, &dut, "out", FirParallelCL::<4>::out_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(), c.unwrap_or(0), pack_unit),
            valid.part(&obs, true, (), pack_bool),
            out.part(&obs, true, (), pack_i32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("fir_parallel", &src1("fir.rs", stdlib_src!("fir.rs")),
        &EmitConfig::new("FirParallelCL").const_param("K", 4)
            .config_value("coeffs", "[3, 2, 5, 1]").config_value("shift", "0")
            .field_len("coeffs", 4),
        &stim, &[], &cl, seed);
}

/// FirSeqCL<4> coeffs [3,2,5,1] shift 0.
#[test]
fn equiv_fir_seq() {
    let seed = 0xE510_0006u64;
    let mut cycles: Vec<Option<i32>> =
        vec![None, Some(100), Some(-50), Some(i32::MAX), None, Some(1), None, None];
    let mut rng = Rng::new(seed);
    for _ in 0..200 {
        cycles.push(if rng.bit(60) { Some(rng.next() as i32) } else { None });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.is_some(),
            Some(hx((c.unwrap_or(0) as u32) as u128)));
        stim_put(&mut m, "in_ready", true, None);
        stim_put(&mut m, "valid", true, None);
        stim_put(&mut m, "out", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(FirSeqCL::<4>::construct([3, 2, 5, 1], 0));
    let issue = ext(&mut sim, &dut, "issue", FirSeqCL::<4>::issue_ref());
    let in_ready = ext(&mut sim, &dut, "in_ready", FirSeqCL::<4>::in_ready_ref());
    let valid = ext(&mut sim, &dut, "valid", FirSeqCL::<4>::valid_ref());
    let out = ext(&mut sim, &dut, "out", FirSeqCL::<4>::out_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(), c.unwrap_or(0), pack_unit),
            in_ready.part(&obs, true, (), pack_bool),
            valid.part(&obs, true, (), pack_bool),
            out.part(&obs, true, (), pack_i32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("fir_seq", &src1("fir.rs", stdlib_src!("fir.rs")),
        &EmitConfig::new("FirSeqCL").const_param("K", 4)
            .config_value("coeffs", "[3, 2, 5, 1]").config_value("shift", "0")
            .field_len("coeffs", 4),
        &stim, &[], &cl, seed);
}

fn pack_cordic_req(r: &CordicReq) -> String {
    pack_hex(&[
        ((r.x as u32) as u128, 32), ((r.y as u32) as u128, 32),
        ((r.z as u32) as u128, 32),
        (matches!(r.mode, CordicMode::Vector) as u128, 1),
    ])
}
fn cordic_cycles(seed: u64) -> Vec<Option<CordicReq>> {
    let mut cycles = vec![
        None,
        Some(CordicReq { x: 1 << 28, y: 0, z: 0, mode: CordicMode::Rotate }),
        Some(CordicReq { x: 0, y: 1 << 28, z: 0, mode: CordicMode::Vector }),
        Some(CordicReq { x: -(1 << 28), y: -(1 << 27), z: 1 << 29, mode: CordicMode::Rotate }),
        None,
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(if rng.bit(70) {
            Some(CordicReq {
                x: (rng.next() as i32) >> 4,
                y: (rng.next() as i32) >> 4,
                z: (rng.next() as i32) >> 2,
                mode: if rng.bit(50) { CordicMode::Vector } else { CordicMode::Rotate },
            })
        } else {
            None
        });
    }
    cycles
}

/// CordicIterCL<8>: issue/busy/valid/out_x/y/z.
#[test]
fn equiv_cordic_iter() {
    let seed = 0xE510_0007u64;
    let cycles = cordic_cycles(seed);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.is_some(),
            Some(c.as_ref().map(pack_cordic_req).unwrap_or_else(|| "0".into())));
        for q in ["busy", "valid", "out_x", "out_y", "out_z"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(CordicIterCL::<8>::construct());
    let issue = ext(&mut sim, &dut, "issue", CordicIterCL::<8>::issue_ref());
    let busy = ext(&mut sim, &dut, "busy", CordicIterCL::<8>::busy_ref());
    let valid = ext(&mut sim, &dut, "valid", CordicIterCL::<8>::valid_ref());
    let ox = ext(&mut sim, &dut, "out_x", CordicIterCL::<8>::out_x_ref());
    let oy = ext(&mut sim, &dut, "out_y", CordicIterCL::<8>::out_y_ref());
    let oz = ext(&mut sim, &dut, "out_z", CordicIterCL::<8>::out_z_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(),
                c.unwrap_or(CordicReq { x: 0, y: 0, z: 0, mode: CordicMode::Rotate }),
                pack_unit),
            busy.part(&obs, true, (), pack_bool),
            valid.part(&obs, true, (), pack_bool),
            ox.part(&obs, true, (), pack_i32),
            oy.part(&obs, true, (), pack_i32),
            oz.part(&obs, true, (), pack_i32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("cordic_iter", &src1("cordic.rs", stdlib_src!("cordic.rs")),
        &EmitConfig::new("CordicIterCL").const_param("ITERS", 8),
        &stim, &[], &cl, seed);
}

/// CordicPipeCL<8>: issue/valid/out_x/y/z.
#[test]
fn equiv_cordic_pipe() {
    let seed = 0xE510_0008u64;
    let cycles = cordic_cycles(seed);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.is_some(),
            Some(c.as_ref().map(pack_cordic_req).unwrap_or_else(|| "0".into())));
        for q in ["valid", "out_x", "out_y", "out_z"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(CordicPipeCL::<8>::construct());
    let issue = ext(&mut sim, &dut, "issue", CordicPipeCL::<8>::issue_ref());
    let valid = ext(&mut sim, &dut, "valid", CordicPipeCL::<8>::valid_ref());
    let ox = ext(&mut sim, &dut, "out_x", CordicPipeCL::<8>::out_x_ref());
    let oy = ext(&mut sim, &dut, "out_y", CordicPipeCL::<8>::out_y_ref());
    let oz = ext(&mut sim, &dut, "out_z", CordicPipeCL::<8>::out_z_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(),
                c.unwrap_or(CordicReq { x: 0, y: 0, z: 0, mode: CordicMode::Rotate }),
                pack_unit),
            valid.part(&obs, true, (), pack_bool),
            ox.part(&obs, true, (), pack_i32),
            oy.part(&obs, true, (), pack_i32),
            oz.part(&obs, true, (), pack_i32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("cordic_pipe", &src1("cordic.rs", stdlib_src!("cordic.rs")),
        &EmitConfig::new("CordicPipeCL").const_param("ITERS", 8),
        &stim, &[], &cl, seed);
}

/// BoothMulCL<16,32>: issue/valid/hi/lo.
#[test]
fn equiv_booth_mul() {
    let seed = 0xE510_0009u64;
    let req = |a: u64, b: u64, sign_a: bool, sign_b: bool| BoothReq {
        a: Bits::<16>::from_u64(a), b: Bits::<16>::from_u64(b), sign_a, sign_b,
    };
    let mut cycles = vec![
        None,
        Some(req(0x8000, 0x8000, true, true)),
        Some(req(0xffff, 0xffff, false, false)),
        Some(req(0x8000, 0xffff, true, false)),
        Some(req(0, 0xffff, false, true)),
        None,
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(if rng.bit(85) {
            Some(req(rng.next() & 0xffff, rng.next() & 0xffff, rng.bit(50), rng.bit(50)))
        } else {
            None
        });
    }
    let pack_req = |r: &BoothReq<16>| pack_hex(&[
        (r.a.to_u64() as u128, 16), (r.b.to_u64() as u128, 16),
        (r.sign_a as u128, 1), (r.sign_b as u128, 1),
    ]);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.is_some(),
            Some(c.as_ref().map(pack_req).unwrap_or_else(|| "0".into())));
        for q in ["valid", "hi", "lo"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(BoothMulCL::<16, 32>::construct());
    let issue = ext(&mut sim, &dut, "issue", BoothMulCL::<16, 32>::issue_ref());
    let valid = ext(&mut sim, &dut, "valid", BoothMulCL::<16, 32>::valid_ref());
    let hi = ext(&mut sim, &dut, "hi", BoothMulCL::<16, 32>::hi_ref());
    let lo = ext(&mut sim, &dut, "lo", BoothMulCL::<16, 32>::lo_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(), c.unwrap_or(req(0, 0, false, false)), pack_unit),
            valid.part(&obs, true, (), pack_bool),
            hi.part(&obs, true, (), pack_bits::<16>),
            lo.part(&obs, true, (), pack_bits::<16>),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("booth_mul", &src1("booth.rs", stdlib_src!("booth.rs")),
        &EmitConfig::new("BoothMulCL").const_param("N", 16).const_param("R", 32),
        &stim, &[], &cl, seed);
}

fn mul_op_tag(op: MulOp) -> u128 {
    match op {
        MulOp::Mul => 0, MulOp::Mulh => 1, MulOp::Mulhsu => 2, MulOp::Mulhu => 3,
        MulOp::Mulw => 4, MulOp::Clmul => 5, MulOp::Clmulh => 6, MulOp::Clmulr => 7,
    }
}

/// MultiplierCL<32,4>: issue/valid/trans_id/result.
#[test]
fn equiv_multiplier() {
    let seed = 0xE510_000au64;
    let ops = [MulOp::Mul, MulOp::Mulh, MulOp::Mulhsu, MulOp::Mulhu,
               MulOp::Mulw, MulOp::Clmul, MulOp::Clmulh, MulOp::Clmulr];
    let req = |op: MulOp, a: u64, b: u64, id: u64| MulReq {
        op, a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(b),
        id: Bits::<4>::from_u64(id),
    };
    let mut cycles = vec![
        None,
        Some(req(MulOp::Mul, 0xffff_ffff, 0xffff_ffff, 1)),
        Some(req(MulOp::Mulh, 0x8000_0000, 0x8000_0000, 2)),
        Some(req(MulOp::Clmul, 0x5555_5555, 0xaaaa_aaaa, 3)),
        None,
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(if rng.bit(85) {
            Some(req(ops[rng.range(8) as usize],
                     rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff,
                     rng.range(16)))
        } else {
            None
        });
    }
    let pack_req = |r: &MulReq<32, 4>| pack_hex(&[
        (mul_op_tag(r.op), 3), (r.a.to_u64() as u128, 32),
        (r.b.to_u64() as u128, 32), (r.id.to_u64() as u128, 4),
    ]);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.is_some(),
            Some(c.as_ref().map(pack_req).unwrap_or_else(|| "0".into())));
        for q in ["valid", "trans_id", "result"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(MultiplierCL::<32, 4>::construct());
    let issue = ext(&mut sim, &dut, "issue", MultiplierCL::<32, 4>::issue_ref());
    let valid = ext(&mut sim, &dut, "valid", MultiplierCL::<32, 4>::valid_ref());
    let tid = ext(&mut sim, &dut, "trans_id", MultiplierCL::<32, 4>::trans_id_ref());
    let result = ext(&mut sim, &dut, "result", MultiplierCL::<32, 4>::result_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.is_some(), c.unwrap_or(req(MulOp::Mul, 0, 0, 0)), pack_unit),
            valid.part(&obs, true, (), pack_bool),
            tid.part(&obs, true, (), pack_bits::<4>),
            result.part(&obs, true, (), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("multiplier", &src1("m_unit.rs", stdlib_src!("m_unit.rs")),
        &EmitConfig::new("MultiplierCL").const_param("XLEN", 32).const_param("IDW", 4),
        &stim, &[], &cl, seed);
}

fn div_op_tag(op: DivOp) -> u128 {
    match op {
        DivOp::Div => 0, DivOp::Divu => 1, DivOp::Rem => 2, DivOp::Remu => 3,
        DivOp::Divw => 4, DivOp::Divuw => 5, DivOp::Remw => 6, DivOp::Remuw => 7,
    }
}

/// SerDivCL<32,4>: issue/flush/take_result + queries.
#[test]
fn equiv_ser_div() {
    let seed = 0xE510_000bu64;
    let ops = [DivOp::Div, DivOp::Divu, DivOp::Rem, DivOp::Remu,
               DivOp::Divw, DivOp::Divuw, DivOp::Remw, DivOp::Remuw];
    #[derive(Clone, Copy)]
    struct Cyc { issue: Option<DivReq<32, 4>>, flush: bool, take: bool }
    let req = |op: DivOp, a: u64, b: u64, id: u64| DivReq {
        op, a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(b),
        id: Bits::<4>::from_u64(id),
    };
    let mut cycles = vec![
        Cyc { issue: None, flush: false, take: true },
        Cyc { issue: Some(req(DivOp::Div, 100, 7, 1)), flush: false, take: false },
        Cyc { issue: Some(req(DivOp::Divu, 0xffff_ffff, 0, 2)), flush: false, take: true },
        Cyc { issue: None, flush: true, take: false },
        Cyc { issue: Some(req(DivOp::Rem, 0x8000_0000, 0xffff_ffff, 3)), flush: false, take: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..260 {
        cycles.push(Cyc {
            issue: if rng.bit(35) {
                Some(req(ops[rng.range(8) as usize],
                         rng.next() & 0xffff_ffff,
                         if rng.bit(10) { 0 } else { rng.next() & 0xffff_ffff },
                         rng.range(16)))
            } else {
                None
            },
            flush: rng.bit(4),
            take: rng.bit(60),
        });
    }
    let pack_req = |r: &DivReq<32, 4>| pack_hex(&[
        (div_op_tag(r.op), 3), (r.a.to_u64() as u128, 32),
        (r.b.to_u64() as u128, 32), (r.id.to_u64() as u128, 4),
    ]);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.issue.is_some(),
            Some(c.issue.as_ref().map(pack_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "flush", c.flush, None);
        stim_put(&mut m, "take_result", c.take, None);
        for q in ["in_ready", "out_valid", "id_out", "result"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(SerDivCL::<32, 4>::construct());
    let issue = ext(&mut sim, &dut, "issue", SerDivCL::<32, 4>::issue_ref());
    let flush = ext(&mut sim, &dut, "flush", SerDivCL::<32, 4>::flush_ref());
    let take = ext(&mut sim, &dut, "take_result", SerDivCL::<32, 4>::take_result_ref());
    let in_ready = ext(&mut sim, &dut, "in_ready", SerDivCL::<32, 4>::in_ready_ref());
    let out_valid = ext(&mut sim, &dut, "out_valid", SerDivCL::<32, 4>::out_valid_ref());
    let id_out = ext(&mut sim, &dut, "id_out", SerDivCL::<32, 4>::id_out_ref());
    let result = ext(&mut sim, &dut, "result", SerDivCL::<32, 4>::result_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.issue.is_some(), c.issue.unwrap_or(req(DivOp::Div, 0, 1, 0)), pack_unit),
            flush.part(&obs, c.flush, (), pack_unit),
            take.part(&obs, c.take, (), pack_unit),
            in_ready.part(&obs, true, (), pack_bool),
            out_valid.part(&obs, true, (), pack_bool),
            id_out.part(&obs, true, (), pack_bits::<4>),
            result.part(&obs, true, (), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("ser_div", &src1("m_unit.rs", stdlib_src!("m_unit.rs")),
        &EmitConfig::new("SerDivCL").const_param("WIDTH", 32).const_param("IDW", 4),
        &stim, &[], &cl, seed);
}

/// DigitSerialMulCL<32,32,8,4,64,4>: issue/take_result + queries.
#[test]
fn equiv_digit_serial_mul() {
    let seed = 0xE510_000cu64;
    #[derive(Clone, Copy)]
    struct Cyc { issue: Option<ChunkedMulReq<32, 32, 4>>, take: bool }
    let req = |sign_a: bool, sign_b: bool, a: u64, b: u64, id: u64| ChunkedMulReq {
        sign_a, sign_b, a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(b),
        id: Bits::<4>::from_u64(id),
    };
    let mut cycles = vec![
        Cyc { issue: None, take: true },
        Cyc { issue: Some(req(true, true, 0x8000_0000, 0x8000_0000, 1)), take: false },
        Cyc { issue: Some(req(false, false, 0xffff_ffff, 0xffff_ffff, 2)), take: true },
        Cyc { issue: None, take: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..260 {
        cycles.push(Cyc {
            issue: if rng.bit(30) {
                Some(req(rng.bit(50), rng.bit(50),
                         rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff,
                         rng.range(16)))
            } else {
                None
            },
            take: rng.bit(60),
        });
    }
    let pack_req = |r: &ChunkedMulReq<32, 32, 4>| pack_hex(&[
        (r.sign_a as u128, 1), (r.sign_b as u128, 1),
        (r.a.to_u64() as u128, 32), (r.b.to_u64() as u128, 32),
        (r.id.to_u64() as u128, 4),
    ]);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "issue", c.issue.is_some(),
            Some(c.issue.as_ref().map(pack_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "take_result", c.take, None);
        for q in ["in_ready", "out_valid", "result", "id_out"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::construct());
    let issue = ext(&mut sim, &dut, "issue", DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::issue_ref());
    let take = ext(&mut sim, &dut, "take_result", DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::take_result_ref());
    let in_ready = ext(&mut sim, &dut, "in_ready", DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::in_ready_ref());
    let out_valid = ext(&mut sim, &dut, "out_valid", DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::out_valid_ref());
    let result = ext(&mut sim, &dut, "result", DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::result_ref());
    let id_out = ext(&mut sim, &dut, "id_out", DigitSerialMulCL::<32, 32, 8, 4, 64, 4>::id_out_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            issue.part(&obs, c.issue.is_some(), c.issue.unwrap_or(req(false, false, 0, 0, 0)), pack_unit),
            take.part(&obs, c.take, (), pack_unit),
            in_ready.part(&obs, true, (), pack_bool),
            out_valid.part(&obs, true, (), pack_bool),
            result.part(&obs, true, (), pack_bits::<64>),
            id_out.part(&obs, true, (), pack_bits::<4>),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("digit_serial_mul", &src1("chunked_mul.rs", stdlib_src!("chunked_mul.rs")),
        &EmitConfig::new("DigitSerialMulCL")
            .const_param("NA", 32).const_param("NB", 32).const_param("C", 8)
            .const_param("CPC", 4).const_param("R", 64).const_param("IDW", 4),
        &stim, &[], &cl, seed);
}

/// FpDivSqrtCL<32,8,23>: req/deq/resp_ready/busy.
#[test]
fn equiv_fp_divsqrt() {
    let seed = 0xE510_000du64;
    #[derive(Clone, Copy)]
    struct Cyc { req: Option<FpDivSqrtReq<32>>, deq: bool }
    let div = |rm: u64, a: u64, b: u64| FpDivSqrtReq {
        op: FpDivSqrtOp::Div, rm: Bits::<3>::from_u64(rm),
        a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(b),
    };
    let sqrt = |rm: u64, a: u64| FpDivSqrtReq {
        op: FpDivSqrtOp::Sqrt, rm: Bits::<3>::from_u64(rm),
        a: Bits::<32>::from_u64(a), b: Bits::<32>::from_u64(0),
    };
    let mut cycles = vec![
        Cyc { req: None, deq: true },
        Cyc { req: Some(div(0, 0x3f80_0000, 0x4000_0000)), deq: false },
        Cyc { req: Some(sqrt(0, 0x4080_0000)), deq: true },
        Cyc { req: Some(div(1, 0x7f80_0000, 0x0000_0000)), deq: true },
        Cyc { req: Some(div(2, 0x0000_0001, 0x7f7f_ffff)), deq: true },
        Cyc { req: Some(sqrt(3, 0xbf80_0000)), deq: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..320 {
        cycles.push(Cyc {
            req: if rng.bit(30) {
                if rng.bit(50) {
                    Some(div(rng.range(5), rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff))
                } else {
                    Some(sqrt(rng.range(5), rng.next() & 0xffff_ffff))
                }
            } else {
                None
            },
            deq: rng.bit(70),
        });
    }
    let pack_req = |r: &FpDivSqrtReq<32>| pack_hex(&[
        (matches!(r.op, FpDivSqrtOp::Sqrt) as u128, 1),
        (r.rm.to_u64() as u128, 3), (r.a.to_u64() as u128, 32),
        (r.b.to_u64() as u128, 32),
    ]);
    let pack_resp = |r: FpDivSqrtResp<32>| pack_hex(&[
        (r.result.to_u64() as u128, 32), (r.fflags.to_u64() as u128, 5),
    ]);
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "req", c.req.is_some(),
            Some(c.req.as_ref().map(pack_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "deq", c.deq, None);
        stim_put(&mut m, "resp_ready", true, None);
        stim_put(&mut m, "busy", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(FpDivSqrtCL::<32, 8, 23>::construct());
    let req = ext(&mut sim, &dut, "req", FpDivSqrtCL::<32, 8, 23>::req_ref());
    let deq = ext(&mut sim, &dut, "deq", FpDivSqrtCL::<32, 8, 23>::deq_ref());
    let rr = ext(&mut sim, &dut, "resp_ready", FpDivSqrtCL::<32, 8, 23>::resp_ready_ref());
    let busy = ext(&mut sim, &dut, "busy", FpDivSqrtCL::<32, 8, 23>::busy_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req.part(&obs, c.req.is_some(), c.req.unwrap_or(div(0, 0, 0)), pack_unit),
            deq.part(&obs, c.deq, (), pack_resp),
            rr.part(&obs, true, (), pack_bool),
            busy.part(&obs, true, (), pack_bool),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("fp_divsqrt", &src1("fp_divsqrt.rs", stdlib_src!("fp_divsqrt.rs")),
        &EmitConfig::new("FpDivSqrtCL")
            .const_param("W", 32).const_param("EXP", 8).const_param("MAN", 23),
        &stim, &[], &cl, seed);
}

fn pack_ram_write(r: &RamWrite<32, 4>) -> String {
    pack_hex(&[
        (r.addr as u128, 32), (r.data.to_u64() as u128, 32),
        (r.mask.to_u64() as u128, 4),
    ])
}
fn pack_ram_access(r: &RamAccess<32, 4>) -> String {
    pack_hex(&[
        (r.addr as u128, 32), (r.write as u128, 1),
        (r.data.to_u64() as u128, 32), (r.mask.to_u64() as u128, 4),
    ])
}
fn ram_write(addr: u32, data: u64, mask: u64) -> RamWrite<32, 4> {
    RamWrite { addr, data: Bits::<32>::from_u64(data), mask: Bits::<4>::from_u64(mask) }
}
fn ram_access(addr: u32, write: bool, data: u64, mask: u64) -> RamAccess<32, 4> {
    RamAccess {
        addr, write, data: Bits::<32>::from_u64(data),
        mask: Bits::<4>::from_u64(mask),
    }
}

/// AsyncRamCL<32,16,4> Old/Zero: write claim + combinational read.
#[test]
fn equiv_async_ram() {
    let seed = 0xE510_000eu64;
    #[derive(Clone, Copy)]
    struct Cyc { write: Option<RamWrite<32, 4>>, read: Option<u32> }
    // Fill first: SV state init is the poison default (the
    // RamInit::Zero construct seeding has no SV counterpart).
    let mut cycles: Vec<Cyc> = (0..16u32)
        .map(|i| Cyc { write: Some(ram_write(i, 0x1000 + i as u64, 0xf)), read: None })
        .collect();
    cycles.extend([
        Cyc { write: None, read: Some(0) },
        Cyc { write: Some(ram_write(3, 0xdead_beef, 0xf)), read: Some(3) },
        Cyc { write: Some(ram_write(3, 0x1111_2222, 0x5)), read: Some(3) },
        Cyc { write: None, read: Some(3) },
        Cyc { write: Some(ram_write(15, 0xffff_ffff, 0xa)), read: Some(15) },
    ]);
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            write: if rng.bit(60) {
                Some(ram_write(rng.range(16) as u32, rng.next() & 0xffff_ffff, rng.range(16)))
            } else {
                None
            },
            read: Some(rng.range(16) as u32),
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "write", c.write.is_some(),
            Some(c.write.as_ref().map(pack_ram_write).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "read", c.read.is_some(), Some(hx(c.read.unwrap_or(0) as u128)));
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(AsyncRamCL::<32, 16, 4>::construct_with(Rdw::Old, RamInit::Zero));
    let write = ext(&mut sim, &dut, "write", AsyncRamCL::<32, 16, 4>::write_ref());
    let read = ext(&mut sim, &dut, "read", AsyncRamCL::<32, 16, 4>::read_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            write.part(&obs, c.write.is_some(), c.write.unwrap_or(ram_write(0, 0, 0)), pack_unit),
            read.part(&obs, c.read.is_some(), c.read.unwrap_or(0), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("async_ram", &src1("ram.rs", stdlib_src!("ram.rs")),
        &EmitConfig::new("AsyncRamCL")
            .const_param("W", 32).const_param("DEPTH", 16).const_param("LANES", 4)
            .config_value("rdw", "Rdw::Old").config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
        &stim, &[], &cl, seed);
}

/// SyncRam1rwCL<32,16,4,1> Old/Zero: access + rvalid/rdata/resp.
#[test]
fn equiv_sync_ram_1rw() {
    let seed = 0xE510_000fu64;
    // Fill first (poison SV init; see equiv_async_ram).
    let mut cycles: Vec<Option<RamAccess<32, 4>>> = (0..16u32)
        .map(|i| Some(ram_access(i, true, 0x1000 + i as u64, 0xf)))
        .collect();
    cycles.extend([
        None,
        Some(ram_access(3, true, 0xdead_beef, 0xf)),
        Some(ram_access(3, false, 0, 0)),
        Some(ram_access(3, true, 0x1111_2222, 0x5)),
        Some(ram_access(3, false, 0, 0)),
        None,
    ]);
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(if rng.bit(75) {
            Some(ram_access(rng.range(16) as u32, rng.bit(50),
                            rng.next() & 0xffff_ffff, rng.range(16)))
        } else {
            None
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "access", c.is_some(),
            Some(c.as_ref().map(pack_ram_access).unwrap_or_else(|| "0".into())));
        for q in ["rvalid", "rdata", "resp"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(SyncRam1rwCL::<32, 16, 4, 1>::construct_with(Rdw::Old, RamInit::Zero));
    let access = ext(&mut sim, &dut, "access", SyncRam1rwCL::<32, 16, 4, 1>::access_ref());
    let rvalid = ext(&mut sim, &dut, "rvalid", SyncRam1rwCL::<32, 16, 4, 1>::rvalid_ref());
    let rdata = ext(&mut sim, &dut, "rdata", SyncRam1rwCL::<32, 16, 4, 1>::rdata_ref());
    let resp = ext(&mut sim, &dut, "resp", SyncRam1rwCL::<32, 16, 4, 1>::resp_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            access.part(&obs, c.is_some(), c.unwrap_or(ram_access(0, false, 0, 0)), pack_unit),
            rvalid.part(&obs, true, (), pack_bool),
            rdata.part(&obs, true, (), pack_bits32),
            resp.part(&obs, true, (), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("sync_ram_1rw", &src1("ram.rs", stdlib_src!("ram.rs")),
        &EmitConfig::new("SyncRam1rwCL")
            .const_param("W", 32).const_param("DEPTH", 16).const_param("LANES", 4)
            .const_param("LATENCY", 1)
            .config_value("rdw", "Rdw::Old").config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
        &stim, &[], &cl, seed);
}

/// Ram1r1wCL<32,16,4,1> Old/Zero: read/write + rvalid/rdata/resp.
#[test]
fn equiv_ram_1r1w() {
    let seed = 0xE510_0010u64;
    #[derive(Clone, Copy)]
    struct Cyc { read: Option<u32>, write: Option<RamWrite<32, 4>> }
    // Fill first (poison SV init; see equiv_async_ram).
    let mut cycles: Vec<Cyc> = (0..16u32)
        .map(|i| Cyc { read: None, write: Some(ram_write(i, 0x1000 + i as u64, 0xf)) })
        .collect();
    cycles.extend([
        Cyc { read: Some(0), write: None },
        Cyc { read: Some(3), write: Some(ram_write(3, 0xdead_beef, 0xf)) },
        Cyc { read: Some(3), write: None },
        Cyc { read: None, write: Some(ram_write(3, 0x1111_2222, 0x5)) },
        Cyc { read: Some(3), write: Some(ram_write(4, 0xffff_ffff, 0xa)) },
    ]);
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            read: if rng.bit(70) { Some(rng.range(16) as u32) } else { None },
            write: if rng.bit(50) {
                Some(ram_write(rng.range(16) as u32, rng.next() & 0xffff_ffff, rng.range(16)))
            } else {
                None
            },
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "read", c.read.is_some(), Some(hx(c.read.unwrap_or(0) as u128)));
        stim_put(&mut m, "write", c.write.is_some(),
            Some(c.write.as_ref().map(pack_ram_write).unwrap_or_else(|| "0".into())));
        for q in ["rvalid", "rdata", "resp"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(Ram1r1wCL::<32, 16, 4, 1>::construct_with(Rdw::Old, RamInit::Zero));
    let read = ext(&mut sim, &dut, "read", Ram1r1wCL::<32, 16, 4, 1>::read_ref());
    let write = ext(&mut sim, &dut, "write", Ram1r1wCL::<32, 16, 4, 1>::write_ref());
    let rvalid = ext(&mut sim, &dut, "rvalid", Ram1r1wCL::<32, 16, 4, 1>::rvalid_ref());
    let rdata = ext(&mut sim, &dut, "rdata", Ram1r1wCL::<32, 16, 4, 1>::rdata_ref());
    let resp = ext(&mut sim, &dut, "resp", Ram1r1wCL::<32, 16, 4, 1>::resp_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            read.part(&obs, c.read.is_some(), c.read.unwrap_or(0), pack_unit),
            write.part(&obs, c.write.is_some(), c.write.unwrap_or(ram_write(0, 0, 0)), pack_unit),
            rvalid.part(&obs, true, (), pack_bool),
            rdata.part(&obs, true, (), pack_bits32),
            resp.part(&obs, true, (), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("ram_1r1w", &src1("ram.rs", stdlib_src!("ram.rs")),
        &EmitConfig::new("Ram1r1wCL")
            .const_param("W", 32).const_param("DEPTH", 16).const_param("LANES", 4)
            .const_param("LATENCY", 1)
            .config_value("rdw", "Rdw::Old").config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
        &stim, &[], &cl, seed);
}

/// Ram2rwCL<32,16,4,1> Old/Old HighWins Zero: two access ports.
#[test]
fn equiv_ram_2rw() {
    use ratchet_stdlib::ram::Ww;
    let seed = 0xE510_0011u64;
    #[derive(Clone, Copy)]
    struct Cyc { a0: Option<RamAccess<32, 4>>, a1: Option<RamAccess<32, 4>> }
    // Fill first (poison SV init; see equiv_async_ram).
    let mut cycles: Vec<Cyc> = (0..16u32)
        .map(|i| Cyc { a0: Some(ram_access(i, true, 0x1000 + i as u64, 0xf)), a1: None })
        .collect();
    cycles.extend([
        Cyc { a0: Some(ram_access(3, true, 0xdead_beef, 0xf)),
              a1: Some(ram_access(3, true, 0x1111_2222, 0x5)) },
        Cyc { a0: Some(ram_access(3, false, 0, 0)),
              a1: Some(ram_access(3, false, 0, 0)) },
        Cyc { a0: None, a1: Some(ram_access(4, true, 0xffff_ffff, 0xa)) },
        Cyc { a0: Some(ram_access(4, false, 0, 0)), a1: None },
    ]);
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        let mk = |rng: &mut Rng| if rng.bit(65) {
            Some(ram_access(rng.range(16) as u32, rng.bit(50),
                            rng.next() & 0xffff_ffff, rng.range(16)))
        } else {
            None
        };
        cycles.push(Cyc { a0: mk(&mut rng), a1: mk(&mut rng) });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "access0", c.a0.is_some(),
            Some(c.a0.as_ref().map(pack_ram_access).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "access1", c.a1.is_some(),
            Some(c.a1.as_ref().map(pack_ram_access).unwrap_or_else(|| "0".into())));
        for q in ["rvalid0", "rdata0", "resp0", "rvalid1", "rdata1", "resp1"] {
            stim_put(&mut m, q, true, None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(Ram2rwCL::<32, 16, 4, 1>::construct_with(
        Rdw::Old, Rdw::Old, Ww::HighWins, RamInit::Zero));
    let access0 = ext(&mut sim, &dut, "access0", Ram2rwCL::<32, 16, 4, 1>::access0_ref());
    let access1 = ext(&mut sim, &dut, "access1", Ram2rwCL::<32, 16, 4, 1>::access1_ref());
    let rvalid0 = ext(&mut sim, &dut, "rvalid0", Ram2rwCL::<32, 16, 4, 1>::rvalid0_ref());
    let rdata0 = ext(&mut sim, &dut, "rdata0", Ram2rwCL::<32, 16, 4, 1>::rdata0_ref());
    let resp0 = ext(&mut sim, &dut, "resp0", Ram2rwCL::<32, 16, 4, 1>::resp0_ref());
    let rvalid1 = ext(&mut sim, &dut, "rvalid1", Ram2rwCL::<32, 16, 4, 1>::rvalid1_ref());
    let rdata1 = ext(&mut sim, &dut, "rdata1", Ram2rwCL::<32, 16, 4, 1>::rdata1_ref());
    let resp1 = ext(&mut sim, &dut, "resp1", Ram2rwCL::<32, 16, 4, 1>::resp1_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            access0.part(&obs, c.a0.is_some(), c.a0.unwrap_or(ram_access(0, false, 0, 0)), pack_unit),
            access1.part(&obs, c.a1.is_some(), c.a1.unwrap_or(ram_access(0, false, 0, 0)), pack_unit),
            rvalid0.part(&obs, true, (), pack_bool),
            rdata0.part(&obs, true, (), pack_bits32),
            resp0.part(&obs, true, (), pack_bits32),
            rvalid1.part(&obs, true, (), pack_bool),
            rdata1.part(&obs, true, (), pack_bits32),
            resp1.part(&obs, true, (), pack_bits32),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("ram_2rw", &src1("ram.rs", stdlib_src!("ram.rs")),
        &EmitConfig::new("Ram2rwCL")
            .const_param("W", 32).const_param("DEPTH", 16).const_param("LANES", 4)
            .const_param("LATENCY", 1)
            .config_value("rdw0", "Rdw::Old").config_value("rdw1", "Rdw::Old")
            .config_value("ww", "Ww::HighWins").config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
        &stim, &[], &cl, seed);
}

/// WidthSplitRamCL<4,16>: req/rsp/rsp_take (banked RamReq).
#[test]
fn equiv_width_split_ram() {
    let seed = 0xE510_0012u64;
    #[derive(Clone, Copy)]
    struct Cyc { req: Option<BankedRamReq>, take: bool }
    let wr = |addr: u32, wdata: u64, wmask: u8| BankedRamReq { addr, we: true, wdata, wmask };
    let rd = |addr: u32| BankedRamReq { addr, we: false, wdata: 0, wmask: 0 };
    let mut cycles = vec![
        Cyc { req: None, take: true },
        Cyc { req: Some(wr(3, 0xdead_beef_cafe_f00d, 0x0f)), take: false },
        Cyc { req: Some(rd(3)), take: true },
        Cyc { req: Some(wr(3, 0x1111_2222_3333_4444, 0x05)), take: true },
        Cyc { req: Some(rd(3)), take: true },
        Cyc { req: None, take: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            req: if rng.bit(70) {
                let addr = rng.range(16) as u32;
                Some(if rng.bit(50) {
                    wr(addr, rng.next(), rng.range(16) as u8)
                } else {
                    rd(addr)
                })
            } else {
                None
            },
            take: rng.bit(70),
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "req", c.req.is_some(),
            Some(c.req.map(pack_banked_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "rsp", true, None);
        stim_put(&mut m, "rsp_take", c.take, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(WidthSplitRamCL::<4, 16>::construct());
    let req = ext(&mut sim, &dut, "req", WidthSplitRamCL::<4, 16>::req_ref());
    let rsp = ext(&mut sim, &dut, "rsp", WidthSplitRamCL::<4, 16>::rsp_ref());
    let take = ext(&mut sim, &dut, "rsp_take", WidthSplitRamCL::<4, 16>::rsp_take_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req.part(&obs, c.req.is_some(), c.req.unwrap_or(rd(0)), pack_bool),
            rsp.part(&obs, true, (), pack_opt_u64),
            take.part(&obs, c.take, (), pack_unit),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("width_split_ram", &src1("ram_banked.rs", stdlib_src!("ram_banked.rs")),
        &EmitConfig::new("WidthSplitRamCL").const_param("LANES", 4).const_param("DEPTH", 16),
        &stim, &[], &cl, seed);
}

/// EccRamCL<32,6,38,39,16,false,false>: req/rsp/rvalid/rdata/rerror.
#[test]
fn equiv_ecc_ram() {
    let seed = 0xE510_0013u64;
    #[derive(Clone, Copy)]
    struct Cyc { req: Option<EccReq<32>>, rsp: bool }
    let wr = |addr: u32, wdata: u64, wmask: u64| EccReq {
        write: true, addr, wdata: Bits::<32>::from_u64(wdata),
        wmask: Bits::<32>::from_u64(wmask),
    };
    let rd = |addr: u32| EccReq {
        write: false, addr, wdata: Bits::<32>::from_u64(0),
        wmask: Bits::<32>::from_u64(0),
    };
    let mut cycles = vec![
        Cyc { req: None, rsp: true },
        Cyc { req: Some(wr(3, 0xdead_beef, 0xffff_ffff)), rsp: false },
        Cyc { req: Some(rd(3)), rsp: true },
        Cyc { req: Some(wr(3, 0x1111_2222, 0xffff_ffff)), rsp: true },
        Cyc { req: Some(rd(3)), rsp: true },
        Cyc { req: None, rsp: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            req: if rng.bit(70) {
                let addr = rng.range(16) as u32;
                Some(if rng.bit(50) {
                    wr(addr, rng.next() & 0xffff_ffff, 0xffff_ffff)
                } else {
                    rd(addr)
                })
            } else {
                None
            },
            rsp: rng.bit(70),
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "req", c.req.is_some(),
            Some(c.req.map(pack_ecc_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "rsp", c.rsp, None);
        stim_put(&mut m, "rvalid", true, None);
        stim_put(&mut m, "rdata", true, None);
        stim_put(&mut m, "rerror", true, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(EccRamCL::<32, 6, 38, 39, 16, false, false>::construct());
    let req = ext(&mut sim, &dut, "req", EccRamCL::<32, 6, 38, 39, 16, false, false>::req_ref());
    let rsp = ext(&mut sim, &dut, "rsp", EccRamCL::<32, 6, 38, 39, 16, false, false>::rsp_ref());
    let rvalid = ext(&mut sim, &dut, "rvalid", EccRamCL::<32, 6, 38, 39, 16, false, false>::rvalid_ref());
    let rdata = ext(&mut sim, &dut, "rdata", EccRamCL::<32, 6, 38, 39, 16, false, false>::rdata_ref());
    let rerror = ext(&mut sim, &dut, "rerror", EccRamCL::<32, 6, 38, 39, 16, false, false>::rerror_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req.part(&obs, c.req.is_some(), c.req.unwrap_or(rd(0)), pack_unit),
            rsp.part(&obs, c.rsp, (), pack_ecc_rsp),
            rvalid.part(&obs, true, (), pack_bool),
            rdata.part(&obs, true, (), pack_bits32),
            rerror.part(&obs, true, (), pack_bits::<2>),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("ecc_ram",
        &src2(("ram_rom_ecc.rs", stdlib_src!("ram_rom_ecc.rs")),
              ("crc_ecc.rs", stdlib_src!("crc_ecc.rs"))),
        &EmitConfig::new("EccRamCL")
            .const_param("W", 32).const_param("PW", 6).const_param("CW", 38)
            .const_param("TW", 39).const_param("DEPTH", 16)
            .const_param("IN_PIPE", 0).const_param("OUT_PIPE", 0)
            .field_len("mem", 16),
        &stim, &[], &cl, seed);
}

/// MacroRam1rwTwinCL<16> (macro-generated twin): req/rsp/rsp_take.
#[test]
fn equiv_macro_ram_1rw_twin() {
    let seed = 0xE510_0014u64;
    #[derive(Clone, Copy)]
    struct Cyc { req: Option<BankedRamReq>, take: bool }
    let wr = |addr: u32, wdata: u64, wmask: u8| BankedRamReq { addr, we: true, wdata, wmask };
    let rd = |addr: u32| BankedRamReq { addr, we: false, wdata: 0, wmask: 0 };
    let mut cycles = vec![
        Cyc { req: None, take: true },
        Cyc { req: Some(wr(3, 0xdead_beef_cafe_f00d, 0xff)), take: false },
        Cyc { req: Some(rd(3)), take: true },
        Cyc { req: Some(wr(3, 0x1111_2222_3333_4444, 0x0f)), take: true },
        Cyc { req: Some(rd(3)), take: true },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            req: if rng.bit(70) {
                let addr = rng.range(16) as u32;
                Some(if rng.bit(50) {
                    wr(addr, rng.next(), rng.next() as u8)
                } else {
                    rd(addr)
                })
            } else {
                None
            },
            take: rng.bit(70),
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "req", c.req.is_some(),
            Some(c.req.map(pack_banked_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "rsp", true, None);
        stim_put(&mut m, "rsp_take", c.take, None);
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(MacroRam1rwTwinCL::<16>::construct(0));
    let req = ext(&mut sim, &dut, "req", MacroRam1rwTwinCL::<16>::req_ref());
    let rsp = ext(&mut sim, &dut, "rsp", MacroRam1rwTwinCL::<16>::rsp_ref());
    let take = ext(&mut sim, &dut, "rsp_take", MacroRam1rwTwinCL::<16>::rsp_take_ref());
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req.part(&obs, c.req.is_some(), c.req.unwrap_or(rd(0)), pack_bool),
            rsp.part(&obs, true, (), pack_opt_u64),
            take.part(&obs, c.take, (), pack_unit),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("macro_ram_1rw_twin", &src1("ram_banked.rs", stdlib_src!("ram_banked.rs")),
        &EmitConfig::new("MacroRam1rwTwinCL").const_param("DEPTH", 16)
            .config_value("impl_key", "0"),
        &stim, &[], &cl, seed);
}

/// MacroRam1rw1rTwinCL<16>: req_rw/req_r/rsp[2]/rsp_take[2].
#[test]
fn equiv_macro_ram_1rw1r_twin() {
    use ratchet_stdlib::ram_banked::RamReadReq;
    let seed = 0xE510_0015u64;
    #[derive(Clone, Copy)]
    struct Cyc { rw: Option<BankedRamReq>, r: Option<u32>, take: [bool; 2] }
    let wr = |addr: u32, wdata: u64, wmask: u8| BankedRamReq { addr, we: true, wdata, wmask };
    let rd = |addr: u32| BankedRamReq { addr, we: false, wdata: 0, wmask: 0 };
    let mut cycles = vec![
        Cyc { rw: None, r: None, take: [true, true] },
        Cyc { rw: Some(wr(3, 0xdead_beef_cafe_f00d, 0xff)), r: Some(3), take: [false, false] },
        Cyc { rw: Some(rd(3)), r: Some(3), take: [true, true] },
        Cyc { rw: Some(wr(3, 0x1111_2222_3333_4444, 0x0f)), r: Some(4), take: [true, true] },
        Cyc { rw: None, r: Some(3), take: [true, true] },
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..170 {
        cycles.push(Cyc {
            rw: if rng.bit(65) {
                let addr = rng.range(16) as u32;
                Some(if rng.bit(50) {
                    wr(addr, rng.next(), rng.next() as u8)
                } else {
                    rd(addr)
                })
            } else {
                None
            },
            r: if rng.bit(65) { Some(rng.range(16) as u32) } else { None },
            take: [rng.bit(70), rng.bit(70)],
        });
    }
    let stim: Stim = cycles.iter().map(|c| {
        let mut m = BTreeMap::new();
        stim_put(&mut m, "req_rw", c.rw.is_some(),
            Some(c.rw.map(pack_banked_req).unwrap_or_else(|| "0".into())));
        stim_put(&mut m, "req_r", c.r.is_some(), Some(hx(c.r.unwrap_or(0) as u128)));
        for i in 0..2 {
            stim_put(&mut m, &format!("rsp_{i}"), true, None);
            stim_put(&mut m, &format!("rsp_take_{i}"), c.take[i], None);
        }
        m
    }).collect();
    let mut sim = Sim::new();
    let dut = sim.add(MacroRam1rw1rTwinCL::<16>::construct(0));
    let req_rw = ext(&mut sim, &dut, "req_rw", MacroRam1rw1rTwinCL::<16>::req_rw_ref());
    let req_r = ext(&mut sim, &dut, "req_r", MacroRam1rw1rTwinCL::<16>::req_r_ref());
    let rsp0 = ext(&mut sim, &dut, "rsp_0", MacroRam1rw1rTwinCL::<16>::rsp_ref(0));
    let rsp1 = ext(&mut sim, &dut, "rsp_1", MacroRam1rw1rTwinCL::<16>::rsp_ref(1));
    let take0 = ext(&mut sim, &dut, "rsp_take_0", MacroRam1rw1rTwinCL::<16>::rsp_take_ref(0));
    let take1 = ext(&mut sim, &dut, "rsp_take_1", MacroRam1rw1rTwinCL::<16>::rsp_take_ref(1));
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = new_obs();
        let mut parts = vec![
            req_rw.part(&obs, c.rw.is_some(), c.rw.unwrap_or(rd(0)), pack_bool),
            req_r.part(&obs, c.r.is_some(), RamReadReq { addr: c.r.unwrap_or(0) }, pack_bool),
            rsp0.part(&obs, true, (), pack_opt_u64),
            rsp1.part(&obs, true, (), pack_opt_u64),
            take0.part(&obs, c.take[0], (), pack_unit),
            take1.part(&obs, c.take[1], (), pack_unit),
        ];
        cl.push(tick(&mut sim, &mut parts, &obs));
    }
    check("macro_ram_1rw1r_twin", &src1("ram_banked.rs", stdlib_src!("ram_banked.rs")),
        &EmitConfig::new("MacroRam1rw1rTwinCL").const_param("DEPTH", 16)
            .config_value("impl_key", "0")
            .field_len("take_p", 2).field_len("rsp", 2).field_len("rsp_take", 2),
        &stim, &[], &cl, seed);
}

/// Cross-module pure call with the helper source NOT supplied
/// stays a named rejection (never a guess).
#[test]
fn cross_module_missing_source_named_rejection() {
    expect_reject(
        "BitmanipCpopStage without helpers.rs",
        &stage_src("bitmanip.rs", stdlib_src!("bitmanip.rs")),
        &EmitConfig::new("BitmanipCpopStage"),
        "crate::helpers::pure::pop_count",
    );
}
