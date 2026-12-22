//! SV equivalence corpus for the translated basic-library blocks
//! (library tranche 1-6): elastic registers, LiteX pipes/buffer/
//! delay, Amaranth SyncFIFO pair, counters, CRC processor, and
//! fixture components exercising the combinational helper pack
//! and the SECDED ECC pure helpers.
//!
//! Same contract as `tests/equivalence.rs` (directed prefix +
//! seeded randomized stimulus, per-cycle compare of callee
//! ready/ret, query-callee returns, and internal probes under
//! Verilator and Icarus; explicit SKIP when a tool is absent,
//! `RATCHET_SV_REQUIRE_TOOLS=1` makes absence a failure). The
//! harness code is deliberately duplicated in miniature here
//! rather than refactored out of `equivalence.rs`, so this corpus
//! can land without touching that file; the two harnesses must be
//! kept semantically identical (reset alignment, sampling point,
//! compare rule) if either changes.
//!
//! `BufferValidReadyCL` is a composition of two subcomponents:
//! hierarchy emission is P2, so it is covered by a named-error
//! assertion (`buffer_valid_ready_is_named_hierarchy_hole`), not
//! silently skipped. `BufferCL` and the CRC catalog types are
//! type aliases and emit through alias resolution.

use ratchet::{bind, Bits, Caller, CompHandle, Sim};
use ratchet_stdlib::counters::{
    CounterCL, CounterInputs, DeltaCounterCL, DeltaCounterInputs, WrapCounterCL, WrapCounterInputs,
};
use ratchet_stdlib::crc_ecc::{Crc16X25CL, Crc16XmodemCL, Crc32IsoHdlcCL, CrcInputs};
use ratchet_stdlib::elastic::{
    BufferCL, BufferValidReadyCL, DelayCL, FallThroughRegisterCL, PipeReadyCL, PipeValidCL,
    SpillRegisterCL, StreamRegisterCL,
};
use ratchet_stdlib::sync_fifo::{SyncFifoBufferedCL, SyncFifoCL};
use ratchet_sv::{emit, EmitConfig, Emitted, PortKind, SourceFile};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

#[allow(dead_code)]
mod helpers_fixture {
    include!("fixtures/corpus_helpers.rs");
}
#[allow(dead_code)]
mod ecc_fixture {
    include!("fixtures/corpus_ecc.rs");
}
use ecc_fixture::{EccInputs, EccOutputs, EccStage};
use helpers_fixture::{HelperInputs, HelperOutputs, HelpersStage};

const ELASTIC_SRC: &str = include_str!("../../ratchet-stdlib/src/elastic.rs");
const FIFO_SRC: &str = include_str!("../../ratchet-stdlib/src/sync_fifo.rs");
const COUNTERS_SRC: &str = include_str!("../../ratchet-stdlib/src/counters.rs");
const CRC_SRC: &str = include_str!("../../ratchet-stdlib/src/crc_ecc.rs");
const HELPERS_SRC: &str = include_str!("../../ratchet-stdlib/src/helpers.rs");
const HELPERS_FIX_SRC: &str = include_str!("fixtures/corpus_helpers.rs");
const ECC_FIX_SRC: &str = include_str!("fixtures/corpus_ecc.rs");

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

fn obs_put_hex(obs: &mut Obs, name: &str, v: &str) {
    obs.insert(name.to_string(), norm_hex(v));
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

fn stim_cycle(pairs: &[(&str, u128)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(k, v)| (k.to_string(), hx(*v))).collect()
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

// ------------------- elastic registers / pipes / delay -------------------

#[derive(Clone, Copy)]
struct QueueCycle {
    enq: bool,
    arg: u64,
    deq: bool,
    peek: bool,
}

fn queue_stimulus(seed: u64, random_cycles: usize) -> (Stim, Vec<QueueCycle>) {
    // Directed: enq+deq+peek on empty (bypass vs pipe), fill past
    // every capacity in this corpus (1/2/3), stall at full,
    // same-cycle drain+refill at full, drain to empty, peek empty.
    let directed: &[(bool, u64, bool, bool)] = &[
        (true, 10, true, true),
        (false, 0, true, true),
        (true, 11, false, true),
        (true, 12, false, false),
        (true, 13, false, true),
        (true, 14, false, false),
        (true, 15, false, true),
        (true, 16, false, false),
        (true, 17, true, true),
        (true, 18, true, true),
        (false, 0, true, true),
        (false, 0, true, true),
        (false, 0, true, true),
        (false, 0, true, true),
        (true, 19, true, false),
        (false, 0, false, true),
        (false, 0, true, true),
        (false, 0, true, true),
        (true, 20, false, true),
        (true, 21, true, true),
    ];
    let mut cycles: Vec<QueueCycle> = directed
        .iter()
        .map(|&(enq, arg, deq, peek)| QueueCycle {
            enq,
            arg,
            deq,
            peek,
        })
        .collect();
    let mut rng = Rng::new(seed);
    let mut next_arg = 1000u64;
    for _ in 0..random_cycles {
        let enq = rng.bit(60);
        let arg = next_arg;
        if enq {
            next_arg += 1;
        }
        cycles.push(QueueCycle {
            enq,
            arg,
            deq: rng.bit(50),
            peek: rng.bit(40),
        });
    }
    let stim = cycles
        .iter()
        .map(|c| {
            stim_cycle(&[
                ("enq_valid", c.enq as u128),
                ("enq_arg", c.arg as u128),
                ("deq_valid", c.deq as u128),
                ("peek_valid", c.peek as u128),
            ])
        })
        .collect();
    (stim, cycles)
}

/// enq/deq/peek component equivalence. `$extra` records internal
/// probes from the CL handle after each tick; `$probes` are the
/// matching SV hierarchical expressions.
macro_rules! elastic_equiv {
    ($test:ident, $comp:ty, $name:expr, $sources:expr, $cfg:expr, $seed:expr,
     $probes:expr, $extra:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let (stim, cycles) = queue_stimulus(seed, 170);
            let mut sim = Sim::new();
            let q = sim.add(<$comp>::construct());
            let mut enq = Caller::unbound();
            let mut deq = Caller::unbound();
            let mut peek = Caller::unbound();
            bind(&mut enq, &q, <$comp>::enq_ref());
            bind(&mut deq, &q, <$comp>::deq_ref());
            bind(&mut peek, &q, <$comp>::peek_ref());
            let enq_id = sim.declare_external(&enq);
            let deq_id = sim.declare_external(&deq);
            let peek_id = sim.declare_external(&peek);
            sim.elaborate().expect("elaborate");
            let extra: &dyn Fn(&CompHandle<$comp>, &mut Obs) = &$extra;
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o1 = obs.clone();
                let (ev, ea) = (c.enq, c.arg);
                let mut p_enq = || {
                    let mut o = o1.borrow_mut();
                    obs_put(&mut o, "enq_ready", enq.rdy() as u128);
                    if ev {
                        enq.try_call(ea);
                    }
                };
                let o2 = obs.clone();
                let dv = c.deq;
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
                let pv = c.peek;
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
                extra(&q, &mut o);
                cl.push(o);
            }
            let probes: Vec<Probe> = $probes;
            check($name, &$sources, &$cfg, &stim, &probes, &cl, seed);
        }
    };
}

fn slot_probes() -> Vec<Probe> {
    vec![
        ("out_valid_v".into(), "dut.out_valid_v".into(), 1),
        ("out_payload_v".into(), "dut.out_payload_v".into(), 64),
    ]
}

macro_rules! slot_extra {
    () => {
        |q: &CompHandle<_>, o: &mut Obs| {
            obs_put(o, "out_valid_v", q.borrow().out.valid() as u128);
            if q.borrow().out.valid() {
                obs_put(o, "out_payload_v", q.borrow().out.peek() as u128);
            }
        }
    };
}

elastic_equiv!(
    equiv_spill_register,
    SpillRegisterCL<u64>,
    "spill",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("SpillRegisterCL").type_param("T", "u64"),
    0xE1A5_0001,
    vec![
        ("a_valid_q".into(), "dut.a_valid_q".into(), 1),
        ("b_valid_q".into(), "dut.b_valid_q".into(), 1),
        ("a_data_q".into(), "dut.a_data_q".into(), 64),
        ("b_data_q".into(), "dut.b_data_q".into(), 64),
        ("in_req_valid_v".into(), "dut.in_req_valid_v".into(), 1),
        ("taken_valid_v".into(), "dut.taken_valid_v".into(), 1),
    ],
    |q: &CompHandle<SpillRegisterCL<u64>>, o: &mut Obs| {
        obs_put(o, "a_valid_q", q.borrow().a_valid as u128);
        obs_put(o, "b_valid_q", q.borrow().b_valid as u128);
        if q.borrow().a_valid {
            obs_put(o, "a_data_q", q.borrow().a_data.get() as u128);
        }
        if q.borrow().b_valid {
            obs_put(o, "b_data_q", q.borrow().b_data.get() as u128);
        }
        obs_put(o, "in_req_valid_v", q.borrow().in_req.valid() as u128);
        obs_put(o, "taken_valid_v", q.borrow().taken.valid() as u128);
    }
);

elastic_equiv!(
    equiv_stream_register,
    StreamRegisterCL<u64>,
    "stream",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("StreamRegisterCL").type_param("T", "u64"),
    0xE1A5_0002,
    slot_probes(),
    slot_extra!()
);

elastic_equiv!(
    equiv_fall_through_register,
    FallThroughRegisterCL<u64>,
    "fall_through",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("FallThroughRegisterCL").type_param("T", "u64"),
    0xE1A5_0003,
    slot_probes(),
    slot_extra!()
);

elastic_equiv!(
    equiv_pipe_valid,
    PipeValidCL<u64>,
    "pipe_valid",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("PipeValidCL").type_param("T", "u64"),
    0xE1A5_0004,
    slot_probes(),
    slot_extra!()
);

elastic_equiv!(
    equiv_pipe_ready,
    PipeReadyCL<u64>,
    "pipe_ready",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("PipeReadyCL").type_param("T", "u64"),
    0xE1A5_0005,
    slot_probes(),
    slot_extra!()
);

// BufferCL is a type alias for PipeValidCL; emission resolves the
// alias and defaults the module name to the alias.
elastic_equiv!(
    equiv_buffer_alias,
    BufferCL<u64>,
    "buffer",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("BufferCL").type_param("T", "u64"),
    0xE1A5_0006,
    slot_probes(),
    slot_extra!()
);

fn delay_probes(n: usize) -> Vec<Probe> {
    let mut probes = vec![
        ("push_req_valid_v".into(), "dut.push_req_valid_v".into(), 1),
        (
            "push_req_payload_v".into(),
            "dut.push_req_payload_v".into(),
            64,
        ),
        ("taken_valid_v".into(), "dut.taken_valid_v".into(), 1),
    ];
    for i in 0..n - 1 {
        // A single slot declares a scalar valid, not a vector.
        let valid_expr = if n - 1 == 1 {
            "dut.slots_valid_v".to_string()
        } else {
            format!("dut.slots_valid_v[{i}]")
        };
        probes.push((format!("slots{i}_valid_v"), valid_expr, 1));
        probes.push((
            format!("slots{i}_payload_v"),
            format!("dut.slots_payload_v[{}:{}]", 64 * i + 63, 64 * i),
            64,
        ));
    }
    probes
}

macro_rules! delay_extra {
    ($n:expr) => {
        |q: &CompHandle<DelayCL<u64, $n>>, o: &mut Obs| {
            obs_put(o, "push_req_valid_v", q.borrow().push_req.valid() as u128);
            if q.borrow().push_req.valid() {
                obs_put(o, "push_req_payload_v", q.borrow().push_req.peek() as u128);
            }
            obs_put(o, "taken_valid_v", q.borrow().taken.valid() as u128);
            for i in 0..$n - 1 {
                obs_put(
                    o,
                    &format!("slots{i}_valid_v"),
                    q.borrow().slots[i].valid() as u128,
                );
                if q.borrow().slots[i].valid() {
                    obs_put(
                        o,
                        &format!("slots{i}_payload_v"),
                        q.borrow().slots[i].peek() as u128,
                    );
                }
            }
        }
    };
}

elastic_equiv!(
    equiv_delay_n3,
    DelayCL<u64, 3>,
    "delay3",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("DelayCL")
        .type_param("T", "u64")
        .const_param("N", 3)
        .field_len("slots", 2),
    0xE1A5_0007,
    delay_probes(3),
    delay_extra!(3)
);

elastic_equiv!(
    equiv_delay_n2,
    DelayCL<u64, 2>,
    "delay2",
    src1("elastic.rs", ELASTIC_SRC),
    EmitConfig::new("DelayCL")
        .type_param("T", "u64")
        .const_param("N", 2)
        .field_len("slots", 1),
    0xE1A5_0008,
    delay_probes(2),
    delay_extra!(2)
);

/// BufferValidReadyCL composes PipeValid -> PipeReady through
/// subcomponent handles and forwarded caller fields. Hierarchy
/// emission is P2 (named hole in the ledger): the emitter must
/// reject it by name, never silently skip or flatten it.
#[test]
fn buffer_valid_ready_is_named_hierarchy_hole() {
    // The CL type is real and constructible through a Sim (its
    // contract is covered by the stdlib elastic tests); only SV
    // emission is out of P1 scope.
    let _ = std::mem::size_of::<BufferValidReadyCL<u64>>();
    let err = emit(
        &src1("elastic.rs", ELASTIC_SRC),
        &EmitConfig::new("BufferValidReadyCL").type_param("T", "u64"),
    )
    .expect_err("BufferValidReadyCL must not emit in P1");
    let msg = err.to_string();
    assert!(
        msg.contains("hierarchy") && msg.contains("P2"),
        "expected named hierarchy/P2 error, got: {msg}"
    );
    eprintln!("buffer_valid_ready: named error: {msg}");
}

// ------------------- SyncFIFO pair -------------------

/// enq/deq/peek plus the level/writable/readable query callees,
/// queried every cycle (cycle-start registered values, including
/// in cycles where enq/deq also fire).
macro_rules! fifo_equiv {
    ($test:ident, $comp:ty, $name:expr, $cfg:expr, $seed:expr,
     $probes:expr, $extra:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let (mut stim, cycles) = queue_stimulus(seed, 170);
            for cyc in &mut stim {
                cyc.insert("level_valid".into(), "1".into());
                cyc.insert("writable_valid".into(), "1".into());
                cyc.insert("readable_valid".into(), "1".into());
            }
            let mut sim = Sim::new();
            let q = sim.add(<$comp>::construct());
            let mut enq = Caller::unbound();
            let mut deq = Caller::unbound();
            let mut peek = Caller::unbound();
            let mut level = Caller::unbound();
            let mut writable = Caller::unbound();
            let mut readable = Caller::unbound();
            bind(&mut enq, &q, <$comp>::enq_ref());
            bind(&mut deq, &q, <$comp>::deq_ref());
            bind(&mut peek, &q, <$comp>::peek_ref());
            bind(&mut level, &q, <$comp>::level_ref());
            bind(&mut writable, &q, <$comp>::writable_ref());
            bind(&mut readable, &q, <$comp>::readable_ref());
            let enq_id = sim.declare_external(&enq);
            let deq_id = sim.declare_external(&deq);
            let peek_id = sim.declare_external(&peek);
            let level_id = sim.declare_external(&level);
            let writable_id = sim.declare_external(&writable);
            let readable_id = sim.declare_external(&readable);
            sim.elaborate().expect("elaborate");
            let extra: &dyn Fn(&CompHandle<$comp>, &mut Obs) = &$extra;
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o1 = obs.clone();
                let (ev, ea) = (c.enq, c.arg);
                let mut p_enq = || {
                    let mut o = o1.borrow_mut();
                    obs_put(&mut o, "enq_ready", enq.rdy() as u128);
                    if ev {
                        enq.try_call(ea);
                    }
                };
                let o2 = obs.clone();
                let dv = c.deq;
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
                let pv = c.peek;
                let mut p_peek = || {
                    let mut o = o3.borrow_mut();
                    obs_put(&mut o, "peek_ready", peek.rdy() as u128);
                    if pv {
                        if let Some(v) = peek.try_call(()) {
                            obs_put(&mut o, "peek_ret", v as u128);
                        }
                    }
                };
                let o4 = obs.clone();
                let mut p_level = || {
                    let mut o = o4.borrow_mut();
                    obs_put(&mut o, "level_ready", level.rdy() as u128);
                    if let Some(v) = level.try_call(()) {
                        obs_put(&mut o, "level_ret", v as u128);
                    }
                };
                let o5 = obs.clone();
                let mut p_writable = || {
                    let mut o = o5.borrow_mut();
                    obs_put(&mut o, "writable_ready", writable.rdy() as u128);
                    if let Some(v) = writable.try_call(()) {
                        obs_put(&mut o, "writable_ret", v as u128);
                    }
                };
                let o6 = obs.clone();
                let mut p_readable = || {
                    let mut o = o6.borrow_mut();
                    obs_put(&mut o, "readable_ready", readable.rdy() as u128);
                    if let Some(v) = readable.try_call(()) {
                        obs_put(&mut o, "readable_ret", v as u128);
                    }
                };
                sim.tick_parts(&mut [
                    (enq_id, &mut p_enq as &mut dyn FnMut()),
                    (deq_id, &mut p_deq as &mut dyn FnMut()),
                    (peek_id, &mut p_peek as &mut dyn FnMut()),
                    (level_id, &mut p_level as &mut dyn FnMut()),
                    (writable_id, &mut p_writable as &mut dyn FnMut()),
                    (readable_id, &mut p_readable as &mut dyn FnMut()),
                ]);
                let mut o = obs.borrow().clone();
                extra(&q, &mut o);
                cl.push(o);
            }
            let probes: Vec<Probe> = $probes;
            check(
                $name,
                &src1("sync_fifo.rs", FIFO_SRC),
                &$cfg,
                &stim,
                &probes,
                &cl,
                seed,
            );
        }
    };
}

fn fifo_probes(buffered: bool) -> Vec<Probe> {
    let mut probes = vec![
        ("head_q".into(), "dut.head_q".into(), 32),
        ("tail_q".into(), "dut.tail_q".into(), 32),
        ("push_req_valid_v".into(), "dut.push_req_valid_v".into(), 1),
        ("pop_req_valid_v".into(), "dut.pop_req_valid_v".into(), 1),
    ];
    if buffered {
        probes.push(("inner_level_q".into(), "dut.inner_level_q".into(), 32));
        probes.push(("out_valid_q".into(), "dut.out_valid_q".into(), 1));
        probes.push(("out_data_q".into(), "dut.out_data_q".into(), 64));
    } else {
        probes.push(("level_state_q".into(), "dut.level_state_q".into(), 32));
    }
    probes
}

// Non-power-of-two depth: head/tail wrap arithmetic at DEPTH=5.
fifo_equiv!(
    equiv_sync_fifo_d5,
    SyncFifoCL<u64, 5>,
    "sync_fifo5",
    EmitConfig::new("SyncFifoCL")
        .type_param("T", "u64")
        .const_param("DEPTH", 5),
    0xF1F0_0001,
    fifo_probes(false),
    |q: &CompHandle<SyncFifoCL<u64, 5>>, o: &mut Obs| {
        obs_put(o, "head_q", q.borrow().head as u128);
        obs_put(o, "tail_q", q.borrow().tail as u128);
        obs_put(o, "level_state_q", q.borrow().level_state as u128);
        obs_put(o, "push_req_valid_v", q.borrow().push_req.valid() as u128);
        obs_put(o, "pop_req_valid_v", q.borrow().pop_req.valid() as u128);
    }
);

fifo_equiv!(
    equiv_sync_fifo_d1,
    SyncFifoCL<u64, 1>,
    "sync_fifo1",
    EmitConfig::new("SyncFifoCL")
        .type_param("T", "u64")
        .const_param("DEPTH", 1),
    0xF1F0_0002,
    fifo_probes(false),
    |q: &CompHandle<SyncFifoCL<u64, 1>>, o: &mut Obs| {
        obs_put(o, "head_q", q.borrow().head as u128);
        obs_put(o, "tail_q", q.borrow().tail as u128);
        obs_put(o, "level_state_q", q.borrow().level_state as u128);
        obs_put(o, "push_req_valid_v", q.borrow().push_req.valid() as u128);
        obs_put(o, "pop_req_valid_v", q.borrow().pop_req.valid() as u128);
    }
);

// Degenerate DEPTH=0: never writable/readable, level 0. The
// zero-length Poison array must elaborate (never-taken guarded
// selects) rather than panic the emitter.
fifo_equiv!(
    equiv_sync_fifo_d0,
    SyncFifoCL<u64, 0>,
    "sync_fifo0",
    EmitConfig::new("SyncFifoCL")
        .type_param("T", "u64")
        .const_param("DEPTH", 0),
    0xF1F0_0003,
    fifo_probes(false),
    |q: &CompHandle<SyncFifoCL<u64, 0>>, o: &mut Obs| {
        obs_put(o, "head_q", q.borrow().head as u128);
        obs_put(o, "tail_q", q.borrow().tail as u128);
        obs_put(o, "level_state_q", q.borrow().level_state as u128);
        obs_put(o, "push_req_valid_v", q.borrow().push_req.valid() as u128);
        obs_put(o, "pop_req_valid_v", q.borrow().pop_req.valid() as u128);
    }
);

macro_rules! buffered_extra {
    ($depth:expr) => {
        |q: &CompHandle<SyncFifoBufferedCL<u64, $depth>>, o: &mut Obs| {
            obs_put(o, "head_q", q.borrow().head as u128);
            obs_put(o, "tail_q", q.borrow().tail as u128);
            obs_put(o, "inner_level_q", q.borrow().inner_level as u128);
            obs_put(o, "out_valid_q", q.borrow().out_valid as u128);
            if q.borrow().out_valid {
                obs_put(o, "out_data_q", q.borrow().out_data.get() as u128);
            }
            obs_put(o, "push_req_valid_v", q.borrow().push_req.valid() as u128);
            obs_put(o, "pop_req_valid_v", q.borrow().pop_req.valid() as u128);
        }
    };
}

// Inner depth 3 (DEPTH-1): prefetch/output-register timing and
// inner-occupancy-only writable.
fifo_equiv!(
    equiv_sync_fifo_buffered_d4,
    SyncFifoBufferedCL<u64, 4>,
    "sync_fifo_buf4",
    EmitConfig::new("SyncFifoBufferedCL")
        .type_param("T", "u64")
        .const_param("DEPTH", 4),
    0xF1F0_0004,
    fifo_probes(true),
    buffered_extra!(4)
);

// Upstream DEPTH=1 single-register special case.
fifo_equiv!(
    equiv_sync_fifo_buffered_d1,
    SyncFifoBufferedCL<u64, 1>,
    "sync_fifo_buf1",
    EmitConfig::new("SyncFifoBufferedCL")
        .type_param("T", "u64")
        .const_param("DEPTH", 1),
    0xF1F0_0005,
    fifo_probes(true),
    buffered_extra!(1)
);

fifo_equiv!(
    equiv_sync_fifo_buffered_d0,
    SyncFifoBufferedCL<u64, 0>,
    "sync_fifo_buf0",
    EmitConfig::new("SyncFifoBufferedCL")
        .type_param("T", "u64")
        .const_param("DEPTH", 0),
    0xF1F0_0006,
    fifo_probes(true),
    buffered_extra!(0)
);

// ------------------- counters -------------------

fn delta_stimulus(seed: u64, random_cycles: usize) -> Vec<Option<DeltaCounterInputs<4>>> {
    let mk = |clr, en, load, down, delta, d| {
        Some(DeltaCounterInputs {
            clr,
            en,
            load,
            down,
            delta: Bits::<4>::from_u64(delta),
            d: Bits::<4>::from_u64(d),
        })
    };
    // Directed: up-crossing, down-crossing, load near wrap, wrap,
    // delta=0, clear>load>enable priority, hold, no-step cycle.
    let mut stim = vec![
        mk(false, true, false, false, 3, 0),
        mk(false, true, false, false, 3, 0),
        mk(false, true, false, false, 12, 0),
        mk(false, true, false, true, 5, 0),
        mk(false, false, true, false, 0, 14),
        mk(false, true, false, false, 1, 0),
        mk(false, true, false, false, 1, 0),
        mk(false, true, false, false, 0, 0),
        mk(true, true, true, false, 7, 9),
        mk(false, true, true, true, 7, 2),
        mk(false, true, false, true, 3, 0),
        mk(false, false, false, false, 15, 15),
        None,
        mk(false, true, false, true, 15, 0),
        mk(false, true, false, false, 15, 0),
        mk(true, false, false, false, 0, 0),
        mk(false, true, false, true, 1, 0),
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        if rng.bit(10) {
            stim.push(None);
        } else {
            stim.push(mk(
                rng.bit(6),
                rng.bit(75),
                rng.bit(12),
                rng.bit(40),
                rng.range(16),
                rng.range(16),
            ));
        }
    }
    stim
}

fn counter_stimulus(seed: u64, random_cycles: usize) -> Vec<Option<CounterInputs<4>>> {
    let mk = |clr, en, load, down, d| {
        Some(CounterInputs {
            clr,
            en,
            load,
            down,
            d: Bits::<4>::from_u64(d),
        })
    };
    let mut stim = vec![
        mk(false, false, true, false, 14),
        mk(false, true, false, false, 0),
        mk(false, true, false, false, 0),
        mk(false, true, false, false, 0),
        mk(false, true, false, true, 0),
        mk(true, true, true, false, 9),
        mk(false, true, false, true, 0),
        mk(false, false, false, false, 0),
        None,
        mk(false, false, true, false, 0),
        mk(false, true, false, true, 0),
        mk(false, true, false, false, 0),
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        if rng.bit(10) {
            stim.push(None);
        } else {
            stim.push(mk(
                rng.bit(6),
                rng.bit(75),
                rng.bit(12),
                rng.bit(40),
                rng.range(16),
            ));
        }
    }
    stim
}

fn pack_delta(inp: &DeltaCounterInputs<4>) -> u128 {
    ((inp.clr as u128) << 11)
        | ((inp.en as u128) << 10)
        | ((inp.load as u128) << 9)
        | ((inp.down as u128) << 8)
        | ((inp.delta.to_u64() as u128) << 4)
        | (inp.d.to_u64() as u128)
}

fn pack_counter(inp: &CounterInputs<4>) -> u128 {
    ((inp.clr as u128) << 7)
        | ((inp.en as u128) << 6)
        | ((inp.load as u128) << 5)
        | ((inp.down as u128) << 4)
        | (inp.d.to_u64() as u128)
}

/// Delta/Counter share step/q/overflow callees and q/ext/sticky
/// state; only the input struct (and its packing) differs.
macro_rules! counter_equiv {
    ($test:ident, $comp:ty, $inp:ty, $name:expr, $cfg:expr, $seed:expr,
     $stimulus:expr, $pack:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let cycles: Vec<Option<$inp>> = $stimulus;
            let pack: &dyn Fn(&$inp) -> u128 = &$pack;
            let stim: Stim = cycles
                .iter()
                .map(|c| match c {
                    Some(inp) => stim_cycle(&[
                        ("step_valid", 1),
                        ("step_arg", pack(inp)),
                        ("q_valid", 1),
                        ("overflow_valid", 1),
                    ]),
                    None => stim_cycle(&[("q_valid", 1), ("overflow_valid", 1)]),
                })
                .collect();
            let mut sim = Sim::new();
            let q = sim.add(<$comp>::construct());
            let mut step = Caller::unbound();
            let mut q_caller = Caller::unbound();
            let mut overflow = Caller::unbound();
            bind(&mut step, &q, <$comp>::step_ref());
            bind(&mut q_caller, &q, <$comp>::q_ref());
            bind(&mut overflow, &q, <$comp>::overflow_ref());
            let step_id = sim.declare_external(&step);
            let q_id = sim.declare_external(&q_caller);
            let overflow_id = sim.declare_external(&overflow);
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o1 = obs.clone();
                let inp = *c;
                let mut p_step = || {
                    let mut o = o1.borrow_mut();
                    obs_put(&mut o, "step_ready", step.rdy() as u128);
                    if let Some(inp) = inp {
                        step.try_call(inp);
                    }
                };
                let o2 = obs.clone();
                let mut p_q = || {
                    let mut o = o2.borrow_mut();
                    obs_put(&mut o, "q_ready", q_caller.rdy() as u128);
                    if let Some(v) = q_caller.try_call(()) {
                        obs_put(&mut o, "q_ret", v.to_u64() as u128);
                    }
                };
                let o3 = obs.clone();
                let mut p_overflow = || {
                    let mut o = o3.borrow_mut();
                    obs_put(&mut o, "overflow_ready", overflow.rdy() as u128);
                    if let Some(v) = overflow.try_call(()) {
                        obs_put(&mut o, "overflow_ret", v as u128);
                    }
                };
                sim.tick_parts(&mut [
                    (step_id, &mut p_step as &mut dyn FnMut()),
                    (q_id, &mut p_q as &mut dyn FnMut()),
                    (overflow_id, &mut p_overflow as &mut dyn FnMut()),
                ]);
                let mut o = obs.borrow().clone();
                obs_put(&mut o, "q_q", q.borrow().q.to_u64() as u128);
                obs_put(&mut o, "ext_q", q.borrow().ext as u128);
                obs_put(&mut o, "sticky_q", q.borrow().sticky as u128);
                obs_put(&mut o, "req_valid_v", q.borrow().req.valid() as u128);
                cl.push(o);
            }
            let probes = vec![
                ("q_q".into(), "dut.q_q".into(), 4),
                ("ext_q".into(), "dut.ext_q".into(), 1),
                ("sticky_q".into(), "dut.sticky_q".into(), 1),
                ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
            ];
            check(
                $name,
                &src1("counters.rs", COUNTERS_SRC),
                &$cfg,
                &stim,
                &probes,
                &cl,
                seed,
            );
        }
    };
}

counter_equiv!(
    equiv_delta_counter_sticky,
    DeltaCounterCL<4, true>,
    DeltaCounterInputs<4>,
    "delta_counter_sticky",
    EmitConfig::new("DeltaCounterCL")
        .const_param("W", 4)
        .const_param("STICKY", 1),
    0xC047_0001,
    delta_stimulus(0xC047_0001, 170),
    pack_delta
);

counter_equiv!(
    equiv_delta_counter_transient,
    DeltaCounterCL<4, false>,
    DeltaCounterInputs<4>,
    "delta_counter_transient",
    EmitConfig::new("DeltaCounterCL")
        .const_param("W", 4)
        .const_param("STICKY", 0),
    0xC047_0002,
    delta_stimulus(0xC047_0002, 170),
    pack_delta
);

counter_equiv!(
    equiv_counter,
    CounterCL<4, false>,
    CounterInputs<4>,
    "counter",
    EmitConfig::new("CounterCL")
        .const_param("W", 4)
        .const_param("STICKY", 0),
    0xC047_0003,
    counter_stimulus(0xC047_0003, 170),
    pack_counter
);

fn wrap_stimulus(seed: u64, random_cycles: usize) -> Vec<Option<WrapCounterInputs>> {
    let mk = |enable, reset| Some(WrapCounterInputs { enable, reset });
    // Directed: count through wrap repeatedly, reset beats
    // enable, hold, no-step cycle.
    let mut stim = vec![
        mk(true, false),
        mk(true, false),
        mk(true, false),
        mk(true, false),
        mk(true, false),
        mk(true, false),
        mk(true, true),
        mk(true, false),
        mk(false, false),
        None,
        mk(false, true),
        mk(true, false),
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        if rng.bit(10) {
            stim.push(None);
        } else {
            stim.push(mk(rng.bit(75), rng.bit(8)));
        }
    }
    stim
}

fn wrap_equiv<const N: usize>(name: &str, seed: u64) {
    let cycles = wrap_stimulus(seed, 170);
    let stim: Stim = cycles
        .iter()
        .map(|c| match c {
            Some(inp) => stim_cycle(&[
                ("step_valid", 1),
                (
                    "step_arg",
                    ((inp.enable as u128) << 1) | (inp.reset as u128),
                ),
                ("value_valid", 1),
            ]),
            None => stim_cycle(&[("value_valid", 1)]),
        })
        .collect();
    let mut sim = Sim::new();
    let q = sim.add(WrapCounterCL::<N>::construct());
    let mut step = Caller::unbound();
    let mut value = Caller::unbound();
    bind(&mut step, &q, WrapCounterCL::<N>::step_ref());
    bind(&mut value, &q, WrapCounterCL::<N>::value_ref());
    let step_id = sim.declare_external(&step);
    let value_id = sim.declare_external(&value);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for c in &cycles {
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let inp = *c;
        let mut p_step = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "step_ready", step.rdy() as u128);
            if let Some(inp) = inp {
                if let Some(wrap) = step.try_call(inp) {
                    obs_put(&mut o, "step_ret", wrap as u128);
                }
            }
        };
        let o2 = obs.clone();
        let mut p_value = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "value_ready", value.rdy() as u128);
            if let Some(v) = value.try_call(()) {
                obs_put(&mut o, "value_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [
            (step_id, &mut p_step as &mut dyn FnMut()),
            (value_id, &mut p_value as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "value_q", q.borrow().value as u128);
        obs_put(&mut o, "req_valid_v", q.borrow().req.valid() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("value_q".into(), "dut.value_q".into(), 32),
        ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
    ];
    check(
        name,
        &src1("counters.rs", COUNTERS_SRC),
        &EmitConfig::new("WrapCounterCL").const_param("N", N as i64),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

#[test]
fn equiv_wrap_counter_n5() {
    wrap_equiv::<5>("wrap_counter5", 0xC047_0004);
}

// Length-1 counter: constant 0, step always reports wrap when
// enabled and not reset.
#[test]
fn equiv_wrap_counter_n1() {
    wrap_equiv::<1>("wrap_counter1", 0xC047_0005);
}

// ------------------- CRC processor -------------------

fn crc_stimulus(seed: u64, random_cycles: usize) -> Vec<Option<CrcInputs>> {
    let mk = |start, valid, data| Some(CrcInputs { start, valid, data });
    // Directed: reveng check string from a start, hold, start
    // alone (re-init), start+valid, idle no-step cycle.
    let mut stim: Vec<Option<CrcInputs>> = Vec::new();
    for (i, b) in b"123456789".iter().enumerate() {
        stim.push(mk(i == 0, true, *b));
    }
    stim.push(mk(false, false, 0));
    stim.push(mk(true, false, 0));
    stim.push(mk(false, true, 0xa5));
    stim.push(None);
    stim.push(mk(true, true, 0x00));
    stim.push(mk(false, true, 0xff));
    stim.push(mk(false, true, 0x5a));
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        if rng.bit(10) {
            stim.push(None);
        } else {
            stim.push(mk(rng.bit(8), rng.bit(85), rng.range(256) as u8));
        }
    }
    stim
}

/// Catalog alias types: emission resolves the alias to
/// CrcProcessorCL with the catalog const generics.
macro_rules! crc_equiv {
    ($test:ident, $comp:ty, $name:expr, $alias:expr, $seed:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let cycles = crc_stimulus(seed, 170);
            let stim: Stim = cycles
                .iter()
                .map(|c| match c {
                    Some(inp) => stim_cycle(&[
                        ("step_valid", 1),
                        (
                            "step_arg",
                            ((inp.start as u128) << 9)
                                | ((inp.valid as u128) << 8)
                                | (inp.data as u128),
                        ),
                        ("crc_valid", 1),
                        ("match_detected_valid", 1),
                    ]),
                    None => stim_cycle(&[("crc_valid", 1), ("match_detected_valid", 1)]),
                })
                .collect();
            let mut sim = Sim::new();
            let q = sim.add(<$comp>::construct());
            let mut step = Caller::unbound();
            let mut crc = Caller::unbound();
            let mut matched = Caller::unbound();
            bind(&mut step, &q, <$comp>::step_ref());
            bind(&mut crc, &q, <$comp>::crc_ref());
            bind(&mut matched, &q, <$comp>::match_detected_ref());
            let step_id = sim.declare_external(&step);
            let crc_id = sim.declare_external(&crc);
            let matched_id = sim.declare_external(&matched);
            sim.elaborate().expect("elaborate");
            let mut cl = Vec::new();
            for c in &cycles {
                let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
                let o1 = obs.clone();
                let inp = *c;
                let mut p_step = || {
                    let mut o = o1.borrow_mut();
                    obs_put(&mut o, "step_ready", step.rdy() as u128);
                    if let Some(inp) = inp {
                        step.try_call(inp);
                    }
                };
                let o2 = obs.clone();
                let mut p_crc = || {
                    let mut o = o2.borrow_mut();
                    obs_put(&mut o, "crc_ready", crc.rdy() as u128);
                    if let Some(v) = crc.try_call(()) {
                        obs_put(&mut o, "crc_ret", v.to_u64() as u128);
                    }
                };
                let o3 = obs.clone();
                let mut p_matched = || {
                    let mut o = o3.borrow_mut();
                    obs_put(&mut o, "match_detected_ready", matched.rdy() as u128);
                    if let Some(v) = matched.try_call(()) {
                        obs_put(&mut o, "match_detected_ret", v as u128);
                    }
                };
                sim.tick_parts(&mut [
                    (step_id, &mut p_step as &mut dyn FnMut()),
                    (crc_id, &mut p_crc as &mut dyn FnMut()),
                    (matched_id, &mut p_matched as &mut dyn FnMut()),
                ]);
                let mut o = obs.borrow().clone();
                obs_put(&mut o, "reg_q", q.borrow().reg as u128);
                obs_put(&mut o, "req_valid_v", q.borrow().req.valid() as u128);
                cl.push(o);
            }
            let probes = vec![
                ("reg_q".into(), "dut.reg_q".into(), 32),
                ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
            ];
            let emitted = check(
                $name,
                &src1("crc_ecc.rs", CRC_SRC),
                &EmitConfig::new($alias),
                &stim,
                &probes,
                &cl,
                seed,
            );
            assert_eq!(emitted.module_name, $alias);
            assert!(
                emitted.shapes.contains("component-alias"),
                "{}: expected component-alias shape",
                $name
            );
        }
    };
}

crc_equiv!(
    equiv_crc32_iso_hdlc,
    Crc32IsoHdlcCL,
    "crc32_iso",
    "Crc32IsoHdlcCL",
    0xC2C0_0001
);

crc_equiv!(
    equiv_crc16_x25,
    Crc16X25CL,
    "crc16_x25",
    "Crc16X25CL",
    0xC2C0_0002
);

crc_equiv!(
    equiv_crc16_xmodem,
    Crc16XmodemCL,
    "crc16_xmodem",
    "Crc16XmodemCL",
    0xC2C0_0003
);

// ------------------- helpers fixture -------------------

fn pack_helper_input(inp: &HelperInputs) -> String {
    let mut parts: Vec<(u128, u32)> = vec![
        (inp.sel.to_u64() as u128, 6),
        (inp.data.to_u64() as u128, 8),
        (inp.idx as u128, 32),
    ];
    // Arrays pack element 0 at the LSB end: MSB element first.
    for i in (0..6).rev() {
        parts.push((inp.flags[i] as u128, 1));
    }
    for i in (0..6).rev() {
        parts.push((inp.words[i].to_u64() as u128, 8));
    }
    for i in (0..6).rev() {
        parts.push((inp.vals[i] as u128, 64));
    }
    pack_hex(&parts)
}

fn pack_helper_output(out: &HelperOutputs) -> String {
    pack_hex(&[
        (out.pop as u128, 32),
        (out.pop_bools as u128, 32),
        (out.at_least as u128, 1),
        (out.greater as u128, 1),
        (out.equal as u128, 1),
        (out.prio as u128, 32),
        (out.prio_valid_idx as u128, 32),
        (out.prio_valid_any as u128, 1),
        (out.prio_oh.to_u64() as u128, 6),
        (out.oh_uint as u128, 32),
        (out.uint_oh.to_u64() as u128, 6),
        (out.onehot as u128, 1),
        (out.onehot0 as u128, 1),
        (out.mux_bits.to_u64() as u128, 8),
        (out.mux as u128, 64),
        (out.prio_mux as u128, 64),
        (out.prio_mux_or as u128, 64),
    ])
}

fn helper_stimulus(seed: u64, random_cycles: usize) -> Vec<HelperInputs> {
    let mk = |sel: u64, data: u64, idx: u32, flags: u64, base: u64| HelperInputs {
        sel: Bits::<6>::from_u64(sel),
        data: Bits::<8>::from_u64(data),
        idx,
        flags: [
            flags & 1 != 0,
            flags & 2 != 0,
            flags & 4 != 0,
            flags & 8 != 0,
            flags & 16 != 0,
            flags & 32 != 0,
        ],
        words: [
            Bits::<8>::from_u64(base),
            Bits::<8>::from_u64(base + 0x11),
            Bits::<8>::from_u64(base + 0x22),
            Bits::<8>::from_u64(base + 0x33),
            Bits::<8>::from_u64(base + 0x44),
            Bits::<8>::from_u64(base + 0x55),
        ],
        vals: [
            base * 100 + 1,
            base * 100 + 2,
            base * 100 + 3,
            base * 100 + 4,
            base * 100 + 5,
            base * 100 + 6,
        ],
    };
    // Directed: zero-hot, each one-hot region, multi-hot, all-hot;
    // data popcounts 0/1/2/7/8; idx hitting every threshold
    // special case and uint_to_oh truncation (>= N after mask).
    let mut stim = vec![
        mk(0, 0, 0, 0, 0x10),
        mk(1, 1, 1, 1, 0x20),
        mk(0b10_0000, 0xff, 2, 0b10_0000, 0x30),
        mk(0b10_1010, 0b1010_1010, 7, 0b10_1010, 0x40),
        mk(0b11_1111, 0x7f, 8, 0b11_1111, 0x50),
        mk(0b00_0110, 0x03, 9, 0b00_0110, 0x60),
        mk(0b01_0000, 0x80, 10, 0, 0x70),
        mk(0b00_0001, 0xfe, 6, 0b01_0101, 0x80),
        mk(0, 0xff, 5, 0b11_1111, 0x90),
        mk(0b11_1111, 0, 3, 0, 0xa0),
        mk(0b00_1000, 0x0f, 4, 0b00_1000, 0xb0),
        mk(0b10_0001, 0xf0, 15, 0b10_0001, 0xc0),
    ];
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        let mut inp = mk(
            rng.range(64),
            rng.range(256),
            rng.range(32) as u32,
            rng.range(64),
            rng.range(256),
        );
        for v in &mut inp.vals {
            *v = rng.next();
        }
        for w in &mut inp.words {
            *w = Bits::<8>::from_u64(rng.range(256));
        }
        stim.push(inp);
    }
    stim
}

#[test]
fn equiv_helpers_fixture() {
    let seed = 0xAE17_0001u64;
    let cycles = helper_stimulus(seed, 160);
    let stim: Stim = cycles
        .iter()
        .map(|inp| {
            let mut cyc = BTreeMap::new();
            cyc.insert("compute_valid".into(), "1".into());
            cyc.insert("compute_arg".into(), pack_helper_input(inp));
            cyc.insert("acc_valid".into(), "1".into());
            cyc
        })
        .collect();
    let mut sim = Sim::new();
    let q = sim.add(HelpersStage::construct());
    let mut compute = Caller::unbound();
    let mut acc = Caller::unbound();
    bind(&mut compute, &q, HelpersStage::compute_ref());
    bind(&mut acc, &q, HelpersStage::acc_ref());
    let compute_id = sim.declare_external(&compute);
    let acc_id = sim.declare_external(&acc);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for inp in &cycles {
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let inp = *inp;
        let mut p_compute = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "compute_ready", compute.rdy() as u128);
            if let Some(v) = compute.try_call(inp) {
                obs_put_hex(&mut o, "compute_ret", &pack_helper_output(&v));
            }
        };
        let o2 = obs.clone();
        let mut p_acc = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "acc_ready", acc.rdy() as u128);
            if let Some(v) = acc.try_call(()) {
                obs_put(&mut o, "acc_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [
            (compute_id, &mut p_compute as &mut dyn FnMut()),
            (acc_id, &mut p_acc as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "acc_q", q.borrow().acc as u128);
        obs_put(&mut o, "req_valid_v", q.borrow().req.valid() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("acc_q".into(), "dut.acc_q".into(), 64),
        ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
    ];
    let emitted = check(
        "helpers",
        &src2(
            ("helpers.rs", HELPERS_SRC),
            ("corpus_helpers.rs", HELPERS_FIX_SRC),
        ),
        &EmitConfig::new("HelpersStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    for shape in ["pure-helper-inline", "bits-get", "bits-set", "while-unroll"] {
        assert!(
            emitted.shapes.contains(shape),
            "helpers: expected shape {shape}, got {:?}",
            emitted.shapes
        );
    }
}

// ------------------- ECC fixture -------------------

fn pack_ecc_input(inp: &EccInputs) -> String {
    pack_hex(&[
        (inp.data.to_u64() as u128, 8),
        (inp.cw_mask.to_u64() as u128, 12),
        (inp.parity_flip as u128, 1),
        (inp.data2.to_u64() as u128, 16),
        (inp.cw_mask2.to_u64() as u128, 21),
        (inp.parity_flip2 as u128, 1),
    ])
}

fn pack_ecc_output(out: &EccOutputs) -> String {
    pack_hex(&[
        (out.enc_parity as u128, 1),
        (out.enc_code.to_u64() as u128, 12),
        (out.dec_data.to_u64() as u128, 8),
        (out.syndrome.to_u64() as u128, 4),
        (out.single_error as u128, 1),
        (out.parity_error as u128, 1),
        (out.double_error as u128, 1),
        (out.enc2_parity as u128, 1),
        (out.enc2_code.to_u64() as u128, 21),
        (out.dec2_data.to_u64() as u128, 16),
        (out.syndrome2.to_u64() as u128, 5),
        (out.single2_error as u128, 1),
        (out.parity2_error as u128, 1),
        (out.double2_error as u128, 1),
    ])
}

fn ecc_stimulus(seed: u64, random_cycles: usize) -> Vec<EccInputs> {
    let mk = |data: u64, cw_mask: u64, parity_flip: bool, data2: u64, cw_mask2: u64, pf2: bool| {
        EccInputs {
            data: Bits::<8>::from_u64(data),
            cw_mask: Bits::<12>::from_u64(cw_mask),
            parity_flip,
            data2: Bits::<16>::from_u64(data2),
            cw_mask2: Bits::<21>::from_u64(cw_mask2),
            parity_flip2: pf2,
        }
    };
    // Directed: clean, every single-bit flip at DW=8 (12 codeword
    // positions + overall parity), double flips including
    // syndrome-past-codeword cases, a triple flip; DW=16 flips
    // rotate through positions in parallel.
    let mut stim = vec![
        mk(0, 0, false, 0, 0, false),
        mk(0xff, 0, false, 0xffff, 0, false),
    ];
    for pos in 0..13u64 {
        let (mask, pf) = if pos < 12 {
            (1u64 << pos, false)
        } else {
            (0, true)
        };
        let pos2 = pos % 21;
        stim.push(mk(
            0xa5 ^ (pos * 0x11),
            mask,
            pf,
            0x5a5a ^ (pos * 0x111),
            1u64 << pos2,
            pos == 12,
        ));
    }
    for (a, b) in [(0u64, 1u64), (0, 11), (3, 7), (10, 11), (5, 12), (0, 12)] {
        let mut mask = 0u64;
        let mut pf = false;
        for pos in [a, b] {
            if pos < 12 {
                mask |= 1u64 << pos;
            } else {
                pf = true;
            }
        }
        stim.push(mk(
            0x3c,
            mask,
            pf,
            0xc33c,
            (1u64 << a) | (1u64 << (b + 8)),
            pf,
        ));
    }
    stim.push(mk(
        0x96,
        0b101,
        true,
        0x6996,
        0b1_0000_0000_0000_0000_0101,
        true,
    ));
    let mut rng = Rng::new(seed);
    for _ in 0..random_cycles {
        // Sparse flips: 0-3 positions at each width, so the
        // single/parity/double flag space is densely covered;
        // occasional arbitrary mask for the correction rule.
        let flips = |rng: &mut Rng, width: u64| -> (u64, bool) {
            if rng.bit(8) {
                return (rng.next() & ((1u64 << width) - 1), rng.bit(50));
            }
            let mut mask = 0u64;
            let mut pf = false;
            for _ in 0..rng.range(4) {
                let pos = rng.range(width + 1);
                if pos < width {
                    mask |= 1u64 << pos;
                } else {
                    pf = !pf;
                }
            }
            (mask, pf)
        };
        let (mask, pf) = flips(&mut rng, 12);
        let (mask2, pf2) = flips(&mut rng, 21);
        stim.push(mk(rng.range(256), mask, pf, rng.range(65536), mask2, pf2));
    }
    stim
}

#[test]
fn equiv_ecc_fixture() {
    let seed = 0xECC0_0001u64;
    let cycles = ecc_stimulus(seed, 160);
    let stim: Stim = cycles
        .iter()
        .map(|inp| {
            let mut cyc = BTreeMap::new();
            cyc.insert("compute_valid".into(), "1".into());
            cyc.insert("compute_arg".into(), pack_ecc_input(inp));
            cyc.insert("acc_valid".into(), "1".into());
            cyc
        })
        .collect();
    let mut sim = Sim::new();
    let q = sim.add(EccStage::construct());
    let mut compute = Caller::unbound();
    let mut acc = Caller::unbound();
    bind(&mut compute, &q, EccStage::compute_ref());
    bind(&mut acc, &q, EccStage::acc_ref());
    let compute_id = sim.declare_external(&compute);
    let acc_id = sim.declare_external(&acc);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for inp in &cycles {
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o1 = obs.clone();
        let inp = *inp;
        let mut p_compute = || {
            let mut o = o1.borrow_mut();
            obs_put(&mut o, "compute_ready", compute.rdy() as u128);
            if let Some(v) = compute.try_call(inp) {
                obs_put_hex(&mut o, "compute_ret", &pack_ecc_output(&v));
            }
        };
        let o2 = obs.clone();
        let mut p_acc = || {
            let mut o = o2.borrow_mut();
            obs_put(&mut o, "acc_ready", acc.rdy() as u128);
            if let Some(v) = acc.try_call(()) {
                obs_put(&mut o, "acc_ret", v as u128);
            }
        };
        sim.tick_parts(&mut [
            (compute_id, &mut p_compute as &mut dyn FnMut()),
            (acc_id, &mut p_acc as &mut dyn FnMut()),
        ]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "acc_q", q.borrow().acc as u128);
        obs_put(&mut o, "req_valid_v", q.borrow().req.valid() as u128);
        cl.push(o);
    }
    let probes = vec![
        ("acc_q".into(), "dut.acc_q".into(), 64),
        ("req_valid_v".into(), "dut.req_valid_v".into(), 1),
    ];
    let emitted = check(
        "ecc",
        &src2(("crc_ecc.rs", CRC_SRC), ("corpus_ecc.rs", ECC_FIX_SRC)),
        &EmitConfig::new("EccStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
    for shape in ["pure-helper-inline", "bits-get", "bits-set", "while-unroll"] {
        assert!(
            emitted.shapes.contains(shape),
            "ecc: expected shape {shape}, got {:?}",
            emitted.shapes
        );
    }
}

// ------------------- emission-only shape census -------------------

/// Every tranche block emits (except the named hierarchy hole
/// above); print the shape union so the ledger can be kept honest.
#[test]
fn tranche_emission_and_shapes() {
    let cases: Vec<(&str, Vec<SourceFile>, EmitConfig)> = vec![
        (
            "SpillRegisterCL",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("SpillRegisterCL").type_param("T", "u64"),
        ),
        (
            "StreamRegisterCL",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("StreamRegisterCL").type_param("T", "u64"),
        ),
        (
            "FallThroughRegisterCL",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("FallThroughRegisterCL").type_param("T", "u64"),
        ),
        (
            "PipeValidCL",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("PipeValidCL").type_param("T", "u64"),
        ),
        (
            "PipeReadyCL",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("PipeReadyCL").type_param("T", "u64"),
        ),
        (
            "BufferCL",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("BufferCL").type_param("T", "u64"),
        ),
        (
            "DelayCL<3>",
            src1("elastic.rs", ELASTIC_SRC),
            EmitConfig::new("DelayCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("slots", 2),
        ),
        (
            "SyncFifoCL<5>",
            src1("sync_fifo.rs", FIFO_SRC),
            EmitConfig::new("SyncFifoCL")
                .type_param("T", "u64")
                .const_param("DEPTH", 5),
        ),
        (
            "SyncFifoCL<0>",
            src1("sync_fifo.rs", FIFO_SRC),
            EmitConfig::new("SyncFifoCL")
                .type_param("T", "u64")
                .const_param("DEPTH", 0),
        ),
        (
            "SyncFifoBufferedCL<4>",
            src1("sync_fifo.rs", FIFO_SRC),
            EmitConfig::new("SyncFifoBufferedCL")
                .type_param("T", "u64")
                .const_param("DEPTH", 4),
        ),
        (
            "SyncFifoBufferedCL<0>",
            src1("sync_fifo.rs", FIFO_SRC),
            EmitConfig::new("SyncFifoBufferedCL")
                .type_param("T", "u64")
                .const_param("DEPTH", 0),
        ),
        (
            "DeltaCounterCL<4,true>",
            src1("counters.rs", COUNTERS_SRC),
            EmitConfig::new("DeltaCounterCL")
                .const_param("W", 4)
                .const_param("STICKY", 1),
        ),
        (
            "CounterCL<4,false>",
            src1("counters.rs", COUNTERS_SRC),
            EmitConfig::new("CounterCL")
                .const_param("W", 4)
                .const_param("STICKY", 0),
        ),
        (
            "WrapCounterCL<5>",
            src1("counters.rs", COUNTERS_SRC),
            EmitConfig::new("WrapCounterCL").const_param("N", 5),
        ),
        (
            "Crc32IsoHdlcCL",
            src1("crc_ecc.rs", CRC_SRC),
            EmitConfig::new("Crc32IsoHdlcCL"),
        ),
        (
            "Crc16XmodemCL",
            src1("crc_ecc.rs", CRC_SRC),
            EmitConfig::new("Crc16XmodemCL"),
        ),
        (
            "HelpersStage",
            src2(
                ("helpers.rs", HELPERS_SRC),
                ("corpus_helpers.rs", HELPERS_FIX_SRC),
            ),
            EmitConfig::new("HelpersStage"),
        ),
        (
            "EccStage",
            src2(("crc_ecc.rs", CRC_SRC), ("corpus_ecc.rs", ECC_FIX_SRC)),
            EmitConfig::new("EccStage"),
        ),
    ];
    let mut union = std::collections::BTreeSet::new();
    for (name, sources, cfg) in &cases {
        let emitted = emit(sources, cfg).unwrap_or_else(|e| panic!("{name}: emission failed: {e}"));
        eprintln!(
            "emit {name}: module={} ports={} shapes={} schedule={:?}",
            emitted.module_name,
            emitted.ports.len(),
            emitted.shapes.len(),
            emitted.schedule
        );
        union.extend(emitted.shapes.iter().cloned());
    }
    eprintln!("tranche shape union ({}): {:?}", union.len(), union);
    for shape in [
        "component-alias",
        "pure-helper-inline",
        "bits-get",
        "bits-set",
        "wrapping-arithmetic",
        "while-unroll",
        "pending-slot-array",
        "poison-get",
        "poison-set",
    ] {
        assert!(union.contains(shape), "shape union missing {shape}");
    }
}
