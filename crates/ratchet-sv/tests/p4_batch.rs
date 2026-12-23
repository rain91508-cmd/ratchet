//! SV P4 stream A: batch/iter/local/zero-length emitter holes.
//!
//! Equivalence fixtures (AdapterStage / LocalStage / ZeroStage)
//! are compiled for the CL side and passed verbatim as source
//! text to the emitter. Directed + randomized stimulus drives
//! both sides; Verilator is primary, Icarus secondary. Absent
//! tools print an explicit SKIP unless
//! `RATCHET_SV_REQUIRE_TOOLS=1`.
//!
//! Negative cases drive local index / poison-init / zero-length
//! faults into the generated SV under Verilator with
//! `RATCHET_SV_ASSERT` and check the `[<class>]` label; positive
//! controls (in-bounds index, initialized poison, adapter
//! closure fault beyond the live count, short-circuit predicate)
//! must complete.

use ratchet::{
    bind, cl_component, cl_impl, cl_pure, Caller, Next, Pending, PendingBatch, Poison, Sim,
};
use ratchet_sv::{emit, EmitConfig, Emitted, PortKind, SourceFile};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

type Obs = BTreeMap<String, String>;
type Stim = Vec<BTreeMap<String, String>>;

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
    std::env::split_paths(&path)
        .map(|d| d.join(prog))
        .find(|c| c.exists())
}

fn require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

type Probe = (String, String, u32);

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
                    tb.push_str(&format!(
                        "    logic {p}_valid;\n    logic {p}_ready;\n"
                    ));
                    if g.arg_width > 0 {
                        tb.push_str(&format!(
                            "    logic [{}:0] {p}_arg;\n",
                            g.arg_width - 1
                        ));
                    }
                    if g.ret_width > 0 {
                        tb.push_str(&format!(
                            "    logic [{}:0] {p}_ret;\n",
                            g.ret_width - 1
                        ));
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
    // Edge-aligned reset: rst through the first posedge.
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
        if let Some(rest) = line.trim().strip_prefix("CYC ") {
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
    let dir = std::env::temp_dir().join(format!("ratchet-sv-p4-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_verilator(name: &str, emitted: &Emitted, stim: &Stim, probes: &[Probe]) -> Option<Vec<Obs>> {
    let verilator = match find_tool("RATCHET_SV_VERILATOR", "verilator") {
        Some(v) => v,
        None => {
            eprintln!("SKIP {name}: Verilator not found; SV equivalence not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator absent");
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
            eprintln!("SKIP {name}: Icarus not found; secondary X-check not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Icarus absent");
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
    let run = Command::new(iverilog.with_file_name("vvp"))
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
        return Err(format!("{name}: cycle count CL {} vs SV {}", cl.len(), sv.len()));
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
    cfg: &EmitConfig,
    stim: &Stim,
    probes: &[Probe],
    cl: &[Obs],
    seed: u64,
) -> Emitted {
    let emitted = emit(&[SourceFile::new("p4_batch.rs", SRC)], cfg)
        .unwrap_or_else(|e| panic!("{name}: emission failed: {e}"));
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
        "equiv {name}: {} cycles seed={seed:#x} verilator={verilator_status} icarus={icarus_status} shapes={}",
        stim.len(),
        emitted.shapes.len()
    );
    emitted
}

fn stim_cycle(pairs: &[(&str, u128)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(k, v)| (k.to_string(), hx(*v))).collect()
}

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

/// recv/send equivalence driver shared by the three stages:
/// directed cycles first (small values incl. 0 and >40), then
/// randomized valid/arg/downstream-ready.
macro_rules! recv_send_equiv {
    ($test:ident, $comp:ident, $name:expr, $cfg:expr, $seed:expr, $probes:expr, $extra:expr) => {
        #[test]
        fn $test() {
            let seed = $seed;
            let mut rng = Rng::new(seed);
            let directed: [u64; 12] = [0, 1, 2, 3, 4, 5, 21, 41, 50, 7, 8, 99];
            let mut stim = Vec::new();
            for cycle in 0..220usize {
                let (valid, arg, ready) = if cycle < directed.len() * 2 {
                    (
                        cycle % 3 != 2,
                        directed[cycle % directed.len()],
                        cycle % 4 != 3,
                    )
                } else {
                    (rng.bit(65), rng.range(100), rng.bit(60))
                };
                stim.push(stim_cycle(&[
                    ("recv_valid", valid as u128),
                    ("recv_arg", arg as u128),
                    ("send_ready", ready as u128),
                ]));
            }
            let mut sim = Sim::new();
            let comp = sim.add($comp::construct());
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
                let extra: &dyn Fn(&mut Obs, &$comp) = &$extra;
                extra(&mut o, &comp.borrow());
                cl.push(o);
            }
            let probes: Vec<Probe> = $probes;
            check($name, &$cfg, &stim, &probes, &cl, seed);
        }
    };
}


#[cl_pure]
pub mod pure {
    use super::{PendingBatch, Poison};

    pub fn batch_is_full(batch: &PendingBatch<u64, 4>) -> bool {
        batch.is_full()
    }

    pub fn batch_capacity(batch: &PendingBatch<u64, 4>) -> usize {
        batch.capacity()
    }

    pub fn drain_batch(batch: &mut PendingBatch<u64, 4>) -> u64 {
        batch
            .drain()
            .fold(0u64, |acc, x| acc.wrapping_add(x.wrapping_mul(3)))
    }

    pub fn poison_digest(a: &mut [Poison<u64>; 4], v: u64) -> u64 {
        a[3].set(v.wrapping_add(30));
        a[0]
            .get()
            .wrapping_add(a[1].get())
            .wrapping_add(a[2].get())
            .wrapping_add(a[3].get())
    }

    pub fn scalar_poison(p: &mut Poison<u64>, v: u64) -> u64 {
        p.set(v.wrapping_add(40));
        p.get()
    }
}

// ---- Iterator adapters over batch iter/slice/drain snapshots,
// array iter/map, and const ranges; slice annotation + indexing.
#[cl_component(synth)]
pub struct AdapterStage {
    #[state(default = 0)]
    pub total: u64,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 5>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl AdapterStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl AdapterStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn process(&mut self) {
        let s: &[u64] = self.batch.as_slice();
        let first = if s.is_empty() { 0 } else { s[0] };
        let it_first = if self.batch.is_empty() {
            0
        } else {
            self.batch.iter().as_slice()[0]
        };
        let mapped = self
            .batch
            .iter()
            .copied()
            .map(|v| v.wrapping_mul(3))
            .filter(|&v| v % 2 == 0)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let enumerated = self
            .batch
            .iter()
            .copied()
            .enumerate()
            .fold(0u64, |acc, (i, v)| {
                acc.wrapping_add((i as u64).wrapping_mul(v))
            });
        let zipped = self
            .batch
            .iter()
            .copied()
            .zip(10u64..15)
            .fold(0u64, |acc, (a, b)| acc.wrapping_add(a.wrapping_mul(b)));
        let chained = self
            .batch
            .iter()
            .copied()
            .chain(100u64..103)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let rev_take = self
            .batch
            .iter()
            .copied()
            .rev()
            .take(2)
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(7)));
        let skip_tw = self
            .batch
            .iter()
            .copied()
            .skip(1)
            .take_while(|&v| v < 50)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let skip_w = self
            .batch
            .iter()
            .copied()
            .skip_while(|&v| v < 3)
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(11)));
        let filter_mapped = self
            .batch
            .iter()
            .copied()
            .filter_map(|v| {
                if v % 2 == 0 {
                    Some(v / 2)
                } else {
                    None
                }
            })
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let scanned = self
            .batch
            .iter()
            .copied()
            .scan(0u64, |st, v| {
                *st = st.wrapping_add(v);
                Some(*st)
            })
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let mut fe = 0u64;
        self.batch
            .iter()
            .copied()
            .for_each(|v| fe = fe.wrapping_add(v.wrapping_mul(13)));
        let any_big: u64 = if self.batch.iter().copied().any(|v| v > 40) {
            1000u64
        } else {
            0
        };
        let all_small: u64 = if self.batch.iter().copied().all(|v| v < 90) {
            2000u64
        } else {
            0
        };
        let found = self
            .batch
            .iter()
            .copied()
            .find(|&v| v > 20)
            .unwrap_or(7);
        let pos = self
            .batch
            .iter()
            .copied()
            .position(|v| v > 20)
            .unwrap_or(9) as u64;
        let cnt = self.batch.iter().copied().filter(|&v| v > 2).count() as u64;
        let last = self.batch.iter().copied().last().unwrap_or(5);
        let slice_sum = s
            .iter()
            .copied()
            .map(|v| v.wrapping_add(1))
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let arr = [3u64, 1, 4];
        let arr_sum = arr
            .iter()
            .copied()
            .enumerate()
            .fold(0u64, |acc, (i, v)| {
                acc.wrapping_add(v.wrapping_mul(i as u64 + 1))
            });
        let arr_mapped = arr.map(|v| v.wrapping_add(10));
        let range_sum = (0u64..4)
            .map(|v| v.wrapping_mul(v))
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let digest = first
            .wrapping_add(it_first)
            .wrapping_add(mapped)
            .wrapping_add(enumerated)
            .wrapping_add(zipped)
            .wrapping_add(chained)
            .wrapping_add(rev_take)
            .wrapping_add(skip_tw)
            .wrapping_add(skip_w)
            .wrapping_add(filter_mapped)
            .wrapping_add(scanned)
            .wrapping_add(fe)
            .wrapping_add(any_big)
            .wrapping_add(all_small)
            .wrapping_add(found)
            .wrapping_add(pos)
            .wrapping_add(cnt)
            .wrapping_add(last)
            .wrapping_add(slice_sum)
            .wrapping_add(arr_sum)
            .wrapping_add(arr_mapped[2])
            .wrapping_add(range_sum)
            .wrapping_add(s.len() as u64);
        let _ = self.send.try_call(digest);
    }

    #[commit]
    pub fn apply(&mut self) {
        let drained = self
            .batch
            .drain()
            .map(|v| v.wrapping_mul(5))
            .filter(|&v| v % 3 != 0)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        self.total = self.total.wrapping_add(drained);
    }
}

// ---- Local PendingBatch / Poison values carrying occupancy and
// init bits. The values arrive as callee arguments (the CL
// purity rules do not admit constructing them in a body), so
// the packed count/init metadata crosses the port boundary.
#[cl_component(synth)]
pub struct LocalStage {
    #[state(default = 0)]
    pub cnt: u64,
}

impl LocalStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LocalStage {
    #[callee]
    pub fn run(
        &mut self,
        mut b: PendingBatch<u64, 4>,
        mut a: [Poison<u64>; 4],
        mut p: Poison<u64>,
        v: u64,
    ) -> u64 {
        if b.len() < 4 {
            b.push(v);
        }
        let b_first = if b.is_empty() { 0 } else { b[0] };
        let b_last = if b.is_empty() {
            0
        } else {
            b[b.len() - 1]
        };
        let b_slice_last = if b.is_empty() {
            0
        } else {
            b.as_slice()[b.len() - 1]
        };
        let b_meta = (b.len() as u64)
            .wrapping_add(pure::batch_capacity(&b) as u64)
            .wrapping_add(if b.is_empty() { 100 } else { 0 })
            .wrapping_add(if pure::batch_is_full(&b) { 200 } else { 0 });
        let b_iter = b
            .iter()
            .copied()
            .map(|x| x.wrapping_mul(2))
            .fold(0u64, |acc, x| acc.wrapping_add(x));
        let b_drained = pure::drain_batch(&mut b);
        let a_sum = pure::poison_digest(&mut a, v);
        let p_sum = pure::scalar_poison(&mut p, v);
        b_first
            .wrapping_add(b_last)
            .wrapping_add(b_slice_last)
            .wrapping_add(b_meta)
            .wrapping_add(b_iter)
            .wrapping_add(b_drained)
            .wrapping_add(b.len() as u64)
            .wrapping_add(a_sum)
            .wrapping_add(p_sum)
            .wrapping_add(self.cnt)
    }

    #[commit]
    pub fn up(&mut self) {
        self.cnt += 1;
    }
}

// ---- Zero-length batch/next arrays, frozen Vec length 0, and a
// capacity-0 batch.
#[cl_component(synth)]
pub struct ZeroStage {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = [0u64; 0])]
    pub regs: [u64; 0],
    #[next]
    pub regs_next: [Next<u64>; 0],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 2>; 0],
    #[pending(vis = bypass)]
    pub vbatches: Vec<PendingBatch<u64, 2>>,
    #[next]
    pub vnext: Vec<Next<u64>>,
    #[pending(vis = bypass)]
    pub batch0: PendingBatch<u64, 0>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl ZeroStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ZeroStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch0.push(v);
    }

    #[once]
    pub fn process(&mut self) {
        let digest = self.total
            .wrapping_add(self.batches.len() as u64)
            .wrapping_add(if self.batches.is_empty() { 1 } else { 0 })
            .wrapping_add(self.vbatches.len() as u64)
            .wrapping_add(if self.vbatches.is_empty() { 2 } else { 0 })
            .wrapping_add(self.regs_next.len() as u64)
            .wrapping_add(if self.regs_next.is_empty() { 4 } else { 0 })
            .wrapping_add(self.vnext.len() as u64)
            .wrapping_add(if self.vnext.is_empty() { 8 } else { 0 })
            .wrapping_add(self.batch0.len() as u64)
            .wrapping_add(if self.batch0.is_empty() { 16 } else { 0 })
            .wrapping_add(if self.batch0.is_full() { 32 } else { 0 })
            .wrapping_add(self.batch0.capacity() as u64)
            .wrapping_add(self.batch0.iter().count() as u64)
            .wrapping_add(
                self.batch0
                    .iter()
                    .copied()
                    .map(|v| v.wrapping_add(1))
                    .fold(0u64, |acc, v| acc.wrapping_add(v)),
            )
            .wrapping_add(self.regs.len() as u64);
        let _ = self.send.try_call(digest);
    }

    #[commit]
    pub fn apply(&mut self) {
        let drained = self
            .batch0
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        self.total = self.total.wrapping_add(1).wrapping_add(drained);
    }
}

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, cl_pure, Caller, Next, Pending, PendingBatch, Poison};

#[cl_pure]
pub mod pure {
    use super::{PendingBatch, Poison};

    pub fn batch_is_full(batch: &PendingBatch<u64, 4>) -> bool {
        batch.is_full()
    }

    pub fn batch_capacity(batch: &PendingBatch<u64, 4>) -> usize {
        batch.capacity()
    }

    pub fn drain_batch(batch: &mut PendingBatch<u64, 4>) -> u64 {
        batch
            .drain()
            .fold(0u64, |acc, x| acc.wrapping_add(x.wrapping_mul(3)))
    }

    pub fn poison_digest(a: &mut [Poison<u64>; 4], v: u64) -> u64 {
        a[3].set(v.wrapping_add(30));
        a[0]
            .get()
            .wrapping_add(a[1].get())
            .wrapping_add(a[2].get())
            .wrapping_add(a[3].get())
    }

    pub fn scalar_poison(p: &mut Poison<u64>, v: u64) -> u64 {
        p.set(v.wrapping_add(40));
        p.get()
    }
}

// ---- Iterator adapters over batch iter/slice/drain snapshots,
// array iter/map, and const ranges; slice annotation + indexing.
#[cl_component(synth)]
pub struct AdapterStage {
    #[state(default = 0)]
    pub total: u64,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 5>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl AdapterStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl AdapterStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn process(&mut self) {
        let s: &[u64] = self.batch.as_slice();
        let first = if s.is_empty() { 0 } else { s[0] };
        let it_first = if self.batch.is_empty() {
            0
        } else {
            self.batch.iter().as_slice()[0]
        };
        let mapped = self
            .batch
            .iter()
            .copied()
            .map(|v| v.wrapping_mul(3))
            .filter(|&v| v % 2 == 0)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let enumerated = self
            .batch
            .iter()
            .copied()
            .enumerate()
            .fold(0u64, |acc, (i, v)| {
                acc.wrapping_add((i as u64).wrapping_mul(v))
            });
        let zipped = self
            .batch
            .iter()
            .copied()
            .zip(10u64..15)
            .fold(0u64, |acc, (a, b)| acc.wrapping_add(a.wrapping_mul(b)));
        let chained = self
            .batch
            .iter()
            .copied()
            .chain(100u64..103)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let rev_take = self
            .batch
            .iter()
            .copied()
            .rev()
            .take(2)
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(7)));
        let skip_tw = self
            .batch
            .iter()
            .copied()
            .skip(1)
            .take_while(|&v| v < 50)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let skip_w = self
            .batch
            .iter()
            .copied()
            .skip_while(|&v| v < 3)
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(11)));
        let filter_mapped = self
            .batch
            .iter()
            .copied()
            .filter_map(|v| {
                if v % 2 == 0 {
                    Some(v / 2)
                } else {
                    None
                }
            })
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let scanned = self
            .batch
            .iter()
            .copied()
            .scan(0u64, |st, v| {
                *st = st.wrapping_add(v);
                Some(*st)
            })
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let mut fe = 0u64;
        self.batch
            .iter()
            .copied()
            .for_each(|v| fe = fe.wrapping_add(v.wrapping_mul(13)));
        let any_big: u64 = if self.batch.iter().copied().any(|v| v > 40) {
            1000u64
        } else {
            0
        };
        let all_small: u64 = if self.batch.iter().copied().all(|v| v < 90) {
            2000u64
        } else {
            0
        };
        let found = self
            .batch
            .iter()
            .copied()
            .find(|&v| v > 20)
            .unwrap_or(7);
        let pos = self
            .batch
            .iter()
            .copied()
            .position(|v| v > 20)
            .unwrap_or(9) as u64;
        let cnt = self.batch.iter().copied().filter(|&v| v > 2).count() as u64;
        let last = self.batch.iter().copied().last().unwrap_or(5);
        let slice_sum = s
            .iter()
            .copied()
            .map(|v| v.wrapping_add(1))
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let arr = [3u64, 1, 4];
        let arr_sum = arr
            .iter()
            .copied()
            .enumerate()
            .fold(0u64, |acc, (i, v)| {
                acc.wrapping_add(v.wrapping_mul(i as u64 + 1))
            });
        let arr_mapped = arr.map(|v| v.wrapping_add(10));
        let range_sum = (0u64..4)
            .map(|v| v.wrapping_mul(v))
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let digest = first
            .wrapping_add(it_first)
            .wrapping_add(mapped)
            .wrapping_add(enumerated)
            .wrapping_add(zipped)
            .wrapping_add(chained)
            .wrapping_add(rev_take)
            .wrapping_add(skip_tw)
            .wrapping_add(skip_w)
            .wrapping_add(filter_mapped)
            .wrapping_add(scanned)
            .wrapping_add(fe)
            .wrapping_add(any_big)
            .wrapping_add(all_small)
            .wrapping_add(found)
            .wrapping_add(pos)
            .wrapping_add(cnt)
            .wrapping_add(last)
            .wrapping_add(slice_sum)
            .wrapping_add(arr_sum)
            .wrapping_add(arr_mapped[2])
            .wrapping_add(range_sum)
            .wrapping_add(s.len() as u64);
        let _ = self.send.try_call(digest);
    }

    #[commit]
    pub fn apply(&mut self) {
        let drained = self
            .batch
            .drain()
            .map(|v| v.wrapping_mul(5))
            .filter(|&v| v % 3 != 0)
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        self.total = self.total.wrapping_add(drained);
    }
}

// ---- Local PendingBatch / Poison values carrying occupancy and
// init bits. The values arrive as callee arguments (the CL
// purity rules do not admit constructing them in a body), so
// the packed count/init metadata crosses the port boundary.
#[cl_component(synth)]
pub struct LocalStage {
    #[state(default = 0)]
    pub cnt: u64,
}

impl LocalStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LocalStage {
    #[callee]
    pub fn run(
        &mut self,
        mut b: PendingBatch<u64, 4>,
        mut a: [Poison<u64>; 4],
        mut p: Poison<u64>,
        v: u64,
    ) -> u64 {
        if b.len() < 4 {
            b.push(v);
        }
        let b_first = if b.is_empty() { 0 } else { b[0] };
        let b_last = if b.is_empty() {
            0
        } else {
            b[b.len() - 1]
        };
        let b_slice_last = if b.is_empty() {
            0
        } else {
            b.as_slice()[b.len() - 1]
        };
        let b_meta = (b.len() as u64)
            .wrapping_add(pure::batch_capacity(&b) as u64)
            .wrapping_add(if b.is_empty() { 100 } else { 0 })
            .wrapping_add(if pure::batch_is_full(&b) { 200 } else { 0 });
        let b_iter = b
            .iter()
            .copied()
            .map(|x| x.wrapping_mul(2))
            .fold(0u64, |acc, x| acc.wrapping_add(x));
        let b_drained = pure::drain_batch(&mut b);
        let a_sum = pure::poison_digest(&mut a, v);
        let p_sum = pure::scalar_poison(&mut p, v);
        b_first
            .wrapping_add(b_last)
            .wrapping_add(b_slice_last)
            .wrapping_add(b_meta)
            .wrapping_add(b_iter)
            .wrapping_add(b_drained)
            .wrapping_add(b.len() as u64)
            .wrapping_add(a_sum)
            .wrapping_add(p_sum)
            .wrapping_add(self.cnt)
    }

    #[commit]
    pub fn up(&mut self) {
        self.cnt += 1;
    }
}

// ---- Zero-length batch/next arrays, frozen Vec length 0, and a
// capacity-0 batch.
#[cl_component(synth)]
pub struct ZeroStage {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = [0u64; 0])]
    pub regs: [u64; 0],
    #[next]
    pub regs_next: [Next<u64>; 0],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 2>; 0],
    #[pending(vis = bypass)]
    pub vbatches: Vec<PendingBatch<u64, 2>>,
    #[next]
    pub vnext: Vec<Next<u64>>,
    #[pending(vis = bypass)]
    pub batch0: PendingBatch<u64, 0>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl ZeroStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ZeroStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch0.push(v);
    }

    #[once]
    pub fn process(&mut self) {
        let digest = self.total
            .wrapping_add(self.batches.len() as u64)
            .wrapping_add(if self.batches.is_empty() { 1 } else { 0 })
            .wrapping_add(self.vbatches.len() as u64)
            .wrapping_add(if self.vbatches.is_empty() { 2 } else { 0 })
            .wrapping_add(self.regs_next.len() as u64)
            .wrapping_add(if self.regs_next.is_empty() { 4 } else { 0 })
            .wrapping_add(self.vnext.len() as u64)
            .wrapping_add(if self.vnext.is_empty() { 8 } else { 0 })
            .wrapping_add(self.batch0.len() as u64)
            .wrapping_add(if self.batch0.is_empty() { 16 } else { 0 })
            .wrapping_add(if self.batch0.is_full() { 32 } else { 0 })
            .wrapping_add(self.batch0.capacity() as u64)
            .wrapping_add(self.batch0.iter().count() as u64)
            .wrapping_add(
                self.batch0
                    .iter()
                    .copied()
                    .map(|v| v.wrapping_add(1))
                    .fold(0u64, |acc, v| acc.wrapping_add(v)),
            )
            .wrapping_add(self.regs.len() as u64);
        let _ = self.send.try_call(digest);
    }

    #[commit]
    pub fn apply(&mut self) {
        let drained = self
            .batch0
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        self.total = self.total.wrapping_add(1).wrapping_add(drained);
    }
}
"#;

recv_send_equiv!(
    equiv_p4_adapter_stage,
    AdapterStage,
    "p4_adapter",
    EmitConfig::new("AdapterStage"),
    0xA4A4_0001,
    vec![
        ("total_q".into(), "dut.total_q".into(), 64),
        ("batch_count_v".into(), "dut.batch_count_v".into(), 4),
    ],
    |o: &mut Obs, c: &AdapterStage| {
        obs_put(o, "total_q", c.total as u128);
        obs_put(o, "batch_count_v", c.batch.len() as u128);
    }
);

#[test]
fn equiv_p4_local_stage() {
    let seed = 0x10CA_0002u64;
    let mut rng = Rng::new(seed);
    // (batch entries, poison payloads a[0..3], v); a[3] and the
    // scalar poison arrive uninit and are set in the body.
    let mut cases: Vec<(Vec<u64>, [u64; 3], u64)> = vec![
        (vec![], [1, 2, 3], 10),
        (vec![5], [4, 5, 6], 11),
        (vec![5, 6], [7, 8, 9], 12),
        (vec![5, 6, 7], [10, 11, 12], 13),
        (vec![5, 6, 7, 8], [13, 14, 15], 14),
        (vec![0, 99, 3], [0, 1, 2], 0),
    ];
    for _ in 0..214 {
        let n = rng.range(5) as usize;
        let entries = (0..n).map(|_| rng.range(100)).collect();
        cases.push((
            entries,
            [rng.range(100), rng.range(100), rng.range(100)],
            rng.range(100),
        ));
    }
    let mut stim = Vec::new();
    for (entries, payloads, v) in &cases {
        // Packed callee arg bits, first parameter at the MSB
        // end: batch {count[3], entries[4x64]}, poison array
        // 4x{init,payload}, scalar poison {init,payload}, v.
        let mut bits = format!("{:03b}", entries.len());
        for i in (0..4).rev() {
            bits.push_str(&format!("{:064b}", entries.get(i).copied().unwrap_or(0)));
        }
        for i in (0..4).rev() {
            if i < 3 {
                bits.push('1');
                bits.push_str(&format!("{:064b}", payloads[i]));
            } else {
                bits.push_str(&format!("{:065b}", 0u128));
            }
        }
        bits.push_str(&format!("{:065b}", 0u128));
        bits.push_str(&format!("{v:064b}"));
        while bits.len() % 4 != 0 {
            bits.insert(0, '0');
        }
        let arg: String = bits
            .as_bytes()
            .chunks(4)
            .map(|c| {
                let n = u8::from_str_radix(std::str::from_utf8(c).unwrap(), 2).unwrap();
                char::from_digit(n as u32, 16).unwrap()
            })
            .collect();
        let mut cyc = BTreeMap::new();
        cyc.insert("run_valid".to_string(), "1".to_string());
        cyc.insert("run_arg".to_string(), arg);
        stim.push(cyc);
    }
    let mut sim = Sim::new();
    let comp = sim.add(LocalStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, LocalStage::run_ref());
    let prod_id = sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let mut cl = Vec::new();
    for (entries, payloads, v) in &cases {
        let mut b: PendingBatch<u64, 4> = PendingBatch::new();
        for e in entries {
            b.push(*e);
        }
        let mut a = [
            Poison::<u64>::uninit(),
            Poison::<u64>::uninit(),
            Poison::<u64>::uninit(),
            Poison::<u64>::uninit(),
        ];
        for (i, payload) in payloads.iter().enumerate() {
            a[i].set(*payload);
        }
        let p = Poison::<u64>::uninit();
        let v = *v;
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let o = obs.clone();
        let mut args = Some((b, a, p, v));
        let prod = prod.clone();
        let mut part = move || {
            let mut o = o.borrow_mut();
            obs_put(&mut o, "run_ready", prod.rdy() as u128);
            if let Some(args) = args.take() {
                if let Some(ret) = prod.try_call(args) {
                    obs_put(&mut o, "run_ret", ret as u128);
                }
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut part as &mut dyn FnMut())]);
        let mut o = obs.borrow().clone();
        obs_put(&mut o, "cnt_q", comp.borrow().cnt as u128);
        cl.push(o);
    }
    let probes = vec![("cnt_q".into(), "dut.cnt_q".into(), 64)];
    check(
        "p4_local",
        &EmitConfig::new("LocalStage"),
        &stim,
        &probes,
        &cl,
        seed,
    );
}

recv_send_equiv!(
    equiv_p4_zero_stage,
    ZeroStage,
    "p4_zero",
    EmitConfig::new("ZeroStage").field_len("vbatches", 0).field_len("vnext", 0),
    0x2E20_0003,
    vec![("total_q".into(), "dut.total_q".into(), 64)],
    |o: &mut Obs, c: &ZeroStage| {
        obs_put(o, "total_q", c.total as u128);
    }
);

// ---------------- negative assertion cases ----------------

const FAULT_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, cl_pure, Next, PendingBatch, Poison};

#[cl_pure]
pub mod pure {
    use super::{PendingBatch, Poison};
    pub fn empty_batch() -> PendingBatch<u64, 4> {
        PendingBatch::new()
    }
    pub fn poison_array() -> [Poison<u64>; 4] {
        [
            Poison::uninit(),
            Poison::uninit(),
            Poison::uninit(),
            Poison::uninit(),
        ]
    }
}

#[cl_component(synth)]
pub struct FaultLocalStage {
    #[state(default = [0u64; 0])]
    pub regs: [u64; 0],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 2>; 0],
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[pending(vis = bypass)]
    pub batch0: PendingBatch<u64, 0>,
}

impl FaultLocalStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FaultLocalStage {
    #[callee(vis = bypass)]
    pub fn push_one(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[callee(vis = bypass)]
    pub fn run(&mut self, op: u32, x: u64) -> u64 {
        match op {
            0 => {
                let mut b = pure::empty_batch();
                b.push(11);
                b[x as usize]
            }
            1 => {
let mut a = pure::poison_array();
                a[0].set(3);
                a[x as usize].get()
            }
            2 => {
                let d = self.batch.drain();
                d[x as usize]
            }
            3 => {
                let it = self.batch.iter();
                it[x as usize]
            }
            4 => self.batch.as_slice()[x as usize],
            5 => x,
            6 => x,
            7 => {
                let a = pure::poison_array();
                if a[0].is_init() {
                    1
                } else {
                    0
                }
            }
            8 => self
                .batch
                .iter()
                .copied()
                .map(|v| 100u64 / v)
                .fold(0u64, |acc, v| acc.wrapping_add(v)),
            9 => {
                if self.batch.iter().copied().any(|v| 100u64 / v > 0) {
                    1
                } else {
                    0
                }
            }
            10 => {
                let mut b = pure::empty_batch();
                b.push(11);
                b.push(22);
                b[x as usize]
            }
            _ => 0,
        }
    }
}

#[cl_component(synth)]
pub struct ZeroNextStage {
    #[state(default = [0u64; 0])]
    pub regs: [u64; 0],
    #[next]
    pub regs_next: [Next<u64>; 0],
}

impl ZeroNextStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_component(synth)]
pub struct ZeroPushStage {
    #[pending(vis = bypass)]
    pub batch0: PendingBatch<u64, 0>,
}

impl ZeroPushStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ZeroPushStage {
    #[commit]
    pub fn apply(&mut self) {
        self.batch0.push(1);
    }
}

#[cl_component(synth)]
pub struct ZeroBatchArrayStage {
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 2>; 0],
}

impl ZeroBatchArrayStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ZeroBatchArrayStage {
    #[commit]
    pub fn apply(&mut self) {
        self.batches[0].push(1);
    }
}

#[cl_impl]
impl ZeroNextStage {
    #[once]
    pub fn step(&mut self) {
        self.regs_next[0].set(1);
    }
}
"#;

const FAULT_TB: &str = r#"
`timescale 1ns/1ps
module tb;
    logic clk; logic rst;
    logic push_one_valid; logic push_one_ready; logic [63:0] push_one_arg;
    logic run_valid; logic run_ready; logic [95:0] run_arg; logic [63:0] run_ret;
    FaultLocalStage dut (
        .clk(clk), .rst(rst),
        .push_one_valid(push_one_valid), .push_one_ready(push_one_ready),
        .push_one_arg(push_one_arg),
        .run_valid(run_valid), .run_ready(run_ready),
        .run_arg(run_arg), .run_ret(run_ret)
    );
    integer case_id;
    task automatic step;
        begin
            @(posedge clk); #1;
            push_one_valid = 0; run_valid = 0;
            @(negedge clk);
        end
    endtask
    task automatic push(input [63:0] v);
        begin
            push_one_arg = v; push_one_valid = 1;
            step;
        end
    endtask
    task automatic run_op(input [31:0] op, input [63:0] x);
        begin
            run_arg = {op, x}; run_valid = 1;
            #1 $display("RET %h", run_ret);
            step;
        end
    endtask
    initial begin
        if (!$value$plusargs("CASE=%d", case_id)) case_id = 0;
        clk = 0; rst = 1;
        push_one_valid = 0; run_valid = 0;
        push_one_arg = 0; run_arg = 0;
        @(posedge clk); @(negedge clk); rst = 0;
        case (case_id)
            0: run_op(0, 1);                    // local batch index == len < cap
            1: run_op(0, 3);                    // local batch index beyond len
            2: run_op(1, 1);                    // local poison get uninit
            3: run_op(1, 0);                    // local poison get init (ok)
            4: begin push(42); run_op(2, 1); end  // drain index beyond count
            5: begin push(42); run_op(3, 1); end  // iter index beyond count
            6: begin push(42); run_op(4, 1); end  // slice index beyond count
            7: begin push(42); run_op(4, 0); end  // slice index ok
            8: run_op(5, 1);                    // placeholder (ok)
            9: run_op(6, 1);                    // placeholder (ok)
            10: run_op(7, 1);                   // local poison is_init (ok)
            11: begin push(2); run_op(8, 0); end  // closure div, live entries only (ok)
            12: begin push(0); run_op(8, 0); end  // closure div by live zero
            13: begin push(2); push(0); run_op(9, 0); end // any short-circuit (ok)
            14: run_op(10, 1);                   // local batch index in bounds (ok)
            default: begin end
        endcase
        $display("DONE");
        $finish;
    end
    always #5 clk = ~clk;
endmodule
"#;

#[test]
fn p4_negative_assertions() {
    let verilator = match find_tool("RATCHET_SV_VERILATOR", "verilator") {
        Some(v) => v,
        None => {
            eprintln!("SKIP p4_negative: Verilator not found; negative tests not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator absent");
            return;
        }
    };
    let mut cfg = EmitConfig::new("FaultLocalStage");
    cfg = cfg.order_before("push_one", "run");
    let emitted = emit(&[SourceFile::new("fault.rs", FAULT_SRC)], &cfg)
        .unwrap_or_else(|e| panic!("FaultLocalStage emission failed: {e}"));
    let dir = work_dir("p4-negative");
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), FAULT_TB).unwrap();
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
        "p4_negative verilator build failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    // (case, expected fault label; None = must complete)
    let cases: &[(u32, Option<&str>)] = &[
        (0, Some("[batch_index]")),
        (1, Some("[batch_index]")),
        (2, Some("[poison_init]")),
        (3, None),
        (4, Some("[batch_index]")),
        (5, Some("[batch_index]")),
        (6, Some("[batch_index]")),
        (7, None),
        (8, None),
        (9, None),
        (10, None),
        (11, None),
        (12, Some("[div_zero]")),
        (13, None),
        (14, None),
    ];
    for (case, label) in cases {
        let run = Command::new(dir.join("obj/Vtb"))
            .current_dir(&dir)
            .arg(format!("+CASE={case}"))
            .output()
            .expect("run verilated tb");
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        match label {
            Some(label) => assert!(
                !run.status.success() && text.contains(label),
                "case {case}: expected fault {label}, status={} output:\n{text}",
                run.status
            ),
            None => assert!(
                run.status.success() && text.contains("DONE"),
                "case {case}: expected clean completion, status={} output:\n{text}",
                run.status
            ),
        }
    }
    // Zero-length element / cap-0 push faults from #[once] /
    // #[commit] (a callee would be gated by derived ready).
    for (stage, label) in [
        ("ZeroNextStage", "[bounds]"),
        ("ZeroPushStage", "[batch_push]"),
        ("ZeroBatchArrayStage", "[bounds]"),
    ] {
    let emitted = emit(
        &[SourceFile::new("fault.rs", FAULT_SRC)],
        &EmitConfig::new(stage),
    )
    .unwrap_or_else(|e| panic!("{stage} emission failed: {e}"));
    let dir = work_dir(&format!("p4-negative-{stage}"));
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(
        dir.join("tb.sv"),
        &format!("`timescale 1ns/1ps\nmodule tb;\n    logic clk; logic rst;\n    {stage} dut (.clk(clk), .rst(rst));\n    initial begin\n        clk = 0; rst = 1;\n        @(posedge clk); @(negedge clk); rst = 0;\n        repeat (2) @(posedge clk);\n        $display(\"DONE\");\n        $finish;\n    end\n    always #5 clk = ~clk;\nendmodule\n"),
    )
    .unwrap();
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
        "{stage} verilator build failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(dir.join("obj/Vtb"))
        .current_dir(&dir)
        .output()
        .expect("run verilated tb");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        !run.status.success() && text.contains(label),
        "{stage}: expected {label} fault, status={} output:\n{text}",
        run.status
    );
    }
    eprintln!("p4_negative: {} cases + 3 zero stages verilator=ok", cases.len());
}

// ---------------- named-error residuals ----------------

fn emit_err(name: &str, src: &str) -> String {
    let cfg = EmitConfig::new(name).order_before("push", "run");
    match emit(&[SourceFile::new("err.rs", src)], &cfg) {
        Ok(_) => panic!("{name}: emission unexpectedly succeeded"),
        Err(e) => e.0,
    }
}

fn stage_src(body: &str) -> String {
    format!(
        r#"
use ratchet::{{cl_component, cl_impl, PendingBatch}};
#[cl_component(synth)]
pub struct ErrStage {{
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}}
impl ErrStage {{ pub fn construct() -> Self {{ Self::cl_new() }} }}
#[cl_impl]
impl ErrStage {{
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {{ self.batch.push(v); }}
    #[callee]
    pub fn run(&mut self, x: u64) -> u64 {{ {body} }}
    #[commit]
    pub fn apply(&mut self) {{ for _v in self.batch.drain() {{}} }}
}}
"#
    )
}

#[test]
fn p4_named_error_residuals() {
    let e = emit_err(
        "ErrStage",
        &stage_src("self.batch.iter().copied().collect::<Vec<u64>>().len() as u64"),
    );
    assert!(e.contains("collect"), "{e}");
    let e = emit_err("ErrStage", &stage_src("self.batch.iter().copied().sum()"));
    assert!(e.contains("sum"), "{e}");
    let e = emit_err(
        "ErrStage",
        &stage_src(
            "self.batch.iter().copied().map(|v| { self.batch.push(v); v }).fold(0u64, |a, v| a + v)",
        ),
    );
    assert!(e.contains("closure"), "{e}");
    let e = emit_err(
        "ErrStage",
        &stage_src("(0..x).map(|v| v + 1).fold(0u64, |a, v| a + v)"),
    );
    assert!(e.contains("range"), "{e}");
    let e = emit_err(
        "ErrStage",
        &stage_src("let mut b = PendingBatch::new(); b.push(x); b.len() as u64"),
    );
    assert!(e.contains("annotation"), "{e}");
    // A slice helper parameter lowers as a bounded snapshot
    // (capacity from the argument); a slice field stays a
    // named hole (capacity is not in the type).
    let src = r#"
use ratchet::{cl_component, cl_impl, cl_pure, PendingBatch};
#[cl_pure]
pub mod pure {
    pub fn head(s: &[u64]) -> u64 { s[0] }
}
#[cl_component(synth)]
pub struct ErrStage {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}
impl ErrStage { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl ErrStage {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) { self.batch.push(v); }
    #[callee]
    pub fn run(&mut self) -> u64 { pure::head(self.batch.as_slice()) }
    #[commit]
    pub fn apply(&mut self) { for _v in self.batch.drain() {} }
}
"#;
    let cfg = EmitConfig::new("ErrStage").order_before("push", "run");
    emit(&[SourceFile::new("err.rs", src)], &cfg)
        .unwrap_or_else(|e| panic!("slice helper parameter should lower: {e}"));
    let e = emit_err(
        "ErrStage",
        r#"
use ratchet::{cl_component, cl_impl, PendingBatch};
#[cl_component(synth)]
pub struct ErrStage {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    pub table: &'static [u64],
}
impl ErrStage { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl ErrStage {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) { self.batch.push(v); }
    #[callee]
    pub fn run(&mut self) -> u64 { self.table[0] }
    #[commit]
    pub fn apply(&mut self) { for _v in self.batch.drain() {} }
}
"#,
    );
    assert!(e.contains("slice"), "{e}");
    eprintln!("p4_named_errors: 6 cases");
}

// Regression (SV P5 hang): infer_ty re-inferred the method
// receiver in every fallthrough arm, making long method chains
// (AdapterStage 22-long wrapping_add digest) exponential in
// emit(). Guard with a wall-clock timeout so a recurrence
// fails fast instead of stalling CI.
#[test]
fn emit_adapter_stage_no_exponential_infer() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let cfg = EmitConfig::new("AdapterStage");
        let r = emit(&[SourceFile::new("p4_batch.rs", SRC)], &cfg)
            .map(|e| e.sv.len())
            .map_err(|e| e.to_string());
        let _ = tx.send(r);
    });
    match rx.recv_timeout(std::time::Duration::from_secs(30)) {
        Ok(Ok(n)) => assert!(n > 0),
        Ok(Err(e)) => panic!("emit failed: {e}"),
        Err(_) => panic!("emit(AdapterStage) exceeded 30s: exponential infer_ty regression"),
    }
}
