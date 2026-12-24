//! SV P5 cluster A: collect/sum/product terminals and
//! whole-array batch/next reads.
//!
//! CL admissibility (verified against the macro whitelist +
//! spec §1/§2): `collect` is whitelisted; `sum`/`product` are
//! not (plain-integer overflow flips with the overflow-checks
//! profile), so the emitter rejects them by name matching CL.
//! Bounded collect targets that are CL-admitted spellings are
//! `()` and `Option<()>` (heap targets are banned storage;
//! fixed arrays / PendingBatch have no `FromIterator` in Rust,
//! so array/batch collect is the emitter's bounded form of the
//! terminal, tested emitter-side + SV fault cases, not as a
//! CL-compiled fixture).
//!
//! Whole-array batch/next `iter`/`as_slice`/`first`/`last`/
//! `get`, bare batch-array element, and bare batch/next array
//! values snapshot per element and are equivalence-tested
//! against the CL model (Verilator primary, Icarus secondary).
//! Absent tools print an explicit SKIP unless
//! `RATCHET_SV_REQUIRE_TOOLS=1`.

use ratchet::{
    bind, cl_component, cl_impl, cl_pure, Caller, Next, Pending, PendingBatch, Sim,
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
    let dir = std::env::temp_dir().join(format!("ratchet-sv-p5-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_tool(
    name: &str,
    emitted: &Emitted,
    stim: &Stim,
    probes: &[Probe],
    icarus: bool,
) -> Option<Vec<Obs>> {
    let (env_var, prog) = if icarus {
        ("RATCHET_SV_IVERILOG", "iverilog")
    } else {
        ("RATCHET_SV_VERILATOR", "verilator")
    };
    let tool = match find_tool(env_var, prog) {
        Some(v) => v,
        None => {
            eprintln!("SKIP {name}: {prog} not found; SV equivalence not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but {prog} absent");
            return None;
        }
    };
    let dir = work_dir(&format!("{name}-{}", if icarus { "icarus" } else { "verilator" }));
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(emitted, stim, probes)).unwrap();
    let run = if icarus {
        let out = Command::new(&tool)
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
        Command::new(tool.with_file_name("vvp"))
            .current_dir(&dir)
            .arg("tb.vvp")
            .output()
            .expect("run vvp")
    } else {
        let mut cmd = Command::new(&tool);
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
        Command::new(dir.join("obj/Vtb"))
            .current_dir(&dir)
            .output()
            .expect("run verilated tb")
    };
    assert!(
        run.status.success(),
        "{name}: tb failed (assertion?):\n{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let obs = parse_obs(&String::from_utf8_lossy(&run.stdout));
    assert_eq!(obs.len(), stim.len(), "{name}: SV cycle count");
    Some(obs)
}

fn compare(name: &str, cl: &[Obs], sv: &[Obs]) {
    assert_eq!(cl.len(), sv.len(), "{name}: cycle count");
    for (cycle, (c, s)) in cl.iter().zip(sv.iter()).enumerate() {
        for (k, v) in c {
            match s.get(k) {
                Some(sv_v) if norm_hex(sv_v) == norm_hex(v) => {}
                Some(sv_v) => panic!(
                    "{name}: divergence cycle {cycle} signal {k}: CL={} SV={}",
                    norm_hex(v),
                    norm_hex(sv_v)
                ),
                None => panic!(
                    "{name}: divergence cycle {cycle} signal {k}: CL={} SV=<missing>",
                    norm_hex(v)
                ),
            }
        }
    }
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

#[cl_pure]
pub mod pure {
    use super::{Next, PendingBatch};

    pub fn batch_len(batch: &PendingBatch<u64, 3>) -> usize {
        batch.len()
    }

    pub fn next_digest(n: &Next<u64>) -> u64 {
        if n.valid() {
            n.peek().wrapping_add(100)
        } else {
            7
        }
    }
}

// ---- Whole-array batch/next snapshot reads, bare element and
// bare array values, collect::<()>/collect::<Option<()>>.
#[cl_component(synth)]
pub struct IterBatchStage {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = [0u64; 3])]
    pub regs: [u64; 3],
    #[next]
    pub regs_next: [Next<u64>; 3],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 3>; 3],
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl IterBatchStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl IterBatchStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
        self.batch.push(v.wrapping_add(1));
        self.batches[(v % 3) as usize].push(v);
        self.batches[((v + 1) % 3) as usize].push(v.wrapping_add(2));
    }

    #[once]
    pub fn process(&mut self) {
        self.regs_next[0].set(self.total.wrapping_add(1));
        if self.batch.len() % 2 == 0 {
            self.regs_next[1].set(self.total.wrapping_add(50));
        }
        // Whole-array batch iter: per-element snapshots.
        let whole_iter = self
            .batches
            .iter()
            .map(|b| {
                (b.len() as u64)
                    .wrapping_mul(10)
                    .wrapping_add(
                        b.iter()
                            .copied()
                            .fold(0u64, |acc, v| acc.wrapping_add(v)),
                    )
            })
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(3)));
        // Whole-array batch as_slice + slice indexing.
        let slice = self.batches.as_slice();
        let slice_digest = (slice.len() as u64)
            .wrapping_add(slice[1].len() as u64)
            .wrapping_add(
                slice
                    .iter()
                    .map(|b| b.len() as u64)
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(5))),
            )
            .wrapping_add(if slice[2].is_empty() {
                11
            } else {
                slice[2][0]
            });
        // for over whole-array iter, nested entry iter.
        let mut for_digest = 0u64;
        for b in self.batches.iter() {
            for_digest = for_digest.wrapping_add(b.len() as u64);
            for v in b.iter().copied() {
                for_digest = for_digest.wrapping_add(v.wrapping_mul(7));
            }
        }
        // first/last over the batch array; get through as_slice
        // (CL elaborate rejects get() on a pending field).
        let ends = (self.batches.first().unwrap().len() as u64)
            .wrapping_add(
                self.batches
                    .last()
                    .unwrap()
                    .iter()
                    .copied()
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(13))),
            )
            .wrapping_add(self.batches.as_slice().get(1).unwrap().len() as u64)
            .wrapping_add(if self.batches.as_slice().get(9).is_none() {
                17
            } else {
                0
            });
        let dyn_get = if let Some(b) =
            self.batches.as_slice().get((self.total % 5) as usize)
        {
            b.len() as u64
        } else {
            19
        };
        // Bare batch-array element as a value.
        let b1 = &self.batches[1];
        let bare_elem = (b1.len() as u64)
            .wrapping_add(pure::batch_len(b1) as u64)
            .wrapping_add(
                b1.iter()
                    .copied()
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(19))),
            );
        // Bare batch array as a value.
        let bs = &self.batches;
        let bare_array = (bs.len() as u64)
            .wrapping_add(bs[0].len() as u64)
            .wrapping_add(
                bs.iter()
                    .map(|b| b.len() as u64)
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(23))),
            );
        // Whole-array next iter/as_slice/first/last + bare array.
        let next_iter = self
            .regs_next
            .iter()
            .map(|n| pure::next_digest(n))
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(29)));
        let next_slice = self.regs_next.as_slice();
        let next_digest = (next_slice.len() as u64)
            .wrapping_add(pure::next_digest(&next_slice[2]))
            .wrapping_add(pure::next_digest(self.regs_next.first().unwrap()))
            .wrapping_add(pure::next_digest(self.regs_next.last().unwrap()))
            .wrapping_add(if self.regs_next.as_slice().get(9).is_none() {
                31
            } else {
                0
            });
        let ns = &self.regs_next;
        let bare_next = (ns.len() as u64)
            .wrapping_add(pure::next_digest(&ns[1]))
            .wrapping_add(
                ns.iter()
                    .map(|n| pure::next_digest(n))
                    .fold(0u64, |acc, v| acc.wrapping_add(v)),
            );
        // collect::<()>: map side effects, items discarded.
        let mut coll_acc = 0u64;
        let _ = self
            .batch
            .iter()
            .copied()
            .map(|v| {
                coll_acc = coll_acc.wrapping_add(v.wrapping_mul(37));
            })
            .collect::<()>();
        // collect::<Option<()>>: None iff any item is None.
        let ok = self
            .batch
            .iter()
            .copied()
            .map(|v| if v < 90 { Some(()) } else { None })
            .collect::<Option<()>>();
        let digest = whole_iter
            .wrapping_add(slice_digest)
            .wrapping_add(for_digest)
            .wrapping_add(ends)
            .wrapping_add(dyn_get)
            .wrapping_add(bare_elem)
            .wrapping_add(bare_array)
            .wrapping_add(next_iter)
            .wrapping_add(next_digest)
            .wrapping_add(bare_next)
            .wrapping_add(coll_acc)
            .wrapping_add(if ok.is_some() { 1000 } else { 2000 })
            .wrapping_add(self.total);
        let _ = self.send.try_call(digest);
    }

    #[commit]
    pub fn apply(&mut self) {
        let drained = self
            .batch
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let d0 = self.batches[0]
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let d1 = self.batches[1]
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let d2 = self.batches[2]
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        self.total = self
            .total
            .wrapping_add(drained)
            .wrapping_add(d0)
            .wrapping_add(d1)
            .wrapping_add(d2);
    }
}

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, cl_pure, Caller, Next, PendingBatch};

#[cl_pure]
pub mod pure {
    use super::{Next, PendingBatch};

    pub fn batch_len(batch: &PendingBatch<u64, 3>) -> usize {
        batch.len()
    }

    pub fn next_digest(n: &Next<u64>) -> u64 {
        if n.valid() {
            n.peek().wrapping_add(100)
        } else {
            7
        }
    }
}

#[cl_component(synth)]
pub struct IterBatchStage {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = [0u64; 3])]
    pub regs: [u64; 3],
    #[next]
    pub regs_next: [Next<u64>; 3],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 3>; 3],
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl IterBatchStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl IterBatchStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
        self.batch.push(v.wrapping_add(1));
        self.batches[(v % 3) as usize].push(v);
        self.batches[((v + 1) % 3) as usize].push(v.wrapping_add(2));
    }

    #[once]
    pub fn process(&mut self) {
        self.regs_next[0].set(self.total.wrapping_add(1));
        if self.batch.len() % 2 == 0 {
            self.regs_next[1].set(self.total.wrapping_add(50));
        }
        let whole_iter = self
            .batches
            .iter()
            .map(|b| {
                (b.len() as u64)
                    .wrapping_mul(10)
                    .wrapping_add(
                        b.iter()
                            .copied()
                            .fold(0u64, |acc, v| acc.wrapping_add(v)),
                    )
            })
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(3)));
        let slice = self.batches.as_slice();
        let slice_digest = (slice.len() as u64)
            .wrapping_add(slice[1].len() as u64)
            .wrapping_add(
                slice
                    .iter()
                    .map(|b| b.len() as u64)
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(5))),
            )
            .wrapping_add(if slice[2].is_empty() {
                11
            } else {
                slice[2][0]
            });
        let mut for_digest = 0u64;
        for b in self.batches.iter() {
            for_digest = for_digest.wrapping_add(b.len() as u64);
            for v in b.iter().copied() {
                for_digest = for_digest.wrapping_add(v.wrapping_mul(7));
            }
        }
        let ends = (self.batches.first().unwrap().len() as u64)
            .wrapping_add(
                self.batches
                    .last()
                    .unwrap()
                    .iter()
                    .copied()
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(13))),
            )
            .wrapping_add(self.batches.as_slice().get(1).unwrap().len() as u64)
            .wrapping_add(if self.batches.as_slice().get(9).is_none() {
                17
            } else {
                0
            });
        let dyn_get = if let Some(b) =
            self.batches.as_slice().get((self.total % 5) as usize)
        {
            b.len() as u64
        } else {
            19
        };
        let b1 = &self.batches[1];
        let bare_elem = (b1.len() as u64)
            .wrapping_add(pure::batch_len(b1) as u64)
            .wrapping_add(
                b1.iter()
                    .copied()
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(19))),
            );
        let bs = &self.batches;
        let bare_array = (bs.len() as u64)
            .wrapping_add(bs[0].len() as u64)
            .wrapping_add(
                bs.iter()
                    .map(|b| b.len() as u64)
                    .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(23))),
            );
        let next_iter = self
            .regs_next
            .iter()
            .map(|n| pure::next_digest(n))
            .fold(0u64, |acc, v| acc.wrapping_add(v.wrapping_mul(29)));
        let next_slice = self.regs_next.as_slice();
        let next_digest = (next_slice.len() as u64)
            .wrapping_add(pure::next_digest(&next_slice[2]))
            .wrapping_add(pure::next_digest(self.regs_next.first().unwrap()))
            .wrapping_add(pure::next_digest(self.regs_next.last().unwrap()))
            .wrapping_add(if self.regs_next.as_slice().get(9).is_none() {
                31
            } else {
                0
            });
        let ns = &self.regs_next;
        let bare_next = (ns.len() as u64)
            .wrapping_add(pure::next_digest(&ns[1]))
            .wrapping_add(
                ns.iter()
                    .map(|n| pure::next_digest(n))
                    .fold(0u64, |acc, v| acc.wrapping_add(v)),
            );
        let mut coll_acc = 0u64;
        let _ = self
            .batch
            .iter()
            .copied()
            .map(|v| {
                coll_acc = coll_acc.wrapping_add(v.wrapping_mul(37));
            })
            .collect::<()>();
        let ok = self
            .batch
            .iter()
            .copied()
            .map(|v| if v < 90 { Some(()) } else { None })
            .collect::<Option<()>>();
        let digest = whole_iter
            .wrapping_add(slice_digest)
            .wrapping_add(for_digest)
            .wrapping_add(ends)
            .wrapping_add(dyn_get)
            .wrapping_add(bare_elem)
            .wrapping_add(bare_array)
            .wrapping_add(next_iter)
            .wrapping_add(next_digest)
            .wrapping_add(bare_next)
            .wrapping_add(coll_acc)
            .wrapping_add(if ok.is_some() { 1000 } else { 2000 })
            .wrapping_add(self.total);
        let _ = self.send.try_call(digest);
    }

    #[commit]
    pub fn apply(&mut self) {
        let drained = self
            .batch
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let d0 = self.batches[0]
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let d1 = self.batches[1]
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        let d2 = self.batches[2]
            .drain()
            .fold(0u64, |acc, v| acc.wrapping_add(v));
        self.total = self
            .total
            .wrapping_add(drained)
            .wrapping_add(d0)
            .wrapping_add(d1)
            .wrapping_add(d2);
    }
}
"#;

#[test]
fn equiv_p5_iter_batch() {
    let seed = 0x5A17_0001u64;
    let mut rng = Rng::new(seed);
    let directed: [u64; 12] = [0, 1, 2, 3, 4, 5, 21, 41, 50, 89, 99, 7];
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
    let comp = sim.add(IterBatchStage::construct());
    let sink = sim.add(U64Sink::construct());
    bind(&mut comp.borrow_mut().send, &sink, U64Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &comp, IterBatchStage::recv_ref());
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
        obs_put(&mut o, "total_q", comp.borrow().total as u128);
        cl.push(o);
    }
    let emitted = emit(
        &[SourceFile::new("p5_iter_batch.rs", SRC)],
        &EmitConfig::new("IterBatchStage"),
    )
    .unwrap_or_else(|e| panic!("IterBatchStage emission failed: {e}"));
    for shape in [
        "batch-array-iter",
        "batch-array-as-slice",
        "batch-array-first-last",
        "batch-element-snapshot",
        "batch-array-snapshot",
        "next-array-iter",
        "next-array-as-slice",
        "next-array-first-last",
        "next-array-snapshot",
        "iter-collect-unit",
        "iter-collect-option-unit",
    ] {
        assert!(
            emitted.shapes.contains(shape),
            "missing shape {shape}: {:?}",
            emitted.shapes
        );
    }
    let probes: Vec<Probe> = vec![("total_q".into(), "dut.total_q".into(), 64)];
    let mut verilator_status = "skip";
    if let Some(obs) = run_tool("p5_iter_batch", &emitted, &stim, &probes, false) {
        compare("p5_iter_batch", &cl, &obs);
        verilator_status = "ok";
    }
    let mut icarus_status = "skip";
    if let Some(obs) = run_tool("p5_iter_batch", &emitted, &stim, &probes, true) {
        compare("p5_iter_batch (icarus)", &cl, &obs);
        icarus_status = "ok";
    }
    eprintln!(
        "equiv p5_iter_batch: {} cycles seed={seed:#x} verilator={verilator_status} icarus={icarus_status} shapes={}",
        stim.len(),
        emitted.shapes.len()
    );
}

// ---------------- collect array/batch (emitter bounded form) --

const COLLECT_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, PendingBatch};

#[cl_component(synth)]
pub struct CollectStage {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl CollectStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CollectStage {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[callee]
    pub fn run(&mut self, op: u32) -> u64 {
        match op {
            0 => {
                let a: [u64; 2] = self.batch.iter().copied().collect();
                a[0].wrapping_add(a[1].wrapping_mul(3))
            }
            1 => {
                let b = self
                    .batch
                    .iter()
                    .copied()
                    .collect::<PendingBatch<u64, 1>>();
                (b.len() as u64).wrapping_add(
                    b.iter()
                        .copied()
                        .fold(0u64, |acc, v| acc.wrapping_add(v)),
                )
            }
            2 => {
                let a = (0u64..3).collect::<[u64; 3]>();
                a[0].wrapping_add(a[1]).wrapping_add(a[2])
            }
            _ => {
                let b: PendingBatch<u64, 4> =
                    self.batch.drain().collect();
                b.len() as u64
            }
        }
    }
}
"#;

const COLLECT_TB: &str = r#"
`timescale 1ns/1ps
module tb;
    logic clk; logic rst;
    logic push_valid; logic push_ready; logic [63:0] push_arg;
    logic run_valid; logic run_ready; logic [31:0] run_arg; logic [63:0] run_ret;
    CollectStage dut (
        .clk(clk), .rst(rst),
        .push_valid(push_valid), .push_ready(push_ready),
        .push_arg(push_arg),
        .run_valid(run_valid), .run_ready(run_ready),
        .run_arg(run_arg), .run_ret(run_ret)
    );
    integer case_id;
    task automatic step;
        begin
            @(posedge clk); #1;
            push_valid = 0; run_valid = 0;
            @(negedge clk);
        end
    endtask
    task automatic push(input [63:0] v);
        begin
            push_arg = v; push_valid = 1;
            step;
        end
    endtask
    task automatic run_op(input [31:0] op);
        begin
            run_arg = op; run_valid = 1;
            #1 $display("RET %h", run_ret);
            step;
        end
    endtask
    initial begin
        if (!$value$plusargs("CASE=%d", case_id)) case_id = 0;
        clk = 0; rst = 1;
        push_valid = 0; run_valid = 0;
        push_arg = 0; run_arg = 0;
        @(posedge clk); @(negedge clk); rst = 0;
        case (case_id)
            0: begin push(10); run_op(0); end          // array collect count 1 != 2
            1: begin push(10); push(20); run_op(0); end // exact (ok, ret 70)
            2: begin push(10); push(20); run_op(1); end // batch collect count 2 > 1
            3: begin push(10); run_op(1); end           // fits (ok, ret 11)
            4: run_op(2);                               // range collect (ok, ret 3)
            5: begin push(1); push(2); push(3); run_op(3); end // drain collect (ok)
            default: begin end
        endcase
        $display("DONE");
        $finish;
    end
    always #5 clk = ~clk;
endmodule
"#;

#[test]
fn p5_collect_array_batch_faults() {
    let cfg = EmitConfig::new("CollectStage").order_before("push", "run");
    let emitted = emit(&[SourceFile::new("collect.rs", COLLECT_SRC)], &cfg)
        .unwrap_or_else(|e| panic!("CollectStage emission failed: {e}"));
    for shape in ["iter-collect-array", "iter-collect-batch", "fault-assertion-collect-len"] {
        assert!(
            emitted.shapes.contains(shape),
            "missing shape {shape}: {:?}",
            emitted.shapes
        );
    }
    let verilator = match find_tool("RATCHET_SV_VERILATOR", "verilator") {
        Some(v) => v,
        None => {
            eprintln!("SKIP p5_collect: Verilator not found; fault cases not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator absent");
            return;
        }
    };
    let dir = work_dir("p5-collect");
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), COLLECT_TB).unwrap();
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
        "p5_collect verilator build failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    // (case, expected fault label / expected RET hex)
    let cases: &[(u32, Option<&str>, Option<&str>)] = &[
        (0, Some("[collect_len]"), None),
        (1, None, Some("RET 0000000000000046")),
        (2, Some("[collect_len]"), None),
        (3, None, Some("RET 000000000000000b")),
        (4, None, Some("RET 0000000000000003")),
        (5, None, Some("RET 0000000000000003")),
    ];
    for (case, label, ret) in cases {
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
                run.status.success()
                    && text.contains("DONE")
                    && ret.is_none_or(|r| text.contains(r)),
                "case {case}: expected clean completion ret={ret:?}, status={} output:\n{text}",
                run.status
            ),
        }
    }
    eprintln!("p5_collect: {} cases verilator=ok", cases.len());
}

// ---------------- named rejections ----------------

fn stage_src(body: &str) -> String {
    format!(
        r#"
use ratchet::{{cl_component, cl_impl, Next, PendingBatch}};
#[cl_component(synth)]
pub struct ErrStage {{
    #[state(default = [0u64; 3])]
    pub regs: [u64; 3],
    #[next]
    pub regs_next: [Next<u64>; 3],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 3>; 3],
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
    pub fn apply(&mut self) {{
        for _v in self.batch.drain() {{}}
        for _v in self.batches[0].drain() {{}}
        for _v in self.batches[1].drain() {{}}
        for _v in self.batches[2].drain() {{}}
    }}
}}
"#
    )
}

#[test]
fn p5_named_rejections() {
    // sum/product: not CL-admitted, rejected matching CL.
    for (body, needle) in [
        ("self.batch.iter().copied().sum()", "sum() is not CL-admitted"),
        (
            "self.batch.iter().copied().product()",
            "product() is not CL-admitted",
        ),
        ("(0u64..4).sum()", "sum() is not CL-admitted"),
        // collect heap / unbounded / mismatched targets.
        (
            "self.batch.iter().copied().collect::<Vec<u64>>().len() as u64",
            "collect() into Vec is not CL-admitted",
        ),
        (
            "let _c = self.batch.iter().copied().collect(); 0",
            "collect() needs a bounded target",
        ),
        (
            "let a: [u64; 2] = self.batch.iter().copied().collect::<[u64; 3]>(); a[0]",
            "does not match the expected type",
        ),
        (
            "let a: [Option<u64>; 2] = self.batch.iter().copied().collect(); a[0].unwrap_or(0)",
            "element types must match",
        ),
        (
            "self.batch.iter().copied().collect::<Option<()>>().is_some() as u64",
            "needs Option<()> items",
        ),
        // Method on batch/next array without an element index.
        (
            "self.batches.push(x); 0",
            "push() on array batch field batches without an element index",
        ),
        (
            "self.batches.drain().count() as u64",
            "drain() on array batch field batches without an element index",
        ),
        (
            "self.regs_next.set(x); 0",
            "set() on array next field regs_next without an element index",
        ),
        (
            "self.regs_next.peek()",
            "peek() on array next field regs_next without an element index",
        ),
        // &mut bare element in value position: snapshot would
        // drop writes.
        (
            "let b = &mut self.batches[1]; b.push(x); b.len() as u64",
            "&mut batches in value position",
        ),
    ] {
        let e = match emit(
            &[SourceFile::new("err.rs", &stage_src(body))],
            &EmitConfig::new("ErrStage").order_before("push", "run"),
        ) {
            Ok(_) => panic!("emission unexpectedly succeeded: {body}"),
            Err(e) => e.0,
        };
        assert!(e.contains(needle), "{body}: expected {needle:?} in {e:?}");
    }
}

#[test]
fn p5_whole_array_get_emitter() {
    // Whole-array get() snapshots per element in the emitter;
    // it is not in the equivalence fixture because CL
    // elaboration rejects get() on a #[pending] field (the
    // summary derivation charges it as a Poison get), so the
    // CL-admitted spelling is as_slice().get(i).
    let src = stage_src(
        "(self.batches.get(1).unwrap().len() as u64) \
         .wrapping_add(if self.batches.get(9).is_none() { 3 } else { 0 }) \
         .wrapping_add(self.regs_next.get(1).unwrap().valid() as u64) \
         .wrapping_add(if self.regs_next.get(x as usize).is_none() { 5 } else { 0 })",
    );
    let emitted = emit(
        &[SourceFile::new("get.rs", &src)],
        &EmitConfig::new("ErrStage").order_before("push", "run"),
    )
    .unwrap_or_else(|e| panic!("whole-array get emission failed: {e}"));
    for shape in ["batch-array-get", "next-array-get"] {
        assert!(
            emitted.shapes.contains(shape),
            "missing shape {shape}: {:?}",
            emitted.shapes
        );
    }
}


#[test]
fn p5_zero_array_whole_reads_emit() {
    let src = r#"
use ratchet::{cl_component, cl_impl, Next, PendingBatch};
#[cl_component(synth)]
pub struct ZeroWholeStage {
    #[state(default = [0u64; 0])]
    pub regs: [u64; 0],
    #[next]
    pub regs_next: [Next<u64>; 0],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 2>; 0],
}
impl ZeroWholeStage { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl ZeroWholeStage {
    #[callee]
    pub fn run(&mut self, x: u64) -> u64 {
        (self.batches.iter().count() as u64)
            .wrapping_add(self.batches.as_slice().len() as u64)
            .wrapping_add(if self.batches.first().is_none() { 1 } else { 0 })
            .wrapping_add(if self.batches.last().is_none() { 2 } else { 0 })
            .wrapping_add(if self.batches.get(x as usize).is_none() { 4 } else { 0 })
            .wrapping_add(self.regs_next.iter().count() as u64)
            .wrapping_add(self.regs_next.as_slice().len() as u64)
            .wrapping_add(if self.regs_next.first().is_none() { 8 } else { 0 })
            .wrapping_add(if self.regs_next.get(x as usize).is_none() { 16 } else { 0 })
    }
}
"#;
    emit(
        &[SourceFile::new("zero.rs", src)],
        &EmitConfig::new("ZeroWholeStage"),
    )
    .unwrap_or_else(|e| panic!("zero whole-array emission failed: {e}"));
}
