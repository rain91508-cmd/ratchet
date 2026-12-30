//! Multi-call expansion: one `#[once]` action calls the same
//! callee several times per cycle (bounded loop / sequential).
//! The emitter expands each static execution instance to its own
//! ready/valid port group — the port array `out_s0..out_sN` in
//! execution order, no caller syntax selecting the index — and
//! clones the callee body per site in the callee module, chained
//! in program order so each site's `ready` sees the previous
//! sites' effects (batch room / slot occupancy). A `rdy()` check
//! is its own ready-only site immediately before its `call` site,
//! so the Nova ICache pattern
//! `for lane { if out.rdy() { out.call(..) } }` expands to
//! rdy/call site pairs and partial acceptance (1 of 2) falls out
//! of the sequential ready chain. Unbounded repetition is a
//! named refusal (no derivable static unroll bound).

use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, PendingBatch, Sim};
use ratchet_sv::{emit, emit_design, DesignConfig, Dialect, EmitConfig, SourceFile};
use std::path::PathBuf;
use std::process::Command;

// ---- model: loop rdy+call into a cap-3 batch sink ----
// Cycle 0: accepts 2 (len 0->2). Cycle 1: accepts 1 (len 2->3,
// partial). Cycle 2+: accepts 0 (full).

#[cl_component(synth)]
pub struct McSink {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 3>,
}
impl McSink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl McSink {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }
}

#[cl_component(synth)]
pub struct McSrc {
    #[caller]
    pub out: Caller<u64, ()>,
    pub sink: CompHandle<McSink>,
    #[state(default = 0)]
    pub base: u64,
    #[next]
    pub base_next: Next<u64>,
    #[state(default = 0)]
    pub accepted: u64,
    #[next]
    pub accepted_next: Next<u64>,
}
impl McSrc {
    pub fn construct(sim: &mut Sim) -> CompHandle<McSrc> {
        let sink = sim.add_named("sink", McSink::construct());
        let top = sim.add_named("top", McSrc::cl_new(sink.clone()));
        bind(&mut top.borrow_mut().out, &sink, McSink::push_ref());
        top
    }
}
#[cl_impl]
impl McSrc {
    #[callee]
    pub fn accepted_count(&self) -> u64 {
        self.accepted
    }
    #[commit]
    pub fn cm(&mut self) {
        if self.base_next.valid() {
            self.base = self.base_next.peek();
        }
        if self.accepted_next.valid() {
            self.accepted = self.accepted_next.peek();
        }
    }
    #[once]
    pub fn up(&mut self) {
        let mut n = 0u64;
        for i in 0..2u64 {
            if self.out.rdy() {
                self.out.call(self.base + i);
                n += 1;
            }
        }
        self.accepted_next.set(n);
        self.base_next.set(self.base + 2);
    }
}

const MODEL_SRC: &str = include_str!("multi_call.rs");

fn model_sources() -> Vec<SourceFile> {
    vec![SourceFile::new("multi_call.rs", MODEL_SRC)]
}

#[test]
fn multi_call_cl_partial_accept() {
    let mut sim = Sim::new();
    let top = McSrc::construct(&mut sim);
    sim.elaborate().expect("elaborate");
    let mut seq = Vec::new();
    for _ in 0..4 {
        sim.tick();
        seq.push(top.borrow().accepted);
    }
    // accepted state lags one commit: tick0 sets next=2, visible
    // after tick1's commit, etc.
    assert_eq!(seq, [0, 2, 1, 0], "partial accept 2,1,0");
    assert_eq!(top.borrow().sink.borrow().batch.len(), 3);
}

#[test]
fn multi_call_expands_to_site_port_array() {
    // Leaf caller: rdy/call pairs per loop iteration.
    // Caller leaf is hierarchy-only (child handle); site array
    // visible in design text: rdy-only s0/s2, call s1/s3.
    let design = emit_design(&model_sources(), &DesignConfig::new("McSrc")).expect("design");
    for want in [
        "out_s0_ready",
        "out_s1_valid",
        "out_s1_arg",
        "out_s2_ready",
        "out_s3_valid",
    ] {
        assert!(design.sv.contains(want), "missing {want}:\n{}", design.sv);
    }
    assert!(!design.sv.contains("out_s0_valid"), "s0 is rdy-only");
    assert!(!design.sv.contains("out_s2_valid"), "s2 is rdy-only");

    // Callee specialized with 4 sites, body cloned per site.
    let sink = emit(
        &model_sources(),
        &EmitConfig::new("McSink").method_sites("push", 4),
    )
    .expect("emit McSink x4");
    let sp: Vec<&str> = sink.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(sp, ["push_s0", "push_s1", "push_s2", "push_s3"]);

    // Hierarchy: method_sites derived from caller instances.
    for d in [Dialect::Sv, Dialect::Vpp] {
        let design = emit_design(&model_sources(), &DesignConfig::new("McSrc").dialect(d))
            .expect("emit_design");
        assert!(
            design.sv.contains("push_s3_ready"),
            "{d:?} missing site 3:\n{}",
            design.sv
        );
        if d == Dialect::Vpp {
            assert!(design.sv.contains("`defsl"), "vpp defsl:\n{}", design.sv);
            assert!(design.sv.contains("`PPINST"), "vpp ppinst:\n{}", design.sv);
        }
    }
}

#[test]
fn multi_call_unbounded_refused_by_name() {
    let src = MODEL_SRC.replace(
        "for i in 0..2u64 {",
        "let mut i = 0u64;\n        while i < self.base {",
    );
    let src = src.replace(
        "n += 1;\n            }",
        "n += 1;\n            }\n            i += 1;",
    );
    for d in [Dialect::Sv, Dialect::Vpp] {
        let err = emit_design(
            &[SourceFile::new("multi_call.rs", &src)],
            &DesignConfig::new("McSrc").dialect(d),
        )
        .unwrap_err();
        assert!(
            err.0.contains("no derivable static unroll bound"),
            "{d:?}: {err}"
        );
    }
}

// ---- SV vs VPP equivalence under Icarus, Verilator lint ----

fn find_tool(env_var: &str, prog: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        return None;
    }
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join(prog))
        .find(|c| c.exists())
}

#[test]
fn multi_call_sv_vpp_equiv_partial_accept() {
    let sv = emit_design(&model_sources(), &DesignConfig::new("McSrc")).expect("sv");
    let vpp = emit_design(
        &model_sources(),
        &DesignConfig::new("McSrc").dialect(Dialect::Vpp),
    )
    .expect("vpp");
    // Top observable: accepted_count query port group.
    assert!(sv.sv.contains("accepted_count"), "query port:\n{}", sv.sv);

    let vpp_bin = std::env::var("RATCHET_VPP")
        .map(PathBuf::from)
        .ok()
        .filter(|p| p.exists())
        .or_else(|| {
            let k = PathBuf::from("/Local/chenpeng/vpp/vpp");
            k.exists().then_some(k)
        })
        .or_else(|| find_tool("RATCHET_VPP", "vpp"));
    let iverilog = find_tool("RATCHET_SV_IVERILOG", "iverilog");
    let vvp = find_tool("RATCHET_SV_VVP", "vvp");
    let (Some(vpp_bin), Some(iverilog), Some(vvp)) = (vpp_bin, iverilog, vvp) else {
        assert!(
            std::env::var("RATCHET_SV_REQUIRE_TOOLS").as_deref() != Ok("1"),
            "tools required but absent"
        );
        eprintln!("SKIP multi_call equiv: vpp/iverilog absent");
        return;
    };

    let dir = std::env::temp_dir().join(format!("ratchet-multi-call-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // Run VPP.
    let vpp_in = dir.join("design.vpp");
    std::fs::write(&vpp_in, &vpp.sv).unwrap();
    let out_dir = dir.join("vpp_out");
    let mut cmd = Command::new("python3");
    cmd.arg(&vpp_bin)
        .arg("-s")
        .arg(&vpp_in)
        .arg("-o")
        .arg(&out_dir);
    let mut pp: Vec<String> = Vec::new();
    if PathBuf::from("/tmp/vpp-err/pylibs").exists() {
        pp.push("/tmp/vpp-err/pylibs".into());
    }
    if let Some(parent) = vpp_bin.parent() {
        let s = parent.join("src");
        if s.exists() {
            pp.push(s.to_string_lossy().into_owned());
        }
    }
    if !pp.is_empty() {
        cmd.env("PYTHONPATH", pp.join(":"));
    }
    let res = cmd.output().expect("run vpp");
    assert!(
        res.status.success(),
        "vpp failed:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
    let processed = std::fs::read_to_string(out_dir.join("design.v")).expect("vpp output");

    // Verilator lint both when available.
    if let Some(verilator) = find_tool("RATCHET_SV_VERILATOR", "verilator") {
        for (name, text) in [("sv", &sv.sv), ("vpp", &processed)] {
            let f = dir.join(format!("{name}_lint.v"));
            std::fs::write(&f, text).unwrap();
            let res = Command::new(&verilator)
                .args(["--lint-only", "--top-module", &sv.top_module])
                .arg(&f)
                .output()
                .expect("verilator");
            assert!(
                res.status.success(),
                "verilator lint {name}:\n{}",
                String::from_utf8_lossy(&res.stderr)
            );
        }
    }

    // TB: drive accepted_count valid, sample ret each cycle.
    // Port prefix discovered from emitted text.
    let prefix = if sv.sv.contains("top_accepted_count_valid") {
        "top_accepted_count"
    } else {
        "accepted_count"
    };
    let tb = format!(
        "`timescale 1ns/1ps\nmodule tb;\n reg clk; reg rst;\n reg {prefix}_valid;\n wire {prefix}_ready;\n wire [63:0] {prefix}_ret;\n {module} dut (.clk(clk), .rst(rst), .{prefix}_valid({prefix}_valid), .{prefix}_ready({prefix}_ready), .{prefix}_ret({prefix}_ret));\n initial begin\n  clk=0; rst=1; {prefix}_valid=1;\n  #5 clk=1; #5 clk=0; rst=0;\n  repeat (6) begin #4 $display(\"acc %0d\", {prefix}_ret); #1 clk=1; #5 clk=0; end\n  $finish;\n end\nendmodule\n",
        module = sv.top_module
    );
    let run = |name: &str, text: &str, gen: &str| -> Vec<String> {
        let f = dir.join(format!("{name}.v"));
        std::fs::write(&f, text).unwrap();
        let tbf = dir.join(format!("{name}_tb.v"));
        std::fs::write(&tbf, &tb).unwrap();
        let exe = dir.join(format!("{name}.vvp"));
        let res = Command::new(&iverilog)
            .args([gen, "-o"])
            .arg(&exe)
            .arg(&f)
            .arg(&tbf)
            .output()
            .expect("iverilog");
        assert!(
            res.status.success(),
            "iverilog {name}:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
        let res = Command::new(&vvp).arg(&exe).output().expect("vvp");
        assert!(res.status.success(), "vvp {name}");
        String::from_utf8_lossy(&res.stdout)
            .lines()
            .filter(|l| l.starts_with("acc "))
            .map(|l| l.to_string())
            .collect()
    };
    let sv_trace = run("sv", &sv.sv, "-g2012");
    let vpp_trace = run("vpp", &processed, "-g2005");
    assert_eq!(sv_trace, vpp_trace, "SV vs VPP trace");
    // Partial acceptance visible: 2 then 1 then 0 (commit lag
    // shifts by a cycle; the multiset/order must show 2 before 1
    // before 0).
    let vals: Vec<i64> = sv_trace
        .iter()
        .map(|l| l.trim_start_matches("acc ").parse().unwrap())
        .collect();
    assert_eq!(vals, [0, 2, 1, 0, 0, 0], "partial accept sequence");
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- sequential calls into a single Pending slot ----
#[cl_component(synth)]
pub struct McSlotSink {
    #[pending(vis = bypass)]
    pub req: ratchet::Pending<u64>,
}
impl McSlotSink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl McSlotSink {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
        }
    }
}
#[cl_component(synth)]
pub struct McSeqSrc {
    #[caller]
    pub out: Caller<u64, ()>,
    pub sink: CompHandle<McSlotSink>,
    #[state(default = 0)]
    pub accepted: u64,
    #[next]
    pub accepted_next: Next<u64>,
}
impl McSeqSrc {
    pub fn construct(sim: &mut Sim) -> CompHandle<McSeqSrc> {
        let sink = sim.add_named("sink", McSlotSink::construct());
        let top = sim.add_named("top", McSeqSrc::cl_new(sink.clone()));
        bind(&mut top.borrow_mut().out, &sink, McSlotSink::push_ref());
        top
    }
}
#[cl_impl]
impl McSeqSrc {
    #[commit]
    pub fn cm(&mut self) {
        if self.accepted_next.valid() {
            self.accepted = self.accepted_next.peek();
        }
    }
    #[once]
    pub fn up(&mut self) {
        let mut n = 0u64;
        if self.out.try_call(10).is_some() {
            n += 1;
        }
        if self.out.try_call(11).is_some() {
            n += 1;
        }
        self.accepted_next.set(n);
    }
}

#[test]
fn multi_call_sequential_slot_second_not_ready() {
    let mut sim = Sim::new();
    let top = McSeqSrc::construct(&mut sim);
    sim.elaborate().expect("elaborate");
    sim.tick();
    sim.tick();
    // Slot holds one per cycle: first try_call accepts, second
    // sees valid-unconsumed slot, ready low.
    assert_eq!(top.borrow().accepted, 1);
    for d in [Dialect::Sv, Dialect::Vpp] {
        let design = emit_design(&model_sources(), &DesignConfig::new("McSeqSrc").dialect(d))
            .expect("design");
        assert!(design.sv.contains("out_s0_valid"), "{d:?}:\n{}", design.sv);
        assert!(design.sv.contains("out_s1_valid"), "{d:?}:\n{}", design.sv);
        assert!(design.sv.contains("push_s1_ready"), "{d:?}:\n{}", design.sv);
    }
}
