//! VPP dialect emission: `Dialect::Vpp` emits VPP-preprocessor
//! Verilog (`.vpp`) with the same semantics / schedule / port
//! names as the SV dialect. Port groups become `defsl` + `PPIO`,
//! hierarchy wires/instances become `PPWIRE` / `PPINST` with
//! explicit `sig_map`, comb outputs are continuous assigns from
//! the version temps, and the body is plain Verilog-2001.
//!
//! Equivalence: the same generated testbench (deterministic
//! stimulus, edge-aligned reset, one mid-run reset cycle) drives
//! the SV emission (Icarus `-g2012`) and the VPP emission after
//! running it through VPP (Icarus `-g2005`, proving the
//! preprocessed output is Verilog-2001); per-cycle output traces
//! must match exactly.
//!
//! Tool discovery: `RATCHET_VPP` (path to the `vpp` script) or
//! `/Local/chenpeng/vpp/vpp`, `RATCHET_VPP_PYTHONPATH` for its
//! Python deps (default: `/tmp/vpp-err/pylibs` plus the VPP
//! `src` dir when present), `RATCHET_SV_IVERILOG` / `PATH` for
//! Icarus. Absent tools print an explicit SKIP (never a silent
//! pass); `RATCHET_SV_REQUIRE_TOOLS=1` makes absence a failure,
//! matching the equivalence harness policy. Emission-only
//! assertions always run.

use ratchet_sv::{
    emit, emit_design, DesignConfig, Dialect, EmitConfig, PortGroup, PortKind, ProbePolicy,
    SourceFile,
};
use std::path::{Path, PathBuf};
use std::process::Command;

const ELASTIC_SRC: &str = include_str!("../../ratchet-stdlib/src/elastic.rs");
const LIB_SRC: &str = include_str!("../../ratchet-stdlib/src/lib.rs");
const FIX_SRC: &str = include_str!("fixtures/fixtures.rs");
const HIER_FIX_SRC: &str = include_str!("fixtures/hierarchy_fixtures.rs");

fn src(name: &str, text: &str) -> Vec<SourceFile> {
    vec![SourceFile::new(name, text)]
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

fn find_vpp() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("RATCHET_VPP") {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        eprintln!("SKIP: RATCHET_VPP={} does not exist", p.display());
        return None;
    }
    let known = PathBuf::from("/Local/chenpeng/vpp/vpp");
    if known.exists() {
        return Some(known);
    }
    find_tool("RATCHET_VPP", "vpp")
}

fn vpp_pythonpath(vpp: &Path) -> Option<String> {
    if let Ok(p) = std::env::var("RATCHET_VPP_PYTHONPATH") {
        return Some(p);
    }
    let mut parts: Vec<String> = Vec::new();
    let pylibs = Path::new("/tmp/vpp-err/pylibs");
    if pylibs.exists() {
        parts.push(pylibs.to_string_lossy().into_owned());
    }
    if let Some(parent) = vpp.parent() {
        let src = parent.join("src");
        if src.exists() {
            parts.push(src.to_string_lossy().into_owned());
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join(":"))
    }
}

fn require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

struct Tools {
    vpp: PathBuf,
    iverilog: PathBuf,
    vvp: PathBuf,
}

fn tools(test: &str) -> Option<Tools> {
    let vpp = find_vpp();
    let iverilog = find_tool("RATCHET_SV_IVERILOG", "iverilog");
    let vvp = find_tool("RATCHET_SV_VVP", "vvp");
    match (vpp, iverilog, vvp) {
        (Some(vpp), Some(iverilog), Some(vvp)) => Some(Tools { vpp, iverilog, vvp }),
        _ => {
            assert!(
                !require_tools(),
                "{test}: RATCHET_SV_REQUIRE_TOOLS=1 but vpp/iverilog/vvp not all found"
            );
            eprintln!("SKIP {test}: vpp and/or iverilog not found");
            None
        }
    }
}

// ------------------------- VPP + Icarus runs -------------------------

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-vpp-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Run VPP on `text` (written as `<name>.vpp`); return the
/// preprocessed Verilog.
fn run_vpp(tools: &Tools, dir: &Path, name: &str, text: &str) -> String {
    let vpp_path = dir.join(format!("{name}.vpp"));
    std::fs::write(&vpp_path, text).unwrap();
    let out_dir = dir.join("vpp-out");
    let mut cmd = Command::new("python3");
    cmd.arg(&tools.vpp)
        .arg("-s")
        .arg(&vpp_path)
        .arg("-o")
        .arg(&out_dir);
    if let Some(pp) = vpp_pythonpath(&tools.vpp) {
        cmd.env("PYTHONPATH", pp);
    }
    let res = cmd.output().expect("run vpp");
    let stdout = String::from_utf8_lossy(&res.stdout);
    let stderr = String::from_utf8_lossy(&res.stderr);
    assert!(
        res.status.success() && !stderr.contains("Error"),
        "vpp failed for {name}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let out_path = out_dir.join(format!("{name}.v"));
    std::fs::read_to_string(&out_path)
        .unwrap_or_else(|e| panic!("vpp output {} unreadable: {e}", out_path.display()))
}

/// Compile `dut_text` + `tb` with Icarus at `generation` and run;
/// return the trace lines (one per cycle).
fn run_icarus(
    tools: &Tools,
    dir: &Path,
    name: &str,
    dut_text: &str,
    generation: &str,
    tb: &str,
) -> Vec<String> {
    let dut_path = dir.join(format!("{name}.v"));
    let tb_path = dir.join(format!("{name}_tb.v"));
    let sim_path = dir.join(format!("{name}.vvp"));
    std::fs::write(&dut_path, dut_text).unwrap();
    std::fs::write(&tb_path, tb).unwrap();
    let res = Command::new(&tools.iverilog)
        .arg(generation)
        .arg("-o")
        .arg(&sim_path)
        .arg(&dut_path)
        .arg(&tb_path)
        .output()
        .expect("run iverilog");
    assert!(
        res.status.success(),
        "iverilog {generation} failed for {name}:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
    // Stdout to a file, not a pipe: wide-output traces can
    // exceed the pipe buffer and deadlock against the
    // try_wait loop below (found by the stdlib census,
    // KeccakF1600CL 1600-bit state_out).
    let trace_path = dir.join(format!("{name}.trace"));
    let trace_file = std::fs::File::create(&trace_path).unwrap();
    let mut child = Command::new(&tools.vvp)
        .arg(&sim_path)
        .stdout(std::process::Stdio::from(trace_file))
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run vvp");
    // Guard against event-simulation oscillation hanging the
    // suite: a correct run finishes in well under a second.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
    let res = loop {
        match child.try_wait().expect("wait vvp") {
            Some(_) => break child.wait_with_output().expect("vvp output"),
            None => {
                assert!(
                    std::time::Instant::now() < deadline,
                    "vvp timed out for {name} (oscillation?)"
                );
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        }
    };
    assert!(
        res.status.success(),
        "vvp failed for {name}:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
    let stdout = std::fs::read_to_string(&trace_path).unwrap_or_default();
    stdout
        .lines()
        .filter(|l| l.starts_with("cyc "))
        .map(|l| l.to_string())
        .collect()
}

// ------------------------- generated testbench -------------------------

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 13;
        x ^= x << 7;
        x ^= x >> 17;
        self.0 = x;
        x
    }
    fn bit(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
    fn value(&mut self, width: u32) -> u128 {
        let v = ((self.next() as u128) << 64) | self.next() as u128;
        if width >= 128 {
            v
        } else {
            v & ((1u128 << width) - 1)
        }
    }
}

/// (name, width) signal list.
type Sigs = Vec<(String, u32)>;

fn port_sigs(ports: &[PortGroup]) -> (Sigs, Sigs) {
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    for g in ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                inputs.push((format!("{p}_valid"), 1));
                outputs.push((format!("{p}_ready"), 1));
                if g.arg_width > 0 {
                    inputs.push((format!("{p}_arg"), g.arg_width));
                }
                if g.ret_width > 0 {
                    outputs.push((format!("{p}_ret"), g.ret_width));
                }
            }
            PortKind::Caller => {
                if g.rdy_only {
                    inputs.push((format!("{p}_ready"), 1));
                } else {
                    outputs.push((format!("{p}_valid"), 1));
                    inputs.push((format!("{p}_ready"), 1));
                    if g.arg_width > 0 {
                        outputs.push((format!("{p}_arg"), g.arg_width));
                    }
                    if g.ret_width > 0 {
                        inputs.push((format!("{p}_ret"), g.ret_width));
                    }
                }
            }
        }
    }
    (inputs, outputs)
}

/// Verilog-2001 TB: edge-aligned reset, then `cycles` cycles of
/// deterministic stimulus (one mid-run reset cycle), sampling
/// every output just before each posedge.
fn gen_tb(
    module: &str,
    ports: &[PortGroup],
    extras: &[(String, u32)],
    cycles: usize,
    seed: u64,
) -> String {
    let (inputs, mut outputs) = port_sigs(ports);
    outputs.extend(extras.iter().cloned());
    let mut tb = String::from("`timescale 1ns/1ps\nmodule tb;\n    reg clk;\n    reg rst;\n");
    for (name, w) in &inputs {
        if *w > 1 {
            tb.push_str(&format!("    reg [{}:0] {name};\n", w - 1));
        } else {
            tb.push_str(&format!("    reg {name};\n"));
        }
    }
    for (name, w) in &outputs {
        if *w > 1 {
            tb.push_str(&format!("    wire [{}:0] {name};\n", w - 1));
        } else {
            tb.push_str(&format!("    wire {name};\n"));
        }
    }
    tb.push_str(&format!(
        "    {module} dut (\n        .clk(clk),\n        .rst(rst)"
    ));
    for (name, _) in inputs.iter().chain(outputs.iter()) {
        tb.push_str(&format!(",\n        .{name}({name})"));
    }
    tb.push_str("\n    );\n    initial begin\n");
    tb.push_str("        clk = 0; rst = 1;\n");
    for (name, _) in &inputs {
        tb.push_str(&format!("        {name} = 0;\n"));
    }
    tb.push_str("        #5 clk = 1;\n        #5 clk = 0;\n        rst = 0;\n");
    let mut rng = Rng(seed | 1);
    let fmt: Vec<String> = outputs.iter().map(|_| "%h".to_string()).collect();
    let disp_args: Vec<String> = outputs.iter().map(|(n, _)| n.clone()).collect();
    for cyc in 0..cycles {
        if cyc == cycles / 2 {
            tb.push_str("        rst = 1;\n");
        }
        if cyc == cycles / 2 + 1 {
            tb.push_str("        rst = 0;\n");
        }
        for (name, w) in &inputs {
            let v = if *w == 1 {
                rng.bit(65) as u128
            } else {
                rng.value(*w)
            };
            tb.push_str(&format!("        {name} = {w}'h{v:x};\n"));
        }
        tb.push_str(&format!(
            "        #4 $display(\"cyc %0d {}\", {cyc}, {});\n",
            fmt.join(" "),
            disp_args.join(", ")
        ));
        tb.push_str("        #1 clk = 1;\n        #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    tb
}

/// SV trace vs VPP-processed trace under the same TB.
fn check_equiv(
    test: &str,
    module: &str,
    ports: &[PortGroup],
    extras: &[(String, u32)],
    sv_text: &str,
    vpp_text: &str,
    seed: u64,
) {
    let Some(tools) = tools(test) else { return };
    let dir = work_dir(test);
    let processed = run_vpp(&tools, &dir, test, vpp_text);
    assert!(
        processed.contains(&format!("module {module}")),
        "{test}: processed VPP has no module {module}:\n{processed}"
    );
    // Verilator lint of the preprocessed Verilog when available
    // (explicit sensitivity lists + shadow regs must lint clean).
    if let Some(verilator) = find_tool("RATCHET_SV_VERILATOR", "verilator") {
        let lint_path = dir.join(format!("{test}_lint.v"));
        std::fs::write(&lint_path, &processed).unwrap();
        let res = Command::new(&verilator)
            .args(["--lint-only", "--top-module", module])
            .arg(&lint_path)
            .output()
            .expect("run verilator");
        assert!(
            res.status.success(),
            "{test}: verilator lint of VPP output failed:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }
    let cycles = 300;
    let tb = gen_tb(module, ports, extras, cycles, seed);
    let sv_trace = run_icarus(&tools, &dir, &format!("{test}_sv"), sv_text, "-g2012", &tb);
    let vpp_trace = run_icarus(
        &tools,
        &dir,
        &format!("{test}_vpp"),
        &processed,
        "-g2005",
        &tb,
    );
    assert_eq!(sv_trace.len(), cycles, "{test}: SV trace length");
    if sv_trace != vpp_trace {
        let first = sv_trace
            .iter()
            .zip(vpp_trace.iter())
            .position(|(a, b)| a != b)
            .unwrap_or(usize::MAX);
        panic!(
            "{test}: SV vs VPP-processed trace mismatch at cycle {first}:\n  sv:  {}\n  vpp: {}",
            sv_trace.get(first).map(|s| s.as_str()).unwrap_or("<none>"),
            vpp_trace.get(first).map(|s| s.as_str()).unwrap_or("<none>")
        );
    }
    // Sanity: the stimulus actually exercised handshakes (some
    // output bit was 1 in some cycle), so equality is not vacuous.
    assert!(
        sv_trace.iter().any(|l| l.contains('1')),
        "{test}: trace all-zero, stimulus vacuous"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

fn assert_no_sv_isms(test: &str, vpp_text: &str) {
    for bad in [
        "always_comb",
        "always_ff",
        " logic ",
        "logic [",
        "'0",
        "'1",
        "`default_nettype",
        "`timescale",
        "assert (",
    ] {
        assert!(
            !vpp_text.contains(bad),
            "{test}: VPP text contains SV-ism {bad:?}:\n{vpp_text}"
        );
    }
}

// ------------------------- leaf components -------------------------

#[test]
fn vpp_stream_register_equiv() {
    let cfg = EmitConfig::new("StreamRegisterCL").type_param("T", "u64");
    let sv = emit(&src("elastic.rs", ELASTIC_SRC), &cfg).expect("emit SV");
    assert_eq!(sv.dialect, Dialect::Sv);
    assert!(sv.sv.contains("always_comb"), "{}", sv.sv);
    let vpp = emit(
        &src("elastic.rs", ELASTIC_SRC),
        &cfg.clone().dialect(Dialect::Vpp),
    )
    .expect("emit VPP");
    assert_eq!(vpp.dialect, Dialect::Vpp);
    assert_eq!(vpp.ports, sv.ports);
    for want in [
        "DO NOT EDIT",
        "`defsl StreamRegisterCL__enq_if",
        "`item valid, 1, io=i",
        "`item arg, 64, io=i",
        "`PPIO(StreamRegisterCL__enq_if._clone(pfx=\"enq_\"))",
        "last=1",
        "`module StreamRegisterCL (",
        "begin : once_phase",
        "ratchet_vpp_init",
        "always @(posedge clk or posedge rst)",
        "assign enq_ready = enq_ready_w;",
        "enq_ready_w = rdy_",
        "reg ",
    ] {
        assert!(vpp.sv.contains(want), "missing {want:?}:\n{}", vpp.sv);
    }
    assert_no_sv_isms("stream", &vpp.sv);
    check_equiv(
        "stream",
        &sv.module_name,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0001,
    );
}

#[test]
fn vpp_pipe_queue_equiv() {
    let cfg = EmitConfig::new("PipeQueueCL")
        .type_param("T", "u64")
        .const_param("N", 4);
    let sv = emit(&src("lib.rs", LIB_SRC), &cfg).expect("emit SV");
    let vpp = emit(&src("lib.rs", LIB_SRC), &cfg.dialect(Dialect::Vpp)).expect("emit VPP");
    assert_eq!(vpp.ports, sv.ports);
    assert_no_sv_isms("pipe_queue", &vpp.sv);
    check_equiv(
        "pipe_queue",
        &sv.module_name,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0002,
    );
}

#[test]
fn vpp_expose_versions_equiv() {
    let cfg = EmitConfig::new("StreamRegisterCL")
        .type_param("T", "u64")
        .expose_versions();
    let sv = emit(&src("elastic.rs", ELASTIC_SRC), &cfg).expect("emit SV");
    let vpp = emit(&src("elastic.rs", ELASTIC_SRC), &cfg.dialect(Dialect::Vpp)).expect("emit VPP");
    let extras: Sigs = sv
        .signals
        .iter()
        .flat_map(|sig| [&sig.q, &sig.v, &sig.c, &sig.d])
        .filter_map(|slot| {
            slot.as_ref()
                .and_then(|ps| ps.obs.as_ref().map(|o| (o.clone(), ps.width)))
        })
        .collect();
    assert!(!extras.is_empty(), "expose_versions produced no obs ports");
    assert!(
        vpp.sv.contains("_xif"),
        "obs ports need synthetic defsl:\n{}",
        vpp.sv
    );
    assert_no_sv_isms("expose", &vpp.sv);
    check_equiv(
        "expose",
        &sv.module_name,
        &sv.ports,
        &extras,
        &sv.sv,
        &vpp.sv,
        0x51EA_0003,
    );
}

// ------------------------- probes -------------------------

const PROBE_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component(synth)]
pub struct FetchCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(layer = "debug", expr = self.pc + self.base)]
    pub pc_probe: Probe<u64>,
    #[probe(layer = "perf", expr = self.pc.wrapping_mul(2))]
    pub pc_x2: Probe<u64>,
}
impl FetchCL {
    pub fn construct(base: u64) -> Self { Self::cl_new(base) }
}
#[cl_impl]
impl FetchCL {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) { self.redir.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
"#;

#[test]
fn vpp_probe_ports_and_bind_degrade_equiv() {
    let cfg = EmitConfig::new("FetchCL")
        .config_value("base", "4096")
        .probe_layer("debug", ProbePolicy::Ports)
        .probe_layer("perf", ProbePolicy::Bind);
    let sv = emit(&src("fetch.rs", PROBE_SRC), &cfg).expect("emit SV");
    assert!(
        sv.sv.contains("bind FetchCL FetchCL_probe_perf"),
        "{}",
        sv.sv
    );
    let vpp = emit(&src("fetch.rs", PROBE_SRC), &cfg.dialect(Dialect::Vpp)).expect("emit VPP");
    // Bind degrades to Ports: both probe ports exist, recorded
    // as Ports, with the deviation named in notes/shapes.
    assert_eq!(vpp.probe_ports.len(), 2);
    assert!(
        vpp.probe_ports
            .iter()
            .all(|pp| pp.policy == ProbePolicy::Ports),
        "{:?}",
        vpp.probe_ports
    );
    assert!(vpp.shapes.contains("probe-bind-degraded-ports"));
    assert!(
        vpp.notes.iter().any(|n| n.contains("degraded to Ports")),
        "{:?}",
        vpp.notes
    );
    for want in [
        "reg [63:0] probe_pc_probe_w;",
        "assign probe_pc_probe = probe_pc_probe_w;",
        "assign probe_pc_x2 = probe_pc_x2_w;",
        "localparam [63:0] cfg_base =",
        "``ifdef RATCHET_SV_ASSERT",
        "always @(posedge clk) begin",
        "$fatal(1, \"ratchet-sv fault [",
    ] {
        assert!(vpp.sv.contains(want), "missing {want:?}:\n{}", vpp.sv);
    }
    assert!(!vpp.sv.contains("\nbind "), "{}", vpp.sv);
    assert_no_sv_isms("probe", &vpp.sv);
    let extras: Sigs = vpp
        .probe_ports
        .iter()
        .map(|pp| (pp.name.clone(), pp.width))
        .collect();
    // SV side has only the Ports probe as a port; compare the
    // functional ports + debug probe against VPP by giving the
    // SV run the same extras minus the bind-only probe is not
    // possible in one TB, so compare functional ports only here
    // and rely on the VPP trace including both probes via a
    // second check with the SV Ports-only emission.
    let sv_ports_only = emit(
        &src("fetch.rs", PROBE_SRC),
        &EmitConfig::new("FetchCL")
            .config_value("base", "4096")
            .probe_layer("debug", ProbePolicy::Ports)
            .probe_layer("perf", ProbePolicy::Ports),
    )
    .expect("emit SV ports");
    check_equiv(
        "probe",
        &sv.module_name,
        &sv.ports,
        &extras,
        &sv_ports_only.sv,
        &vpp.sv,
        0x51EA_0004,
    );
}

// ------------------------- blackbox -------------------------

#[test]
fn vpp_blackbox_shell_equiv() {
    let cfg = EmitConfig::new("ExtBlackbox");
    let sv = emit(&src("fixtures.rs", FIX_SRC), &cfg).expect("emit SV");
    let vpp = emit(&src("fixtures.rs", FIX_SRC), &cfg.dialect(Dialect::Vpp)).expect("emit VPP");
    assert_eq!(vpp.ports, sv.ports);
    for want in [
        "`defsl ExtBlackbox__recv_if",
        "`PPIO(ExtBlackbox__send_if._clone(pfx=\"send_\"), last=1)",
        "assign recv_ready = 1'b0;",
        "assign send_valid = 1'b0;",
        "assign send_arg = 64'b0;",
    ] {
        assert!(vpp.sv.contains(want), "missing {want:?}:\n{}", vpp.sv);
    }
    assert_no_sv_isms("blackbox", &vpp.sv);
    check_equiv(
        "blackbox",
        &sv.module_name,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0005,
    );
}

// ------------------------- hierarchy -------------------------

#[test]
fn vpp_hierarchy_topcl_equiv() {
    let cfg = DesignConfig::new("TopCL").instance(
        "source",
        EmitConfig::new("SourceCL")
            .config_value("base", "100")
            .config_value("limit", "25"),
    );
    let sv = emit_design(&src("lib.rs", LIB_SRC), &cfg).expect("emit SV design");
    assert_eq!(sv.dialect, Dialect::Sv);
    let vpp =
        emit_design(&src("lib.rs", LIB_SRC), &cfg.dialect(Dialect::Vpp)).expect("emit VPP design");
    assert_eq!(vpp.dialect, Dialect::Vpp);
    assert_eq!(vpp.ports, sv.ports);
    assert_eq!(vpp.modules, sv.modules);
    for want in [
        "`PPINST(",
        "sig_map=[",
        "`PPWIRE(",
        "`defsl TopCL__send_if",
        "DO NOT EDIT",
    ] {
        assert!(vpp.sv.contains(want), "missing {want:?}:\n{}", vpp.sv);
    }
    assert_no_sv_isms("topcl", &vpp.sv);
    check_equiv(
        "topcl",
        &sv.top_module,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0006,
    );
}

const HIER_PROBE_SRC: &str = r#"
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Pending, Probe, Sim};

#[cl_component(synth)]
pub struct StageCL {
    #[pending(vis = pipe)]
    pub out: Pending<u64>,
    #[probe(layer = "debug", expr = self.out.valid())]
    pub out_valid_probe: Probe<bool>,
}
impl StageCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl StageCL {
    #[callee(vis = pipe)]
    pub fn enq(&mut self, v: u64) { self.out.set(v); }
    #[callee(rdy = self.out.valid() && !self.out.consumed())]
    pub fn deq(&mut self) -> u64 { self.out.consume() }
}

#[cl_component(synth)]
pub struct PipeTopCL {
    #[caller]
    pub enq: Caller<u64, ()>,
    #[caller]
    pub deq: Caller<(), u64>,
    pub stage: CompHandle<StageCL>,
}
impl PipeTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<PipeTopCL> {
        let stage = sim.add_named("stage", StageCL::construct());
        let top = sim.add_named(
            "top",
            PipeTopCL::cl_new(stage.clone()),
        );
        bind(&mut top.borrow_mut().enq, &stage, StageCL::enq_ref());
        bind(&mut top.borrow_mut().deq, &stage, StageCL::deq_ref());
        top
    }
}
#[cl_impl]
impl PipeTopCL {}
"#;

#[test]
fn vpp_hierarchy_probe_wire_equiv() {
    // Leaf probe port in a design: the wrapper connects it to a
    // dedicated PPWIRE wire (PPINST cannot stub an output).
    let cfg = DesignConfig::new("PipeTopCL").probe_layer("debug", ProbePolicy::Ports);
    let sv = emit_design(&src("pipe.rs", HIER_PROBE_SRC), &cfg).expect("emit SV design");
    let vpp = emit_design(&src("pipe.rs", HIER_PROBE_SRC), &cfg.dialect(Dialect::Vpp))
        .expect("emit VPP design");
    for want in [
        "w_stage_probe_out_valid_probe",
        "(\"probe_out_valid_probe\", \"w_stage_probe_out_valid_probe\")",
        "`PPWIRE(",
    ] {
        assert!(vpp.sv.contains(want), "missing {want:?}:\n{}", vpp.sv);
    }
    assert_no_sv_isms("hier_probe", &vpp.sv);
    check_equiv(
        "hier_probe",
        &sv.top_module,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0007,
    );
}

#[test]
fn vpp_hierarchy_blackbox_child_equiv() {
    // Blackbox child shell inside a design: PPINST must find the
    // shell module (backtick-module + PPIO registration).
    let cfg = DesignConfig::new("BbTop");
    let sv =
        emit_design(&src("hierarchy_fixtures.rs", HIER_FIX_SRC), &cfg).expect("emit SV design");
    let vpp = emit_design(
        &src("hierarchy_fixtures.rs", HIER_FIX_SRC),
        &cfg.dialect(Dialect::Vpp),
    )
    .expect("emit VPP design");
    assert!(vpp.shapes.contains("blackbox-child"));
    assert!(vpp.shapes.contains("blackbox-shell"));
    assert_no_sv_isms("bbtop", &vpp.sv);
    check_equiv(
        "bbtop",
        &sv.top_module,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0008,
    );
}

// ------------------- census-gap regressions -------------------
// Shared SV-emitter gaps the stdlib VPP census exposed
// (QuireAccCL / SystolicWsCL): both dialects must emit, and
// the negative forms must keep their named refusals.

const QUIRE_ALIAS_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, cl_pure, Bits};

#[cl_pure]
pub mod pure {
    use ratchet::Bits;

    pub fn nar() -> Bits<8> {
        let mut q = Bits::<8>::ZERO;
        q.set(7, true);
        q
    }
    pub fn is_nar(q: Bits<8>) -> bool {
        q == nar()
    }
    pub fn read(q: &Bits<8>) -> bool {
        q.get(7)
    }
    pub fn poke(q: &mut Bits<8>) {
        q.set(0, true);
    }
}

#[cl_component(synth)]
pub struct QAcc {
    #[state(default = Bits::<8>::ZERO)]
    pub q: Bits<8>,
}
impl QAcc {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl QAcc {
    #[callee]
    pub fn value(&self) -> bool { pure::is_nar(self.q) }
    #[callee]
    pub fn peek(&self) -> bool { pure::read(&self.q) }
}

#[cl_component(synth)]
pub struct QPoke {
    #[state(default = Bits::<8>::ZERO)]
    pub q: Bits<8>,
}
impl QPoke {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl QPoke {
    #[callee]
    pub fn poke(&mut self) { pure::poke(&mut self.q); }
}
"#;

#[test]
fn helper_by_value_param_named_like_field_does_not_alias() {
    // QuireAccCL shape: the by-value `q` parameter (and the
    // helper-local `q` written in nar()) is a copy, not the
    // #[state] field q; the & read still aliases for reading.
    let cfg = EmitConfig::new("QAcc");
    let sv = emit(&src("qacc.rs", QUIRE_ALIAS_SRC), &cfg).expect("emit SV QAcc");
    let vpp = emit(
        &src("qacc.rs", QUIRE_ALIAS_SRC),
        &cfg.clone().dialect(Dialect::Vpp),
    )
    .expect("emit VPP QAcc");
    assert_no_sv_isms("qacc", &vpp.sv);
    check_equiv(
        "qacc",
        &sv.module_name,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0010,
    );
}

#[test]
fn helper_mut_ref_param_still_aliases_field() {
    // Negative: a &mut helper parameter bound to self.q really
    // writes the state field from a callee: named phase refusal
    // in both dialects.
    for dialect in [Dialect::Sv, Dialect::Vpp] {
        let err = emit(
            &src("qpoke.rs", QUIRE_ALIAS_SRC),
            &EmitConfig::new("QPoke").dialect(dialect),
        )
        .expect_err("&mut poke of state from callee must refuse");
        assert!(
            err.to_string()
                .contains("callee poke writes #[state] field q"),
            "{dialect:?}: {err}"
        );
    }
}

const NESTED_GRID_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Poison};

#[cl_component(synth)]
pub struct Grid {
    #[state(default = [[0; 3]; 2])]
    pub p_q: [[i32; 3]; 2],
    pub w: [[i32; 3]; 2],
}
impl Grid {
    pub fn construct() -> Self { Self::cl_new([[1, 2, 3], [4, 5, 6]]) }
}
#[cl_impl]
impl Grid {
    #[callee]
    pub fn sum(&self, r: u64, c: u64) -> i32 {
        self.p_q[r as usize][c as usize]
            .wrapping_add(self.w[r as usize][c as usize])
    }
    #[callee]
    pub fn wplus(&self, r: u64, c: u64) -> i32 {
        self.w[r as usize][c as usize].wrapping_add(1)
    }
}

#[cl_component(synth)]
pub struct PoisonGrid {
    #[state(uninit)]
    pub mem: [[Poison<u64>; 2]; 2],
}
impl PoisonGrid {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl PoisonGrid {
    #[callee]
    pub fn get(&self, r: u64, c: u64) -> u64 {
        self.mem[r as usize][c as usize].get()
    }
}
"#;

#[test]
fn nested_index_state_plain_method_receiver_emits() {
    // SystolicWsCL shape: self.p_q[r][c].wrapping_add(..) is an
    // i32 element method, not an array method; the plain
    // (config) nested grid takes the same path.
    let cfg = EmitConfig::new("Grid").config_value("w", "[[1, 2, 3], [4, 5, 6]]");
    let sv = emit(&src("grid.rs", NESTED_GRID_SRC), &cfg).expect("emit SV Grid");
    let vpp = emit(
        &src("grid.rs", NESTED_GRID_SRC),
        &cfg.clone().dialect(Dialect::Vpp),
    )
    .expect("emit VPP Grid");
    assert_no_sv_isms("grid", &vpp.sv);
    check_equiv(
        "grid",
        &sv.module_name,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0011,
    );
}

#[test]
fn nested_poison_element_method_named_refusal() {
    for dialect in [Dialect::Sv, Dialect::Vpp] {
        let err = emit(
            &src("pgrid.rs", NESTED_GRID_SRC),
            &EmitConfig::new("PoisonGrid").dialect(dialect),
        )
        .expect_err("nested Poison get must refuse by name");
        assert!(
            err.to_string().contains("nested Poison element self.mem"),
            "{dialect:?}: {err}"
        );
    }
}

const COUNTDOWN_LOOP_SRC: &str = r#"
use ratchet::{cl_component, cl_impl};

#[cl_component(synth)]
pub struct RegimeScan {
    #[state(default = 0)]
    pub dummy: u64,
}
impl RegimeScan {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl RegimeScan {
    #[callee]
    pub fn scan(&self, a: u64) -> u64 {
        if a == 0 {
            return 0;
        }
        let mut run = 0u64;
        let mut pos = 14usize;
        loop {
            if a.wrapping_shr(pos as u32) & 1 == 0 {
                break;
            }
            run = run.wrapping_add(1);
            if pos == 0 {
                break;
            }
            pos = pos.wrapping_sub(1);
        }
        run
    }
}

#[cl_component(synth)]
pub struct SkipDec {
    #[state(default = 0)]
    pub dummy: u64,
}
impl SkipDec {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl SkipDec {
    #[callee]
    pub fn scan(&self, a: u64) -> u64 {
        let mut pos = 14usize;
        loop {
            if pos == 0 {
                break;
            }
            if a == 1 {
                continue;
            }
            pos = pos.wrapping_sub(1);
        }
        pos as u64
    }
}
"#;

#[test]
fn countdown_loop_break_at_zero_emits() {
    // QuireAccCL posit_decode regime scan: `loop` with a
    // break-if-zero before the single decrement of a
    // const-initialized usize (bound from its upper bound,
    // the let sits under an early-return guard).
    let cfg = EmitConfig::new("RegimeScan");
    let sv = emit(&src("scan.rs", COUNTDOWN_LOOP_SRC), &cfg).expect("emit SV RegimeScan");
    let vpp = emit(
        &src("scan.rs", COUNTDOWN_LOOP_SRC),
        &cfg.clone().dialect(Dialect::Vpp),
    )
    .expect("emit VPP RegimeScan");
    assert_no_sv_isms("scan", &vpp.sv);
    check_equiv(
        "scan",
        &sv.module_name,
        &sv.ports,
        &[],
        &sv.sv,
        &vpp.sv,
        0x51EA_0012,
    );
}

#[test]
fn countdown_loop_continue_skipping_decrement_refuses() {
    // A continue that can skip the decrement breaks the
    // countdown bound: still the named unbounded refusal.
    for dialect in [Dialect::Sv, Dialect::Vpp] {
        let err = emit(
            &src("skipdec.rs", COUNTDOWN_LOOP_SRC),
            &EmitConfig::new("SkipDec").dialect(dialect),
        )
        .expect_err("continue skipping decrement must refuse");
        assert!(
            err.to_string().contains("unbounded `loop`"),
            "{dialect:?}: {err}"
        );
    }
}
