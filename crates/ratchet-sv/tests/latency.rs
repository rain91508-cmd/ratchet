//! Latency unit SV emission: accept/resp port groups with
//! queue + countdown registers; latency-exact under Icarus
//! when available (explicit SKIP otherwise).

use ratchet_sv::{emit, EmitConfig, SourceFile};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl};

#[cl_component(synth)]
pub struct MulCL {
    #[state(default = 0)]
    pub dummy: u64,
}
impl MulCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl MulCL {
    #[latency(3, pipelined)]
    pub fn mul(&self, a: u64, b: u64) -> u64 { a.wrapping_mul(b) }
    #[latency(4, multicycle)]
    pub fn sq(&self, a: u64) -> u64 { a.wrapping_mul(a) }
}
"#;

#[test]
fn latency_emits_queue_and_countdown() {
    let out =
        emit(&[SourceFile::new("mul.rs", SRC)], &EmitConfig::new("MulCL")).expect("emit latency");
    let sv = &out.sv;
    for needle in [
        "mul",
        "mul_resp",
        "mul_resp_valid",
        "__lat_mul_cd",
        "__lat_sq_count",
    ] {
        assert!(sv.contains(needle), "missing {needle} in SV:\n{sv}");
    }
    eprintln!(
        "ports: {:?}",
        out.ports.iter().map(|p| &p.name).collect::<Vec<_>>()
    );
}

#[test]
fn latency_float_body_named_error() {
    let src = SRC.replace(
        "a: u64, b: u64) -> u64 { a.wrapping_mul(b) }",
        "a: f64, b: f64) -> f64 { a / b }",
    );
    let err = emit(
        &[SourceFile::new("mul.rs", &src)],
        &EmitConfig::new("MulCL"),
    )
    .expect_err("float compute without substitution must reject");
    assert!(
        err.to_string().contains("latency_sim_model")
            && err.to_string().contains("autosynth registry"),
        "named refusal names both paths: {err}"
    );
}

#[test]
fn latency_sv_simulation_exact() {
    let out =
        emit(&[SourceFile::new("mul.rs", SRC)], &EmitConfig::new("MulCL")).expect("emit latency");
    let prefix = |name: &str| {
        out.ports
            .iter()
            .find(|p| p.name == name)
            .unwrap_or_else(|| panic!("port {name}"))
            .prefix
            .clone()
    };
    let (mul, mul_rv, mul_resp) = (prefix("mul"), prefix("mul_resp_valid"), prefix("mul_resp"));
    let (sq, sq_rv, sq_resp) = (prefix("sq"), prefix("sq_resp_valid"), prefix("sq_resp"));
    let tb = format!(
        r#"
module tb;
  reg clk = 0, rst = 1;
  reg {mul}_valid = 0; wire {mul}_ready; reg [127:0] {mul}_arg = 0;
  reg {mul_rv}_valid = 1; wire {mul_rv}_ready; wire {mul_rv}_ret;
  reg {mul_resp}_valid = 0; wire {mul_resp}_ready; wire [63:0] {mul_resp}_ret;
  reg {sq}_valid = 0; wire {sq}_ready; reg [63:0] {sq}_arg = 0;
  reg {sq_rv}_valid = 1; wire {sq_rv}_ready; wire {sq_rv}_ret;
  reg {sq_resp}_valid = 0; wire {sq_resp}_ready; wire [63:0] {sq_resp}_ret;
  MulCL dut(.clk(clk), .rst(rst),
    .{mul}_valid({mul}_valid), .{mul}_ready({mul}_ready), .{mul}_arg({mul}_arg),
    .{mul_rv}_valid({mul_rv}_valid), .{mul_rv}_ready({mul_rv}_ready), .{mul_rv}_ret({mul_rv}_ret),
    .{mul_resp}_valid({mul_resp}_valid), .{mul_resp}_ready({mul_resp}_ready), .{mul_resp}_ret({mul_resp}_ret),
    .{sq}_valid({sq}_valid), .{sq}_ready({sq}_ready), .{sq}_arg({sq}_arg),
    .{sq_rv}_valid({sq_rv}_valid), .{sq_rv}_ready({sq_rv}_ready), .{sq_rv}_ret({sq_rv}_ret),
    .{sq_resp}_valid({sq_resp}_valid), .{sq_resp}_ready({sq_resp}_ready), .{sq_resp}_ret({sq_resp}_ret));
  always #5 clk = ~clk;
  task step; begin @(posedge clk); #1; end endtask
  initial begin
    step; rst = 0;
    // cycle 0: accept mul 6*7 (latency 3), sq 9 (latency 4)
    {mul}_valid = 1; {mul}_arg = {{64'd6, 64'd7}};
    {sq}_valid = 1; {sq}_arg = 64'd9;
    #1;
    if (!{mul}_ready) $fatal(1, "mul not ready cycle0");
    if (!{sq}_ready) $fatal(1, "sq not ready cycle0");
    step;
    {mul}_valid = 0; {sq}_valid = 0;
    // cycles 1,2: no resp; sq busy
    repeat (2) begin
      #1;
      if ({mul_rv}_ret) $fatal(1, "mul resp early");
      if ({sq}_ready) $fatal(1, "sq ready while busy");
      step;
    end
    // cycle 3: mul resp 42; sq not yet
    #1;
    if (!{mul_rv}_ret) $fatal(1, "mul resp_valid low cycle3");
    if ({sq_rv}_ret) $fatal(1, "sq resp early cycle3");
    {mul_resp}_valid = 1; #1;
    if (!{mul_resp}_ready) $fatal(1, "mul resp not ready cycle3");
    if ({mul_resp}_ret !== 64'd42) $fatal(1, "mul resp %0d != 42", {mul_resp}_ret);
    step; {mul_resp}_valid = 0;
    // cycle 4: sq resp 81, still busy until collect
    #1;
    if (!{sq_rv}_ret) $fatal(1, "sq resp_valid low cycle4");
    if ({sq}_ready) $fatal(1, "sq ready before collect");
    {sq_resp}_valid = 1; #1;
    if ({sq_resp}_ret !== 64'd81) $fatal(1, "sq resp %0d != 81", {sq_resp}_ret);
    step; {sq_resp}_valid = 0;
    #1;
    if (!{sq}_ready) $fatal(1, "sq not ready after collect");
    $display("LATENCY_SV_OK");
    $finish;
  end
endmodule
"#
    );
    let dir = std::env::temp_dir().join(format!("ratchet-latency-sv-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("dut.sv"), &out.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    // Tool-absent discipline: skip-with-lines when either
    // iverilog or vvp is missing (never assert after skip).
    let tool_ok = |p: &str| {
        std::process::Command::new(p)
            .arg("-V")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    };
    if !tool_ok("iverilog") || !tool_ok("vvp") {
        eprintln!("SKIP: iverilog/vvp not found; latency SV simulation not run");
        return;
    }
    let iverilog = "iverilog";
    let sim = dir.join("sim.vvp");
    let build = std::process::Command::new(iverilog)
        .args(["-g2012", "-o"])
        .arg(&sim)
        .arg(dir.join("dut.sv"))
        .arg(dir.join("tb.sv"))
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "iverilog: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = std::process::Command::new("vvp")
        .arg(&sim)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && stdout.contains("LATENCY_SV_OK"),
        "vvp status {:?} stdout {stdout} stderr {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
}


// ---- float latency simulation model (latency_sim_model) ----

use ratchet_sv::{emit_design, DesignConfig, Dialect};

const FPU_SRC: &str = r#"
use ratchet::{cl_component, cl_impl};

#[cl_component]
pub struct FpuSim {
    #[state(default = 0)]
    pub dummy: u64,
}
impl FpuSim {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl FpuSim {
    #[latency(10, pipelined)]
    pub fn div(&self, a: f64, b: f64) -> f64 { a / b }
    #[latency(20, multicycle)]
    pub fn sqrt(&self, a: f64) -> f64 { a.sqrt() }
}
"#;

#[test]
fn latency_float_sim_model_emits_both_dialects() {
    // Default: plain component refuses, hinting at the opt-in.
    let err = emit(
        &[SourceFile::new("fpu.rs", FPU_SRC)],
        &EmitConfig::new("FpuSim"),
    )
    .expect_err("plain float latency without opt-in must refuse");
    assert!(
        err.to_string().contains("latency_sim_model"),
        "default refusal hints at opt-in: {err}"
    );
    // Opt-in: div10 pipelined / sqrt20 multicycle matches no
    // stdlib contract (FpDivSqrt 57 multicycle), so the
    // NON-SYNTHESIZABLE simulation model emits in both
    // dialects with packed 64-bit f64 ports.
    for dialect in [Dialect::Sv, Dialect::Vpp] {
        let out = emit(
            &[SourceFile::new("fpu.rs", FPU_SRC)],
            &EmitConfig::new("FpuSim")
                .latency_sim_model(true)
                .dialect(dialect),
        )
        .expect("emit float latency sim model");
        for needle in [
            "NON-SYNTHESIZABLE SIMULATION MODEL",
            "$realtobits($bitstoreal(",
            "$sqrt($bitstoreal(",
            "__lat_div_cd",
            "__lat_sqrt_count",
        ] {
            assert!(
                out.sv.contains(needle),
                "{dialect:?} missing {needle}:\n{}",
                out.sv
            );
        }
        assert!(
            out.notes.iter().any(|n| n.starts_with("NON-SYNTHESIZABLE")),
            "{dialect:?} notes flag sim model: {:?}",
            out.notes
        );
        assert!(
            out.shapes.contains("latency-sim-model-float"),
            "{dialect:?} shapes: {:?}",
            out.shapes
        );
        let port = |name: &str| {
            out.ports
                .iter()
                .find(|p| p.name == name)
                .unwrap_or_else(|| panic!("port {name}"))
        };
        assert_eq!(port("div").arg_width, 128);
        assert!(port("div").arg_type.contains("f64"), "{}", port("div").arg_type);
        assert_eq!(port("div_resp").ret_width, 64);
        assert!(port("div_resp").ret_type.contains("f64"));
        assert_eq!(port("sqrt").arg_width, 64);
        assert_eq!(port("sqrt_resp").ret_width, 64);
    }
}

#[test]
fn latency_float_sim_model_design_top() {
    let out = emit_design(
        &[SourceFile::new("fpu.rs", FPU_SRC)],
        &DesignConfig::new("FpuSim").latency_sim_model(true),
    )
    .expect("emit_design plain float-latency top under opt-in");
    assert!(out.sv.contains("NON-SYNTHESIZABLE"), "design header flags sim model");
    assert!(
        out.notes.iter().any(|n| n.starts_with("NON-SYNTHESIZABLE")),
        "design notes: {:?}",
        out.notes
    );
    assert!(out.shapes.contains("latency-sim-model-float"));
}

fn float_latency_src(ty: &str, cycles: u32, kind: &str, body: &str) -> String {
    format!(
        r#"
use ratchet::{{cl_component, cl_impl}};

#[cl_component]
pub struct F1 {{
    #[state(default = 0)]
    pub dummy: u64,
}}
impl F1 {{
    pub fn construct() -> Self {{ Self::cl_new() }}
}}
#[cl_impl]
impl F1 {{
    #[latency({cycles}, {kind})]
    pub fn f(&self, a: {ty}, b: {ty}) -> {ty} {{ {body} }}
}}
"#
    )
}

#[test]
fn latency_exact_contract_redirects_to_registry() {
    // f64 div 57 multicycle == FpDivSqrt64CL exactly: the
    // sim-model opt-in must not bypass the registry path.
    let src = float_latency_src("f64", 57, "multicycle", "a / b");
    let err = emit(
        &[SourceFile::new("f1.rs", &src)],
        &EmitConfig::new("F1").latency_sim_model(true),
    )
    .expect_err("exact contract must redirect to registry");
    assert!(err.to_string().contains("FpDivSqrt64CL"), "{err}");
    assert!(err.to_string().contains("autosynth registry"), "{err}");
    // f32 sqrt 28 multicycle == FpDivSqrt32CL exactly.
    let src = float_latency_src("f32", 28, "multicycle", "a.sqrt()");
    let err = emit(
        &[SourceFile::new("f1.rs", &src)],
        &EmitConfig::new("F1").latency_sim_model(true),
    )
    .expect_err("exact f32 contract must redirect to registry");
    assert!(err.to_string().contains("FpDivSqrt32CL"), "{err}");
    // Same cycles but pipelined is not the stdlib contract:
    // sim model emits.
    let src = float_latency_src("f64", 57, "pipelined", "a / b");
    emit(
        &[SourceFile::new("f1.rs", &src)],
        &EmitConfig::new("F1").latency_sim_model(true),
    )
    .expect("pipelined 57 is not exact contract; sim model emits");
}

#[test]
fn latency_f32_arithmetic_named_refusal_carry_emits() {
    // f32 arithmetic under the opt-in: named refusal (real
    // is double; no double-rounding sim model).
    let src = float_latency_src("f32", 10, "pipelined", "a / b");
    let err = emit(
        &[SourceFile::new("f1.rs", &src)],
        &EmitConfig::new("F1").latency_sim_model(true),
    )
    .expect_err("f32 div sim model must refuse by name");
    assert!(err.to_string().contains("f32"), "{err}");
    // f32 storage/ports/classify carry as packed patterns
    // and do not flag the module non-synthesizable.
    let carry = r#"
use ratchet::{cl_component, cl_impl};

#[cl_component(synth)]
pub struct F32Carry {
    #[state(default = 0.0)]
    pub x: f32,
}
impl F32Carry {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl F32Carry {
    #[callee]
    pub fn get(&self) -> f32 { self.x }
    #[callee]
    pub fn is_nan(&self) -> bool { self.x.is_nan() }
}
"#;
    let err = emit(
        &[SourceFile::new("carry.rs", carry)],
        &EmitConfig::new("F32Carry"),
    )
    .expect_err("f32 without opt-in must refuse");
    assert!(err.to_string().contains("latency_sim_model"), "{err}");
    let out = emit(
        &[SourceFile::new("carry.rs", carry)],
        &EmitConfig::new("F32Carry").latency_sim_model(true),
    )
    .expect("f32 carry emits under opt-in");
    assert!(
        !out.sv.contains("NON-SYNTHESIZABLE"),
        "packed f32 carry is not a sim model:\n{}",
        out.sv
    );
    let get = out.ports.iter().find(|p| p.name == "get").unwrap();
    assert_eq!(get.ret_width, 32);
    assert!(get.ret_type.contains("f32"), "{}", get.ret_type);
}

#[test]
fn latency_float_general_compute_emits() {
    let src = r#"
use ratchet::{cl_component, cl_impl};

#[cl_component]
pub struct Mix {
    #[state(default = 0)]
    pub dummy: u64,
}
impl Mix {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl Mix {
    #[latency(2, pipelined)]
    pub fn mix(&self, a: f64, b: f64) -> f64 {
        let mut x = a;
        x += b;
        x *= 2.0;
        let c = a * b + x - b / 2.0;
        let d = if a < b { c.abs() } else { c.floor() };
        let e = d.min(f64::INFINITY).max(0.0);
        let f = e.ceil() + e.trunc() + e.recip() + e.signum() + e.copysign(a);
        let g = f64::from_bits(f.to_bits());
        let h = (3u64 as f64) + g + 1_000.5;
        if h.is_nan() {
            0.0
        } else if h.is_finite() {
            h.sqrt()
        } else {
            f64::consts::PI
        }
    }
}
"#;
    for dialect in [Dialect::Sv, Dialect::Vpp] {
        let out = emit(
            &[SourceFile::new("mix.rs", src)],
            &EmitConfig::new("Mix")
                .latency_sim_model(true)
                .dialect(dialect),
        )
        .expect("general f64 compute emits");
        for needle in ["$realtobits", "$floor", "$ceil", "$sqrt"] {
            assert!(out.sv.contains(needle), "{dialect:?} missing {needle}");
        }
    }
}

#[test]
fn latency_float_unsupported_named_refusals() {
    for (body, needle) in [
        ("a % b", "float operator %"),
        ("a.sin()", "float method sin()"),
        ("a.mul_add(b, a)", "float method mul_add()"),
        ("(a as u64) as f64", "float cast to"),
        ("(a as f32) as f64", "f32"),
    ] {
        let src = float_latency_src("f64", 2, "pipelined", body);
        let err = emit(
            &[SourceFile::new("f1.rs", &src)],
            &EmitConfig::new("F1").latency_sim_model(true),
        )
        .expect_err("unsupported float form must refuse by name");
        assert!(
            err.to_string().contains(needle),
            "body {body}: {err} (want {needle})"
        );
    }
}

#[test]
fn latency_float_sim_model_simulation_exact() {
    // div 3 pipelined / sqrt 4 multicycle, directed values:
    // 6.0/2.0 = 3.0, then 1.0/0.0 = +inf (pipelined accept
    // next cycle), sqrt(9.0) = 3.0. Exact resp cycles.
    let src = FPU_SRC
        .replace("latency(10, pipelined)", "latency(3, pipelined)")
        .replace("latency(20, multicycle)", "latency(4, multicycle)");
    let out = emit(
        &[SourceFile::new("fpu.rs", &src)],
        &EmitConfig::new("FpuSim").latency_sim_model(true),
    )
    .expect("emit float sim model");
    let prefix = |name: &str| {
        out.ports
            .iter()
            .find(|p| p.name == name)
            .unwrap_or_else(|| panic!("port {name}"))
            .prefix
            .clone()
    };
    let (div, div_rv, div_resp) = (prefix("div"), prefix("div_resp_valid"), prefix("div_resp"));
    let (sq, sq_rv, sq_resp) = (prefix("sqrt"), prefix("sqrt_resp_valid"), prefix("sqrt_resp"));
    let b = |v: f64| format!("64'h{:016x}", v.to_bits());
    let tb = format!(
        r#"
module tb;
  reg clk = 0, rst = 1;
  reg {div}_valid = 0; wire {div}_ready; reg [127:0] {div}_arg = 0;
  reg {div_rv}_valid = 1; wire {div_rv}_ready; wire {div_rv}_ret;
  reg {div_resp}_valid = 0; wire {div_resp}_ready; wire [63:0] {div_resp}_ret;
  reg {sq}_valid = 0; wire {sq}_ready; reg [63:0] {sq}_arg = 0;
  reg {sq_rv}_valid = 1; wire {sq_rv}_ready; wire {sq_rv}_ret;
  reg {sq_resp}_valid = 0; wire {sq_resp}_ready; wire [63:0] {sq_resp}_ret;
  FpuSim dut(.clk(clk), .rst(rst),
    .{div}_valid({div}_valid), .{div}_ready({div}_ready), .{div}_arg({div}_arg),
    .{div_rv}_valid({div_rv}_valid), .{div_rv}_ready({div_rv}_ready), .{div_rv}_ret({div_rv}_ret),
    .{div_resp}_valid({div_resp}_valid), .{div_resp}_ready({div_resp}_ready), .{div_resp}_ret({div_resp}_ret),
    .{sq}_valid({sq}_valid), .{sq}_ready({sq}_ready), .{sq}_arg({sq}_arg),
    .{sq_rv}_valid({sq_rv}_valid), .{sq_rv}_ready({sq_rv}_ready), .{sq_rv}_ret({sq_rv}_ret),
    .{sq_resp}_valid({sq_resp}_valid), .{sq_resp}_ready({sq_resp}_ready), .{sq_resp}_ret({sq_resp}_ret));
  always #5 clk = ~clk;
  task step; begin @(posedge clk); #1; end endtask
  initial begin
    step; rst = 0;
    // cycle 0: accept div 6.0/2.0, sqrt 9.0
    {div}_valid = 1; {div}_arg = {{{}, {}}};
    {sq}_valid = 1; {sq}_arg = {};
    #1;
    if (!{div}_ready) $fatal(1, "div not ready cycle0");
    if (!{sq}_ready) $fatal(1, "sqrt not ready cycle0");
    step;
    // cycle 1: pipelined accept div 1.0/0.0; sqrt busy
    {div}_arg = {{{}, {}}};
    {sq}_valid = 0;
    #1;
    if (!{div}_ready) $fatal(1, "div not ready cycle1 (pipelined)");
    if ({sq}_ready) $fatal(1, "sqrt ready while busy");
    step;
    {div}_valid = 0;
    // cycle 2: no resp yet
    #1;
    if ({div_rv}_ret) $fatal(1, "div resp early cycle2");
    if ({sq_rv}_ret) $fatal(1, "sqrt resp early cycle2");
    step;
    // cycle 3: div resp 3.0
    #1;
    if (!{div_rv}_ret) $fatal(1, "div resp_valid low cycle3");
    {div_resp}_valid = 1; #1;
    if ({div_resp}_ret !== {}) $fatal(1, "div resp %h != 3.0", {div_resp}_ret);
    step; {div_resp}_valid = 0;
    // cycle 4: div resp +inf, sqrt resp 3.0
    #1;
    if (!{div_rv}_ret) $fatal(1, "div resp_valid low cycle4");
    if (!{sq_rv}_ret) $fatal(1, "sqrt resp_valid low cycle4");
    {div_resp}_valid = 1; {sq_resp}_valid = 1; #1;
    if ({div_resp}_ret !== {}) $fatal(1, "div resp %h != +inf", {div_resp}_ret);
    if ({sq_resp}_ret !== {}) $fatal(1, "sqrt resp %h != 3.0", {sq_resp}_ret);
    step; {div_resp}_valid = 0; {sq_resp}_valid = 0;
    #1;
    if (!{sq}_ready) $fatal(1, "sqrt not ready after collect");
    $display("LATENCY_FLOAT_SIM_OK");
    $finish;
  end
endmodule
"#,
        b(6.0),
        b(2.0),
        b(9.0),
        b(1.0),
        b(0.0),
        b(3.0),
        b(f64::INFINITY),
        b(3.0),
    );
    let dir = std::env::temp_dir().join(format!("ratchet-latency-float-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("dut.sv"), &out.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let tool_ok = |p: &str| {
        std::process::Command::new(p)
            .arg("-V")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    };
    if !tool_ok("iverilog") || !tool_ok("vvp") {
        if std::env::var_os("RATCHET_SV_REQUIRE_TOOLS").is_some() {
            panic!("RATCHET_SV_REQUIRE_TOOLS set but iverilog/vvp not found");
        }
        eprintln!("SKIP: iverilog/vvp not found; float latency simulation not run");
        return;
    }
    let sim = dir.join("sim.vvp");
    let build = std::process::Command::new("iverilog")
        .args(["-g2012", "-o"])
        .arg(&sim)
        .arg(dir.join("dut.sv"))
        .arg(dir.join("tb.sv"))
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "iverilog: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = std::process::Command::new("vvp").arg(&sim).output().unwrap();
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && stdout.contains("LATENCY_FLOAT_SIM_OK"),
        "vvp status {:?} stdout {stdout} stderr {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
}
