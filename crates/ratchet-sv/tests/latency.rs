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
    eprintln!("float latency SV error: {err:?}");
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
