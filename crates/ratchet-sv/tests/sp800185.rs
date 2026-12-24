//! CL-versus-emitted-SV check for the synth-marked SP 800-185 encoder.
use ratchet::{Caller, Sim, bind};
use ratchet_stdlib::cshake_kmac::{EncodedInteger, Sp800185EncodeCL};
use ratchet_sv::{EmitConfig, PortKind, SourceFile, emit};
use std::path::PathBuf;
use std::process::Command;

const ENCODER_SRC: &str = include_str!("../../ratchet-stdlib/src/cshake_kmac.rs");

fn find_tool(env_var: &str, name: &str) -> Option<PathBuf> {
    if let Ok(path) = std::env::var(env_var) {
        let path = PathBuf::from(path);
        return path.exists().then_some(path);
    }
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join(name))
        .find(|p| p.exists())
}

fn must_require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

fn ret_bits(v: EncodedInteger) -> u128 {
    (v.value << 8) | u128::from(v.len)
}

fn to_hex(v: u128) -> String {
    format!("{v:x}")
}

fn parse_cycles(stdout: &str) -> Vec<(String, String)> {
    stdout
        .lines()
        .filter_map(|line| {
            let mut words = line.split_whitespace();
            if words.next()? != "CYC" {
                return None;
            }
            let _cycle = words.next()?;
            let left = words.next()?.strip_prefix("left=")?.trim_start_matches('0');
            let right = words
                .next()?
                .strip_prefix("right=")?
                .trim_start_matches('0');
            Some((
                if left.is_empty() {
                    "0".into()
                } else {
                    left.to_ascii_lowercase()
                },
                if right.is_empty() {
                    "0".into()
                } else {
                    right.to_ascii_lowercase()
                },
            ))
        })
        .collect()
}

fn testbench(emitted: &ratchet_sv::Emitted, values: &[u64]) -> String {
    let left = emitted
        .ports
        .iter()
        .find(|p| p.kind == PortKind::Callee && p.name == "left_encode")
        .expect("left_encode port");
    let right = emitted
        .ports
        .iter()
        .find(|p| p.kind == PortKind::Callee && p.name == "right_encode")
        .expect("right_encode port");
    assert_eq!(left.arg_width, 64);
    assert_eq!(right.arg_width, 64);
    assert_eq!(left.ret_width, 136);
    assert_eq!(right.ret_width, 136);

    let mut tb = String::from(
        "`timescale 1ns/1ps\nmodule tb;\n  logic clk, rst;\n  logic left_encode_valid, left_encode_ready;\n  logic [63:0] left_encode_arg;\n  logic [135:0] left_encode_ret;\n  logic right_encode_valid, right_encode_ready;\n  logic [63:0] right_encode_arg;\n  logic [135:0] right_encode_ret;\n  Sp800185EncodeCL dut (.*);\n  initial begin\n    clk = 0; rst = 1;\n    left_encode_valid = 0; right_encode_valid = 0;\n    left_encode_arg = 0; right_encode_arg = 0;\n    #5 clk = 1; #5 clk = 0; rst = 0;\n",
    );
    for (cycle, value) in values.iter().enumerate() {
        tb.push_str(&format!(
            "    left_encode_valid = 1; right_encode_valid = 1; left_encode_arg = 64'h{value:016x}; right_encode_arg = 64'h{value:016x};\n    #4 $display(\"CYC {cycle} left=%h right=%h\", left_encode_ret, right_encode_ret);\n    #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("    $finish;\n  end\nendmodule\n");
    tb
}

fn workdir(tag: &str) -> PathBuf {
    let path =
        std::env::temp_dir().join(format!("ratchet-sv-sp800185-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).expect("create temporary SV directory");
    path
}

fn run_verilator(emitted: &ratchet_sv::Emitted, tb: &str) -> Option<String> {
    let Some(verilator) = find_tool("RATCHET_SV_VERILATOR", "verilator") else {
        assert!(
            !must_require_tools(),
            "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator is absent"
        );
        eprintln!("SKIP sp800185 encoder: Verilator not found");
        return None;
    };
    let dir = workdir("verilator");
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), tb).unwrap();
    let compile = Command::new(verilator)
        .current_dir(&dir)
        .args([
            "--binary",
            "--timing",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "dut.sv",
            "tb.sv",
        ])
        .output()
        .expect("run Verilator");
    assert!(
        compile.status.success(),
        "Verilator compile failed:\n{}\n{}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(dir.join("obj/Vtb"))
        .current_dir(&dir)
        .output()
        .expect("run Verilator testbench");
    assert!(
        run.status.success(),
        "Verilator run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    Some(String::from_utf8_lossy(&run.stdout).into_owned())
}

fn run_icarus(emitted: &ratchet_sv::Emitted, tb: &str) -> Option<String> {
    let Some(iverilog) = find_tool("RATCHET_SV_IVERILOG", "iverilog") else {
        assert!(
            !must_require_tools(),
            "RATCHET_SV_REQUIRE_TOOLS=1 but Icarus is absent"
        );
        eprintln!("SKIP sp800185 encoder: Icarus not found");
        return None;
    };
    let dir = workdir("icarus");
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), tb).unwrap();
    let compile = Command::new(&iverilog)
        .current_dir(&dir)
        .args(["-g2012", "-o", "tb.vvp", "-s", "tb", "dut.sv", "tb.sv"])
        .output()
        .expect("run Icarus");
    assert!(
        compile.status.success(),
        "Icarus compile failed:\n{}\n{}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );
    let vvp = iverilog.with_file_name("vvp");
    let run = Command::new(vvp)
        .current_dir(&dir)
        .arg("tb.vvp")
        .output()
        .expect("run vvp");
    assert!(
        run.status.success(),
        "Icarus run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    Some(String::from_utf8_lossy(&run.stdout).into_owned())
}

#[test]
fn sp800185_encoder_cl_matches_emitted_sv() {
    let values = [0, 1, 0xff, 0x100, 0x0102_0304_0506_0708, u64::MAX];
    let mut sim = Sim::new();
    let dut = sim.add(Sp800185EncodeCL::construct());
    let mut left = Caller::unbound();
    let mut right = Caller::unbound();
    bind(&mut left, &dut, Sp800185EncodeCL::left_encode_ref());
    bind(&mut right, &dut, Sp800185EncodeCL::right_encode_ref());
    sim.declare_external(&left);
    sim.declare_external(&right);
    sim.elaborate().expect("elaborate SP 800-185 encoder");

    let mut expected = Vec::new();
    for value in values {
        let mut got_left = None;
        let mut got_right = None;
        sim.tick_with(|| {
            got_left = left.try_call(value);
            got_right = right.try_call(value);
        });
        expected.push((
            to_hex(ret_bits(got_left.expect("left_encode accepted"))),
            to_hex(ret_bits(got_right.expect("right_encode accepted"))),
        ));
    }

    let sources = [SourceFile::new("cshake_kmac.rs", ENCODER_SRC)];
    let emitted =
        emit(&sources, &EmitConfig::new("Sp800185EncodeCL")).expect("emit SP 800-185 encoder");
    let tb = testbench(&emitted, &values);
    let expected_norm = expected
        .iter()
        .map(|(left, right)| {
            (
                left.trim_start_matches('0').to_ascii_lowercase(),
                right.trim_start_matches('0').to_ascii_lowercase(),
            )
        })
        .collect::<Vec<_>>();

    for (tool, stdout) in [
        ("Verilator", run_verilator(&emitted, &tb)),
        ("Icarus", run_icarus(&emitted, &tb)),
    ] {
        if let Some(stdout) = stdout {
            let got = parse_cycles(&stdout);
            assert_eq!(got.len(), expected_norm.len(), "{tool} cycle count");
            assert_eq!(got, expected_norm, "{tool} differs from CL results");
        }
    }
}
