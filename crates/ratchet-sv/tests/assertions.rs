//! Fault-assertion coverage (SV P3, D3/D5): negative tests.
//!
//! Each case drives one CL fault into the generated SV under
//! Verilator with `RATCHET_SV_ASSERT` defined and checks the
//! simulation dies with the expected `[<class>]` label; positive
//! cases (checked_div MIN/-1, in-range clamp/slice/index, an
//! idle guard) must complete. The same emissions are linted
//! without the define (synthesis mode: no sampling block, assert
//! temps are dead logic) and with it.
//!
//! Tool discovery mirrors equivalence.rs: absent Verilator prints
//! an explicit SKIP unless `RATCHET_SV_REQUIRE_TOOLS=1`.

use ratchet_sv::{emit, EmitConfig, Emitted, SourceFile};
use std::path::PathBuf;
use std::process::Command;

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Bits, Caller, Next, Pending, PendingBatch, Poison};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Msg {
    A(u64),
    B(u64),
    C,
}

#[cl_component(synth)]
pub struct FaultStage {
    #[state(default = [0u64; 4])]
    pub arr: [u64; 4],
    #[state(uninit)]
    pub seeded: Poison<u64>,
    #[state(uninit)]
    pub data: [Poison<u64>; 4],
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[pending(vis = bypass)]
    pub slot2: Pending<u64>,
    #[pending(vis = bypass)]
    pub slots: [Pending<u64>; 1],
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
    #[next]
    pub nxt: Next<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl FaultStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FaultStage {
    #[callee]
    pub fn run(&mut self, op: u32, x: i64, y: i64) -> i64 {
        match op {
            0 => x + y,
            1 => x / y,
            2 => x << (y as u32),
            3 => self.arr[y as usize] as i64,
            4 => self.slot.peek() as i64,
            5 => self.slot.consume() as i64,
            6 => self.nxt.take() as i64,
            7 => {
                let o: Option<i64> = None;
                o.unwrap()
            }
            8 => {
                assert!(x > y, "x must exceed y");
                0
            }
            9 => {
                panic!("boom");
                0
            }
            10 => {
                self.send.call(1);
                0
            }
            11 => self.nxt.peek() as i64,
            12 => self.seeded.get() as i64,
            13 => {
                for i in 0..2usize {
                    let _r = self.send.try_call(i as u64);
                }
                0
            }
            14 => -(x as u32) as i64,
            15 => ((x as usize) << (y as u32)) as i64,
            16 => x << (y as u64),
            17 => {
                let mut v = x;
                v /= y;
                v
            }
            18 => {
                let mut v = x as u32;
                v <<= y as u64;
                v as i64
            }
            19 => (x as i32).clamp(y as i32, 5) as i64,
            20 => {
                assert_eq!(x, y, "x equals y");
                0
            }
            21 => {
                let o: Option<i64> = None;
                o.expect("need value")
            }
            22 => self.data[y as usize] as i64,
            23 => self.seeded as i64,
            24 => Bits::<12>::from_u64(x as u64).slice::<6>(y as usize).to_u64() as i64,
            25 => x.checked_div(y).unwrap_or(777),
            26 => x.wrapping_div(y),
            27 => {
                assert_ne!(x, y);
                0
            }
            _ => 0,
        }
    }

    #[callee(vis = bypass)]
    pub fn set_twice(&mut self) {
        self.slot.set(1);
        self.slot.set(2);
    }

    #[callee(vis = bypass)]
    pub fn slot_ops(&mut self, op: u32) -> u64 {
        match op {
            0 => {
                self.slot2.set(7);
                let _ = self.slot2.try_consume();
                let _ = self.slot2.try_consume();
                0
            }
            _ => {
                self.slot2.set(7);
                self.slot2.consume();
                *self.slot2.peek_mut()
            }
        }
    }

    #[callee(vis = bypass)]
    pub fn push_full(&mut self) {
        for i in 0..3u64 {
            self.batch.push(i);
        }
    }

    #[callee(vis = bypass)]
    pub fn push_one(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[callee]
    pub fn batch_idx(&mut self, i: u64) -> u64 {
        self.batch[i as usize]
    }

    #[callee(vis = bypass)]
    pub fn set_slot_idx(&mut self, i: u64) {
        self.slots[i as usize].set(1);
    }

    #[callee]
    pub fn msg(&mut self, m: Msg) -> i64 {
        match m {
            Msg::A(v) => v as i64,
            Msg::B(v) => v as i64,
            Msg::C => 0,
        }
    }
}

// Guard fault: the guard divides by a state field that is 0.
// Attempting the call (valid high) must fire; idling with valid
// low must not (ready is combinational, nobody queried it).
#[cl_component(synth)]
pub struct GuardStage {
    #[state(default = 0)]
    pub denom: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl GuardStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl GuardStage {
    #[callee(rdy = 10u32 / self.denom > 0, vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
}

// Initial-COMMIT fault: the commit block consumes an empty slot,
// so the fault fires while rst is held, not after it.
#[cl_component(synth)]
pub struct ResetStage {
    #[state(default = 0)]
    pub cnt: u64,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl ResetStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ResetStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[commit]
    pub fn up(&mut self) {
        self.cnt = self.req.consume();
    }
}
"#;

fn sources() -> Vec<SourceFile> {
    vec![SourceFile::new("assertions.rs", SRC)]
}

fn emit_comp(name: &str) -> Emitted {
    let mut cfg = EmitConfig::new(name);
    if name == "FaultStage" {
        // Two batch pushers: entry order is witnessed.
        cfg = cfg.order_before("push_full", "push_one");
    }
    emit(&sources(), &cfg).unwrap_or_else(|e| panic!("{name}: emission failed: {e}"))
}

fn find_verilator() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("RATCHET_SV_VERILATOR") {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        eprintln!("SKIP: RATCHET_SV_VERILATOR={} does not exist", p.display());
        return None;
    }
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join("verilator"))
        .find(|c| c.exists())
}

fn require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

fn verilator() -> Option<PathBuf> {
    match find_verilator() {
        Some(v) => Some(v),
        None => {
            eprintln!("SKIP assertions: Verilator not found; negative tests not run");
            assert!(!require_tools(), "RATCHET_SV_REQUIRE_TOOLS=1 but Verilator absent");
            None
        }
    }
}

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-sv-assert-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_cmd(cmd: &mut Command) -> (bool, String) {
    if let Ok(root) = std::env::var("VERILATOR_ROOT") {
        cmd.env("VERILATOR_ROOT", root);
    }
    let out = cmd.output().expect("run command");
    (
        out.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
    )
}

/// Build dut+tb with assertions on; returns the binary path.
fn build(verilator: &PathBuf, name: &str, emitted: &Emitted, tb: &str) -> PathBuf {
    let dir = work_dir(name);
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), tb).unwrap();
    let (ok, out) = run_cmd(
        Command::new(verilator)
            .current_dir(&dir)
            .args([
                "--binary",
                "--timing",
                "-DRATCHET_SV_ASSERT",
                "--top-module",
                "tb",
                "-Mdir",
                "obj",
                "dut.sv",
                "tb.sv",
            ]),
    );
    assert!(ok, "{name}: verilator build failed:\n{out}");
    dir.join("obj/Vtb")
}

fn lint(verilator: &PathBuf, name: &str, emitted: &Emitted, assert_on: bool) {
    let dir = work_dir(&format!("{name}-lint-{}", if assert_on { "on" } else { "off" }));
    std::fs::write(dir.join("dut.sv"), &emitted.sv).unwrap();
    let mut cmd = Command::new(verilator);
    cmd.current_dir(&dir).args([
        "--lint-only",
        "-Wall",
        "-Wno-DECLFILENAME",
        "--top-module",
        &emitted.module_name,
    ]);
    if assert_on {
        cmd.arg("-DRATCHET_SV_ASSERT");
    }
    cmd.arg("dut.sv");
    let (ok, out) = run_cmd(&mut cmd);
    assert!(
        ok,
        "{name}: verilator lint (assert {}) failed:\n{out}",
        if assert_on { "on" } else { "off" }
    );
}

const FAULT_TB: &str = r#"
`timescale 1ns/1ps
module tb;
    logic clk; logic rst;
    logic run_valid; logic run_ready; logic [159:0] run_arg; logic [63:0] run_ret;
    logic set_twice_valid; logic set_twice_ready;
    logic slot_ops_valid; logic slot_ops_ready; logic [31:0] slot_ops_arg; logic [63:0] slot_ops_ret;
    logic push_full_valid; logic push_full_ready;
    logic push_one_valid; logic push_one_ready; logic [63:0] push_one_arg;
    logic batch_idx_valid; logic batch_idx_ready; logic [63:0] batch_idx_arg; logic [63:0] batch_idx_ret;
    logic set_slot_idx_valid; logic set_slot_idx_ready; logic [63:0] set_slot_idx_arg;
    logic msg_valid; logic msg_ready; logic [65:0] msg_arg; logic [63:0] msg_ret;
    logic send_s0_valid; logic send_s0_ready; logic [63:0] send_s0_arg;
    logic send_s1_valid; logic send_s1_ready; logic [63:0] send_s1_arg;
    logic send_s2_valid; logic send_s2_ready; logic [63:0] send_s2_arg;
    FaultStage dut (
        .clk(clk), .rst(rst),
        .run_valid(run_valid), .run_ready(run_ready), .run_arg(run_arg), .run_ret(run_ret),
        .set_twice_valid(set_twice_valid), .set_twice_ready(set_twice_ready),
        .slot_ops_valid(slot_ops_valid), .slot_ops_ready(slot_ops_ready),
        .slot_ops_arg(slot_ops_arg), .slot_ops_ret(slot_ops_ret),
        .push_full_valid(push_full_valid), .push_full_ready(push_full_ready),
        .push_one_valid(push_one_valid), .push_one_ready(push_one_ready), .push_one_arg(push_one_arg),
        .batch_idx_valid(batch_idx_valid), .batch_idx_ready(batch_idx_ready),
        .batch_idx_arg(batch_idx_arg), .batch_idx_ret(batch_idx_ret),
        .set_slot_idx_valid(set_slot_idx_valid), .set_slot_idx_ready(set_slot_idx_ready),
        .set_slot_idx_arg(set_slot_idx_arg),
        .msg_valid(msg_valid), .msg_ready(msg_ready), .msg_arg(msg_arg), .msg_ret(msg_ret),
        .send_s0_valid(send_s0_valid), .send_s0_ready(send_s0_ready), .send_s0_arg(send_s0_arg),
        .send_s1_valid(send_s1_valid), .send_s1_ready(send_s1_ready), .send_s1_arg(send_s1_arg),
        .send_s2_valid(send_s2_valid), .send_s2_ready(send_s2_ready), .send_s2_arg(send_s2_arg)
    );
    integer case_id;
    task automatic clear_valids;
        begin
            run_valid = 0; set_twice_valid = 0; slot_ops_valid = 0;
            push_full_valid = 0; push_one_valid = 0; batch_idx_valid = 0;
            set_slot_idx_valid = 0; msg_valid = 0;
        end
    endtask
    // Drive inputs (already set by caller at negedge) through one posedge.
    task automatic step;
        begin
            @(posedge clk); #1; clear_valids; @(negedge clk);
        end
    endtask
    task automatic run_op(input [31:0] op, input [63:0] x, input [63:0] y);
        begin
            run_arg = {op, x, y}; run_valid = 1;
            #1 $display("RET %h", run_ret);
            step;
        end
    endtask
    initial begin
        if (!$value$plusargs("CASE=%d", case_id)) case_id = 0;
        clk = 0; rst = 1; send_s0_ready = 0; send_s1_ready = 0; send_s2_ready = 0;
        run_arg = 0; slot_ops_arg = 0; push_one_arg = 0;
        batch_idx_arg = 0; set_slot_idx_arg = 0; msg_arg = 0;
        clear_valids;
        @(posedge clk); @(negedge clk); rst = 0;
        case (case_id)
            0: run_op(0, 64'h7fffffffffffffff, 1);              // overflow add
            1: run_op(1, 10, 0);                               // div zero
            2: run_op(2, 1, 64);                               // shift >= width
            3: run_op(3, 0, 4);                                // array OOB
            4: run_op(4, 0, 0);                                // slot peek empty
            5: run_op(5, 0, 0);                                // slot consume empty
            6: run_op(6, 0, 0);                                // next take empty
            7: run_op(7, 0, 0);                                // unwrap None
            8: run_op(8, 1, 2);                                // assert!
            9: run_op(9, 0, 0);                                // panic!
            10: run_op(10, 0, 0);                              // call not ready
            11: run_op(11, 0, 0);                              // next peek empty
            12: run_op(12, 0, 0);                              // poison get
            13: begin send_s1_ready = 1; send_s2_ready = 1; run_op(13, 0, 0); end    // repeated site: per-instance groups, no fault
            14: run_op(14, 5, 0);                              // unsigned neg
            15: run_op(15, 1, 32);                             // usize shift
            16: run_op(16, 1, 64'h100000001);                  // wide shift amount
            17: run_op(17, 64'h8000000000000000, -1);          // compound MIN/-1
            18: run_op(18, 1, 64'h100000001);                  // compound wide shift
            19: run_op(19, 0, 10);                             // clamp lo>hi
            20: run_op(20, 1, 2);                              // assert_eq!
            21: run_op(21, 0, 0);                              // expect None
            22: run_op(22, 0, 0);                              // poison array direct index
            23: run_op(23, 0, 0);                              // poison whole read
            24: run_op(24, 64'habc, 7);                        // Bits slice dynamic OOB
            25: run_op(25, 64'h8000000000000000, -1);          // checked_div MIN/-1 = None
            26: run_op(26, 10, 0);                             // wrapping_div zero
            27: run_op(27, 3, 3);                              // assert_ne!
            28: begin set_twice_valid = 1; step; end           // slot set on valid
            29: begin slot_ops_arg = 0; slot_ops_valid = 1; step; end // try_consume consumed
            30: begin slot_ops_arg = 1; slot_ops_valid = 1; step; end // peek_mut consumed
            31: begin push_full_valid = 1; step; end           // batch push full
            32: begin                                          // batch index wide alias
                    push_one_arg = 42; push_one_valid = 1; step;
                    batch_idx_arg = 8; batch_idx_valid = 1; step;
                end
            33: begin set_slot_idx_arg = 1; set_slot_idx_valid = 1; step; end // len-1 slot OOB
            34: begin msg_arg = {2'd3, 64'd0}; msg_valid = 1; step; end      // match fallthrough
            35: run_op(19, 3, 1);                              // clamp ok -> 3
            36: run_op(24, 64'habc, 6);                        // slice ok -> 0x2a
            37: run_op(20, 4, 4);                              // assert_eq ok
            38: begin                                          // batch index ok
                    push_one_arg = 42; push_one_valid = 1; step;
                    batch_idx_arg = 0; batch_idx_valid = 1;
                    #1 $display("RET %h", batch_idx_ret);
                    step;
                end
            39: begin set_slot_idx_arg = 0; set_slot_idx_valid = 1; step; end // len-1 slot ok
            40: run_op(14, 0, 0);                              // unsigned neg of 0 ok
            41: run_op(25, 10, 0);                             // checked_div zero = None
            default: begin end
        endcase
        $display("DONE");
        $finish;
    end
    always #5 clk = ~clk;
endmodule
"#;

const GUARD_TB: &str = r#"
`timescale 1ns/1ps
module tb;
    logic clk; logic rst;
    logic recv_valid; logic recv_ready; logic [63:0] recv_arg;
    GuardStage dut (.clk(clk), .rst(rst),
        .recv_valid(recv_valid), .recv_ready(recv_ready), .recv_arg(recv_arg));
    integer case_id;
    initial begin
        if (!$value$plusargs("CASE=%d", case_id)) case_id = 0;
        clk = 0; rst = 1; recv_valid = 0; recv_arg = 7;
        @(posedge clk); @(negedge clk); rst = 0;
        if (case_id == 0) begin
            recv_valid = 1;
            @(posedge clk); #1; recv_valid = 0;
        end else begin
            repeat (3) @(posedge clk);
        end
        $display("DONE");
        $finish;
    end
    always #5 clk = ~clk;
endmodule
"#;

const RESET_TB: &str = r#"
`timescale 1ns/1ps
module tb;
    logic clk; logic rst;
    logic recv_valid; logic recv_ready; logic [63:0] recv_arg;
    ResetStage dut (.clk(clk), .rst(rst),
        .recv_valid(recv_valid), .recv_ready(recv_ready), .recv_arg(recv_arg));
    initial begin
        clk = 0; rst = 1; recv_valid = 0; recv_arg = 0;
        @(posedge clk); #1;
        @(negedge clk); rst = 0;
        repeat (2) @(posedge clk);
        $display("DONE");
        $finish;
    end
    always #5 clk = ~clk;
endmodule
"#;

/// (case, expected fault label fragment; None = must complete,
/// expected RET value when the case prints one)
const FAULT_CASES: &[(u32, Option<&str>, Option<i64>)] = &[
    (0, Some("[overflow]"), None),
    (1, Some("[div_zero]"), None),
    (2, Some("[shift]"), None),
    (3, Some("[bounds]"), None),
    (4, Some("[slot_peek]"), None),
    (5, Some("[slot_consume]"), None),
    (6, Some("[next_take]"), None),
    (7, Some("[unwrap]"), None),
    (8, Some("[assert_macro]: x must exceed y"), None),
    (9, Some("[panic_macro]"), None),
    (10, Some("[call_not_ready]"), None),
    (11, Some("[next_peek]"), None),
    (12, Some("[poison_init]"), None),
    // Case 13 evaluates one textual try_call site twice in a
    // bounded loop: per-instance port groups (send_s1/send_s2)
    // chain both evaluations, so it completes with ret 0. The
    // caller_exclusive fault class is retired for synth bodies.
    (13, None, Some(0)),
    (14, Some("[overflow]: negation overflow (unsigned"), None),
    (15, Some("[shift]"), None),
    (16, Some("[shift]"), None),
    (17, Some("[div_overflow]"), None),
    (18, Some("[shift]"), None),
    (19, Some("[clamp]"), None),
    (20, Some("[assert_macro]: x equals y"), None),
    (21, Some("[unwrap]: expect() on None: need value"), None),
    (22, Some("[poison_init]"), None),
    (23, Some("[poison_init]"), None),
    (24, Some("[bounds]: Bits::slice"), None),
    (25, None, Some(777)),
    (26, Some("[div_zero]: wrapping div/rem"), None),
    (27, Some("[assert_macro]"), None),
    (28, Some("[slot_set]"), None),
    (29, Some("[slot_try_consume]"), None),
    (30, Some("[slot_peek_mut]"), None),
    (31, Some("[batch_push]"), None),
    (32, Some("[batch_index]"), None),
    (33, Some("[bounds]: slot slots"), None),
    (34, Some("[match_fallthrough]"), None),
    (35, None, Some(3)),
    (36, None, Some(0x2a)),
    (37, None, Some(0)),
    (38, None, Some(42)),
    (39, None, None),
    (40, None, Some(0)),
    (41, None, Some(777)),
];

fn parse_ret(out: &str) -> Option<i64> {
    out.lines().find_map(|l| {
        l.strip_prefix("RET ")
            .and_then(|h| u64::from_str_radix(h.trim(), 16).ok())
            .map(|v| v as i64)
    })
}

#[test]
fn fault_assertion_negative_tests() {
    let emitted = emit_comp("FaultStage");
    // Naming/grouping + shape tags, emission-only.
    for needle in [
        "a_overflow_run_",
        "a_slot_set_set_twice_",
        "a_poison_init_run_",
        "// fault class: overflow",
        "`ifdef RATCHET_SV_ASSERT",
        "ratchet-sv fault [overflow]:",
    ] {
        assert!(emitted.sv.contains(needle), "emitted SV missing {needle}");
    }
    for shape in [
        "fault-assertion-overflow",
        "fault-assertion-clamp",
        "fault-assertion-poison-init",
        "fault-assertion-batch-index",
        "fault-assertion-call-not-ready",
    ] {
        assert!(emitted.shapes.contains(shape), "missing shape {shape}");
    }
    // D4 cost report covers compound/wrapping/checked dividers.
    let sources: Vec<&str> = emitted
        .cost_report
        .sites
        .iter()
        .map(|s| s.source.as_str())
        .collect();
    for needle in ["/=", "wrapping_div", "checked_div"] {
        assert!(
            sources.iter().any(|s| s.contains(needle)),
            "cost report missing {needle}: {sources:?}"
        );
    }

    let Some(verilator) = verilator() else { return };
    lint(&verilator, "fault", &emitted, false);
    lint(&verilator, "fault", &emitted, true);
    let bin = build(&verilator, "fault", &emitted, FAULT_TB);
    for (case, label, ret) in FAULT_CASES {
        let (ok, out) = run_cmd(
            Command::new(&bin).arg(format!("+CASE={case}")),
        );
        match label {
            Some(label) => {
                assert!(!ok, "case {case}: expected fault {label}, completed:\n{out}");
                assert!(
                    out.contains(label),
                    "case {case}: expected label {label} in output:\n{out}"
                );
            }
            None => {
                assert!(ok, "case {case}: expected completion, failed:\n{out}");
                assert!(out.contains("DONE"), "case {case}: no DONE:\n{out}");
                if let Some(want) = ret {
                    assert_eq!(parse_ret(&out), Some(*want), "case {case} RET:\n{out}");
                }
            }
        }
    }
    eprintln!("assertions fault: {} cases ok", FAULT_CASES.len());
}

#[test]
fn guard_fault_gated_by_valid() {
    let emitted = emit_comp("GuardStage");
    let Some(verilator) = verilator() else { return };
    lint(&verilator, "guard", &emitted, false);
    let bin = build(&verilator, "guard", &emitted, GUARD_TB);
    let (ok, out) = run_cmd(Command::new(&bin).arg("+CASE=0"));
    assert!(!ok && out.contains("[div_zero]"), "guard attempt must fire:\n{out}");
    let (ok, out) = run_cmd(Command::new(&bin).arg("+CASE=1"));
    assert!(ok && out.contains("DONE"), "idle guard must not fire:\n{out}");
}

#[test]
fn initial_commit_fault_fires_at_reset() {
    let emitted = emit_comp("ResetStage");
    assert!(
        emitted.sv.contains("ratchet-sv fault (initial commit) [slot_consume]:"),
        "reset sampling label missing"
    );
    let Some(verilator) = verilator() else { return };
    lint(&verilator, "reset", &emitted, false);
    let bin = build(&verilator, "reset", &emitted, RESET_TB);
    let (ok, out) = run_cmd(&mut Command::new(&bin));
    assert!(
        !ok && out.contains("(initial commit) [slot_consume]"),
        "initial-commit fault must fire at reset:\n{out}"
    );
}
