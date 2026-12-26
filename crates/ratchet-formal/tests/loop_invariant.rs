//! Per-loop invariant annotation gates.
//! `loop_invariant!(pred);` leading in a loop body emits
//! entry + preservation obligations (class
//! `loop-invariant`), discharged pair-required as their
//! own contract leg; proven() requires them. Assumption
//! cut: head facts are asserted in ensures / div-guard /
//! never-panics / variant legs only after the invariant
//! leg proves pair-required. Transition encoding and
//! ts.obligations stay uncut (differential unchanged).

use ratchet_formal::contract::{discharge_contract, leg_sat, leg_unsat};
use ratchet_formal::{encode, solver_gate, EncodeConfig};
use std::collections::BTreeMap;

fn src(inv: &str) -> String {
    format!(
        "
use ratchet::{{cl_component, cl_impl, loop_invariant, Pending}};
#[cl_component(synth)]
pub struct DrainInvCL {{
    #[state] pub acc: u64,
    #[pending] pub req: Pending<u64>,
}}
#[cl_impl] impl DrainInvCL {{
    #[callee]
    #[total]
    #[requires(msg < 4)]
    #[ensures(ok)]
    pub fn go(&mut self, msg: u64) {{
        let mut a = 0u64;
        for i in 0..4 {{
            loop_invariant!({inv});
            a += 1;
        }}
        let _ = msg;
        self.acc = a;
        self.req.set(a);
    }}
    #[commit] pub fn up(&mut self) {{
        if self.req.valid() {{ self.req.consume(); }}
    }}
}}"
    )
}

#[test]
fn loop_invariant_entry_preservation_pair() {
    let s = src("a == i");
    let enc = encode(&[&s], &EncodeConfig::new("DrainInvCL")).expect("encode");
    assert!(enc.ts.shapes.iter().any(|x| x == "loop-invariant"), "{:?}", enc.ts.shapes);
    assert!(
        enc.action_faults.iter().any(|r| r.loops.iter().any(|l| l.starts_with("invariant: for"))),
        "census {:?}", enc.action_faults.iter().map(|r| &r.loops).collect::<Vec<_>>()
    );
    if !solver_gate("loop_invariant_entry_preservation_pair") { return; }
    let contract = enc.contracts.iter().find(|c| c.method == "go").unwrap().clone();
    let proof = discharge_contract(&enc, &contract, None).expect("discharge");
    println!("{} | {}", proof.verdict(), proof.summary());
    assert!(!proof.loop_invariant_legs.is_empty());
    assert!(proof.loop_invariant_legs.iter().all(|(_, l)| leg_unsat(l)), "{}", proof.summary());
    assert!(proof.loop_invariant_proven());
    assert!(proof.proven(), "{}", proof.summary());
    assert!(proof.summary().contains("loop-invariant ["));
}

#[test]
fn loop_invariant_mutations_sat() {
    if !solver_gate("loop_invariant_mutations_sat") { return; }
    // Entry mutation (a+k<msg false at head) and
    // preservation mutation (a==0 broken by a+=1).
    for inv in ["a < i", "a == 0"] {
        let s = src(inv);
        let enc = encode(&[&s], &EncodeConfig::new("DrainInvCL")).expect("encode mutation");
        let contract = enc.contracts.iter().find(|c| c.method == "go").unwrap().clone();
        let proof = discharge_contract(&enc, &contract, None).expect("discharge mutation");
        println!("{inv}: {}", proof.summary());
        assert!(!proof.loop_invariant_proven(), "{inv}");
        assert!(proof.loop_invariant_legs.iter().any(|(_, l)| leg_sat(l)), "{inv}: {}", proof.summary());
        assert!(!proof.proven(), "{inv}");
    }
}

#[test]
fn loop_invariant_refusals_named() {
    // Non-leading.
    let s = src("true").replace(
        "loop_invariant!(true);\n            a += 1;",
        "a += 1;\n            loop_invariant!(true);",
    );
    let e = encode(&[&s], &EncodeConfig::new("DrainInvCL")).err().expect("refusal");
    assert!(e.contains("only legal as a leading statement"), "{e}");
    // Non-bool.
    let s = src("i");
    let e = encode(&[&s], &EncodeConfig::new("DrainInvCL")).err().expect("refusal");
    assert!(e.contains("must be bool"), "{e}");
    // Outside loop.
    let s = src("true").replace(
        "let mut a = 0u64;",
        "loop_invariant!(true);\n        let mut a = 0u64;",
    );
    let e = encode(&[&s], &EncodeConfig::new("DrainInvCL")).err().expect("refusal");
    assert!(e.contains("only legal as a leading statement"), "{e}");
}

#[test]
fn loop_invariant_concrete_differential() {
    // Once-action form: encoder concrete tick vs hand
    // expectation; invariant holds => no violation, acc=5.
    // Mutated invariant => loop-invariant violation named.
    for (inv, expect_viol) in [("self.acc + self.x == 5", false), ("self.acc + self.x < 5", true)] {
        let s = format!(
            "
use ratchet::{{cl_component, cl_impl, loop_invariant}};
#[cl_component(synth)]
pub struct CountInvCL {{
    #[state] pub x: u64,
    #[state] pub acc: u64,
}}
#[cl_impl] impl CountInvCL {{
    #[once] pub fn up(&mut self) {{
        while self.x > 0 {{
            loop_invariant!({inv});
            self.x -= 1;
            self.acc += 1;
        }}
    }}
}}"
        );
        let enc = encode(&[&s], &EncodeConfig::new("CountInvCL")).expect("encode once");
        let mut state: BTreeMap<String, u128> = BTreeMap::new();
        for v in &enc.ts.state { state.insert(v.name.clone(), 0); }
        state.insert("x".into(), 5);
        let inputs: BTreeMap<String, u128> = enc.ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
        let (_env, next, _outs, _legal, violated) = enc.ts.eval_tick(&state, &inputs);
        println!("{inv}: next={next:?} violated={violated:?}");
        assert_eq!(next.get("acc").copied(), Some(5));
        assert_eq!(next.get("x").copied(), Some(0));
        assert_eq!(violated.iter().any(|c| c == "loop-invariant"), expect_viol, "{violated:?}");
    }
}

fn src_ensures(inv: &str, ensures: &str) -> String {
    format!(
        "
use ratchet::{{cl_component, cl_impl, loop_invariant, Pending}};
#[cl_component(synth)]
pub struct DrainCutCL {{
    #[state] pub acc: u64,
    #[pending] pub req: Pending<u64>,
}}
#[cl_impl] impl DrainCutCL {{
    #[callee]
    #[total]
    #[requires(msg < 4)]
    #[ensures({ensures})]
    pub fn go(&mut self, msg: u64) {{
        let mut a = 0u64;
        for i in 0..4 {{
            loop_invariant!({inv});
            a += 1;
        }}
        let _ = msg;
        self.acc = a;
        self.req.set(a);
    }}
    #[commit] pub fn up(&mut self) {{
        if self.req.valid() {{ self.req.consume(); }}
    }}
}}"
    )
}

#[test]
fn loop_invariant_cut_applied_after_proof() {
    // Head facts recorded per action, shape ledgered, and
    // never enter ts.obligations (C1/C3 stay uncut).
    let s = src_ensures("a == i", "ok && post(self.acc) == 4");
    let enc = encode(&[&s], &EncodeConfig::new("DrainCutCL")).expect("encode");
    assert!(enc.ts.shapes.iter().any(|x| x == "loop-invariant-cut"), "{:?}", enc.ts.shapes);
    let rec = enc.action_faults.iter().find(|r| r.base == "go").unwrap();
    assert!(!rec.loop_inv_cuts.is_empty(), "cuts recorded");
    assert!(rec.faults.iter().any(|(c, _)| c == "loop-invariant"));
    // Differential: transition encoding identical to the
    // unannotated component (cut is discharge-side only).
    let plain = s.replace("            loop_invariant!(a == i);\n", "");
    let enc_plain = encode(&[&plain], &EncodeConfig::new("DrainCutCL")).expect("encode plain");
    assert_eq!(format!("{:?}", enc.ts.step), format!("{:?}", enc_plain.ts.step));
    assert_eq!(format!("{:?}", enc.ts.next_state), format!("{:?}", enc_plain.ts.next_state));
    assert_eq!(format!("{:?}", enc.ts.outputs), format!("{:?}", enc_plain.ts.outputs));
    if !solver_gate("loop_invariant_cut_applied_after_proof") { return; }
    let contract = enc.contracts.iter().find(|c| c.method == "go").unwrap().clone();
    let proof = discharge_contract(&enc, &contract, None).expect("discharge");
    println!("{} | {}", proof.verdict(), proof.summary());
    assert!(proof.loop_invariant_proven(), "{}", proof.summary());
    assert!(proof.loop_invariant_cut_applied, "{}", proof.summary());
    assert!(proof.summary().contains("loop-invariant-cut"), "{}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
}

#[test]
fn loop_invariant_cut_withheld_when_unproven() {
    // Mutation: invariant a == i + 1 is false at entry.
    // Blindly assuming its head facts would prove the
    // false ensures acc == 5; the gate must withhold the
    // cut, the invariant leg SATs, ensures SATs, and the
    // verdict is not proven.
    if !solver_gate("loop_invariant_cut_withheld_when_unproven") { return; }
    let s = src_ensures("a == i + 1", "ok && post(self.acc) == 5");
    let enc = encode(&[&s], &EncodeConfig::new("DrainCutCL")).expect("encode mutation");
    let contract = enc.contracts.iter().find(|c| c.method == "go").unwrap().clone();
    let proof = discharge_contract(&enc, &contract, None).expect("discharge mutation");
    println!("{} | {}", proof.verdict(), proof.summary());
    assert!(!proof.loop_invariant_proven(), "{}", proof.summary());
    assert!(!proof.loop_invariant_cut_applied, "{}", proof.summary());
    assert!(!proof.summary().contains("loop-invariant-cut"), "{}", proof.summary());
    assert!(!proof.proven(), "{}", proof.summary());
}
