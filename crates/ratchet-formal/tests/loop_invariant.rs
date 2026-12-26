//! Per-loop invariant annotation gates.
//! `loop_invariant!(pred);` leading in a loop body emits
//! entry + preservation obligations (class
//! `loop-invariant`), discharged pair-required as their
//! own contract leg; proven() requires them. Transition
//! encoding is unstrengthened (no assumption cut), so
//! simulator/encoder differential is unchanged.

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
