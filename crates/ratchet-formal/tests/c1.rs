//! C1 gates: corpus census, generic legal-input stepping,
//! simulator differentials for the widened shapes, safety
//! obligations, invariant discharge, witness re-drive.
//! Solver paths via RATCHET_FORMAL_Z3 / RATCHET_FORMAL_CVC5.

use ratchet::{bind, Caller, Sim};
use ratchet_formal::corpus::*;
use ratchet_formal::{encode, solver_gate, EncodeConfig};
use std::collections::BTreeMap;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// ---------- G1: census ----------

#[test]
fn g1_corpus_census() {
    let mut ok = 0usize;
    let mut refused: Vec<String> = Vec::new();
    for entry in STDLIB_CORPUS {
        match encode_corpus_entry(entry) {
            Ok(enc) => {
                ok += 1;
                println!(
                    "OK {} state={} inputs={} step={} oblig={:?} schedule={:?}",
                    entry.name,
                    enc.ts.state.len(),
                    enc.ts.inputs.len(),
                    enc.ts.step.len(),
                    enc.ts.obligation_classes(),
                    enc.ts.schedule
                );
            }
            Err(e) => {
                println!("REFUSED {}: {e}", entry.name);
                refused.push(entry.name.to_string());
            }
        }
    }
    println!("census: {ok}/{} encoded, refused {refused:?}", STDLIB_CORPUS.len());
    // No refusals: FpDivSqrtCL encodes since the
    // bounded-unroll loop-bound obligation (2026-12-24);
    // hierarchy tops encode since C2 G2 (bind-graph
    // flattening). Census 60/60.
    assert_eq!(refused, Vec::<String>::new());
    assert_eq!(ok, STDLIB_CORPUS.len());
}

// ---------- G1: generic legal-input stepping ----------

#[test]
fn g1_generic_legal_stepping() {
    let mut rng = Lcg(0xc1);
    for entry in STDLIB_CORPUS {
        let Ok(enc) = encode_corpus_entry(entry) else { continue };
        let ts = &enc.ts;
        let mut state = ts.initial_state();
        let mut legal_cycles = 0usize;
        let mut violations: BTreeMap<String, usize> = BTreeMap::new();
        for _ in 0..200 {
            let mut inputs: BTreeMap<String, u128> = BTreeMap::new();
            for v in &ts.inputs {
                let val = if v.name.ends_with("_called") {
                    (rng.below(2)) as u128
                } else if v.name.ends_with("_ok") {
                    (rng.below(2)) as u128
                } else {
                    rng.below(16) as u128
                };
                inputs.insert(v.name.clone(), val);
            }
            let (_, next, _, legal, violated) = ts.eval_tick(&state, &inputs);
            if !legal {
                // Zero the external calls: legality must hold.
                for (k, v) in inputs.iter_mut() {
                    if k.ends_with("_called") {
                        *v = 0;
                    }
                }
                let (_, next, _, legal, violated) = ts.eval_tick(&state, &inputs);
                assert!(legal, "{}: illegal even with no external calls", entry.name);
                for c in violated {
                    *violations.entry(c).or_insert(0) += 1;
                }
                state = next;
            } else {
                legal_cycles += 1;
                for c in violated {
                    *violations.entry(c).or_insert(0) += 1;
                }
                state = next;
            }
        }
        println!(
            "{}: {legal_cycles}/200 random-legal cycles, obligation violations {violations:?}",
            entry.name
        );
        // Obligation violations under random legal stimulus
        // are expected only where named: log-array sinks
        // overflow their log over 200 cycles (oob), and
        // ExecuteCL's caller-environment `_ok` inputs are
        // unconstrained by composition (C2), so its retire
        // assert / div / oob obligations can fire.
        // SeqPlruCL/SetAssocLruCL assert `set < SETS` on
        // caller-supplied set indices (documented caller
        // precondition, no contract requires): random args
        // in 0..16 fire assert/oob exactly as an
        // out-of-range caller
        // would. Every other component must be
        // violation-free here; the G2 discharge tables
        // these precisely.
        let allowed: &[&str] = match entry.name {
            "SinkCL" | "RetireSinkCL" => &["oob"],
            "ExecuteCL" => &["assert", "div-zero", "oob"],
            "SeqPlruCL" => &["assert", "oob"],
            "SetAssocLruCL" => &["assert", "oob"],
            _ => &[],
        };
        for class in violations.keys() {
            assert!(
                allowed.contains(&class.as_str()),
                "{}: unexpected obligation violation class {class} under random legal stimulus",
                entry.name
            );
        }
    }
}

// ---------- G1: simulator differentials, widened shapes ----------

#[test]
fn g1_cc_fifo_batch_differential() {
    use ratchet_stdlib::fifo_flagship::CcFifoCL;
    let enc = encode(
        &stdlib_sources("fifo_flagship"),
        &EncodeConfig::new("CcFifoCL")
            .type_param("T", "u64")
            .const_param("DEPTH", 4),
    )
    .expect("encode CcFifoCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xccf1f0);
    let mut cycles = 0usize;
    for trial in 0..100 {
        let mut sim = Sim::new();
        let q = sim.add(CcFifoCL::<u64, 4>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &q, CcFifoCL::enq_ref());
        bind(&mut deq, &q, CcFifoCL::deq_ref());
        bind(&mut peek, &q, CcFifoCL::peek_ref());
        let enq_id = sim.declare_external(&enq);
        let deq_id = sim.declare_external(&deq);
        let peek_id = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let want_peek = rng.below(3) == 0;
            let val = rng.below(1000);
            let mut got = (false, None, None);
            {
                let mut enq_part = || {
                    if want_enq {
                        got.0 = enq.try_call(val).is_some();
                    }
                };
                let mut deq_part = || {
                    if want_deq {
                        got.1 = deq.try_call(());
                    }
                };
                let mut peek_part = || {
                    if want_peek {
                        got.2 = peek.try_call(());
                    }
                };
                sim.tick_parts(&mut [
                    (enq_id, &mut enq_part),
                    (deq_id, &mut deq_part),
                    (peek_id, &mut peek_part),
                ]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "deq trial {trial}");
            }
            if let Some(v) = got.2 {
                assert_eq!(
                    outputs["peek_ret"], v as u128,
                    "peek trial {trial} state {state:?} inputs {inputs:?} next {next:?}"
                );
            }
            let b = q.borrow();
            assert_eq!(next["count"], b.count as u128, "count trial {trial}");
            assert_eq!(next["head"], b.head as u128, "head trial {trial}");
            assert_eq!(next["tail"], b.tail as u128, "tail trial {trial}");
            assert_eq!(
                next["push_batch.len"],
                b.push_batch.len() as u128,
                "batch len trial {trial}"
            );
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("CcFifoCL batch differential: {cycles} cycles agree");
}

#[test]
fn g1_delay_pipe_family_differential() {
    use ratchet_stdlib::DelayPipeDeqCL;
    let enc = encode(
        &stdlib_sources("lib"),
        &EncodeConfig::new("DelayPipeDeqCL")
            .type_param("T", "u64")
            .const_param("D", 2)
            .field_len("slots", 2),
    )
    .expect("encode DelayPipeDeqCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xde1a);
    let mut cycles = 0usize;
    for trial in 0..100 {
        let mut sim = Sim::new();
        let q = sim.add(DelayPipeDeqCL::<u64, 2>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &q, DelayPipeDeqCL::enq_ref());
        bind(&mut deq, &q, DelayPipeDeqCL::deq_ref());
        bind(&mut peek, &q, DelayPipeDeqCL::peek_ref());
        let enq_id = sim.declare_external(&enq);
        let deq_id = sim.declare_external(&deq);
        let peek_id = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let want_peek = rng.below(3) == 0;
            let val = rng.below(1000);
            let mut got = (false, None, None);
            {
                let mut enq_part = || {
                    if want_enq {
                        got.0 = enq.try_call(val).is_some();
                    }
                };
                let mut deq_part = || {
                    if want_deq {
                        got.1 = deq.try_call(());
                    }
                };
                let mut peek_part = || {
                    if want_peek {
                        got.2 = peek.try_call(());
                    }
                };
                sim.tick_parts(&mut [
                    (enq_id, &mut enq_part),
                    (deq_id, &mut deq_part),
                    (peek_id, &mut peek_part),
                ]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "deq trial {trial}");
            }
            if let Some(v) = got.2 {
                assert_eq!(outputs["peek_ret"], v as u128, "peek trial {trial}");
            }
            let b = q.borrow();
            assert_eq!(
                next["push_req.valid"],
                b.push_req.valid() as u128,
                "push_req trial {trial}"
            );
            for i in 0..2 {
                assert_eq!(
                    next[&format!("slots[{i}].valid")],
                    b.slots[i].valid() as u128,
                    "slots[{i}] trial {trial}"
                );
            }
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("DelayPipeDeqCL family differential: {cycles} cycles agree");
}

#[test]
fn g1_counter_bits_struct_helper_differential() {
    use ratchet::Bits;
    use ratchet_stdlib::counters::{CounterCL, CounterInputs};
    let enc = encode(
        &stdlib_sources("counters"),
        &EncodeConfig::new("CounterCL")
            .const_param("W", 8)
            .bool_param("STICKY", false),
    )
    .expect("encode CounterCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xc007);
    let mut cycles = 0usize;
    for trial in 0..100 {
        let mut sim = Sim::new();
        let c = sim.add(CounterCL::<8, false>::construct());
        let mut step = Caller::unbound();
        let mut q = Caller::unbound();
        bind(&mut step, &c, CounterCL::step_ref());
        bind(&mut q, &c, CounterCL::q_ref());
        let step_id = sim.declare_external(&step);
        let q_id = sim.declare_external(&q);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let inp = CounterInputs::<8> {
                clr: rng.below(8) == 0,
                en: rng.below(2) == 0,
                load: rng.below(8) == 0,
                down: rng.below(2) == 0,
                d: Bits::<8>::from_u64(rng.below(256)),
            };
            let want_step = rng.below(4) != 0;
            let mut got = (false, None);
            {
                let mut step_part = || {
                    if want_step {
                        got.0 = step.try_call(inp).is_some();
                    }
                };
                let mut q_part = || {
                    got.1 = q.try_call(());
                };
                sim.tick_parts(&mut [(step_id, &mut step_part), (q_id, &mut q_part)]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("step_called".into(), got.0 as u128);
            inputs.insert("step_arg0.clr".into(), inp.clr as u128);
            inputs.insert("step_arg0.en".into(), inp.en as u128);
            inputs.insert("step_arg0.load".into(), inp.load as u128);
            inputs.insert("step_arg0.down".into(), inp.down as u128);
            inputs.insert("step_arg0.d".into(), inp.d.to_u64() as u128);
            inputs.insert("q_called".into(), got.1.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["q_ret"], v.to_u64() as u128, "q trial {trial}");
            }
            let b = c.borrow();
            assert_eq!(next["q"], b.q.to_u64() as u128, "state q trial {trial}");
            assert_eq!(next["ext"], b.ext as u128, "ext trial {trial} state {state:?} inputs {inputs:?} next {next:?} sim q {} sticky {}", b.q.to_u64(), b.sticky);
            assert_eq!(next["sticky"], b.sticky as u128, "sticky trial {trial}");
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("CounterCL Bits/struct/helper differential: {cycles} cycles agree");
}

#[test]
fn g1_incr_stage_caller_differential() {
    use ratchet_stdlib::{IncrStage, SinkCL};
    let enc = encode(&stdlib_sources("lib"), &EncodeConfig::new("IncrStage"))
        .expect("encode IncrStage");
    let ts = &enc.ts;
    println!("IncrStage schedule {:?} inputs {:?}", ts.schedule, ts.inputs.iter().map(|v| &v.name).collect::<Vec<_>>());
    let mut rng = Lcg(0x1c);
    let mut cycles = 0usize;
    for trial in 0..100 {
        let mut sim = Sim::new();
        let stage = sim.add(IncrStage::construct());
        let sink = sim.add(SinkCL::construct());
        let mut recv = Caller::unbound();
        bind(&mut recv, &stage, IncrStage::recv_req_ref());
        // Wire stage.send -> sink.recv through the caller field.
        {
            let mut s = stage.borrow_mut();
            bind(&mut s.send, &sink, SinkCL::recv_ref());
        }
        let recv_id = sim.declare_external(&recv);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            // Toggle sink readiness between ticks (state poke).
            let ready = rng.below(2) == 0;
            sink.borrow_mut().ready = ready;
            let want = rng.below(2) == 0;
            let val = rng.below(1000);
            let mut got = false;
            let before = sink.borrow().count;
            {
                let mut recv_part = || {
                    if want {
                        got = recv.try_call(val).is_some();
                    }
                };
                sim.tick_parts(&mut [(recv_id, &mut recv_part)]);
            }
            let _ = before;
            // Sink req valid at boundary iff this tick's
            // try_call was accepted (commit already ran).
            let accepted = sink.borrow().req.valid();
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("recv_req_called".into(), got as u128);
            inputs.insert("recv_req_arg0".into(), val as u128);
            // Caller environment input: downstream accepted.
            for v in &ts.inputs {
                if v.name.ends_with("_ok") {
                    inputs.insert(v.name.clone(), accepted as u128);
                }
            }
            let (next, _, _) = ts.step_concrete(&state, &inputs);
            let b = stage.borrow();
            assert_eq!(next["val"], b.val as u128, "val trial {trial}");
            assert_eq!(
                next["req.valid"],
                b.req.valid() as u128,
                "req trial {trial}"
            );
            assert_eq!(
                next["out.valid"],
                b.out.valid() as u128,
                "out trial {trial}"
            );
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("IncrStage caller-env differential: {cycles} cycles agree");
    let _ = solver_gate;
}

// ---------- G2: negative controls per obligation class ----------

/// Planted violation per obligation class: encode a minimal
/// component whose body faults in exactly that class, BMC
/// must find it SAT on both solvers, and the witness inputs
/// replayed through the encoded transition system must
/// violate that class.
#[test]
fn g2_obligation_negative_controls() {
    if !solver_gate("g2_obligation_negative_controls") {
        return;
    }
    let cases: &[(&str, &str)] = &[
        (
            "overflow",
            "pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self, v: u8) { self.x = v + 1; }
             }",
        ),
        (
            "div-zero",
            "pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self, v: u8) { self.x = 100 / v; }
             }",
        ),
        (
            "shift",
            "pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self, v: u8) { self.x = 1 << v; }
             }",
        ),
        (
            "oob",
            "pub struct PlantCL { #[state] pub x: u8, #[state] pub a: [u8; 4], #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self, v: u8) { self.x = self.a[v as usize]; }
             }",
        ),
        (
            "slot-lifecycle",
            "pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self) { self.x = *self.req.peek(); }
             }",
        ),
        (
            "batch-full",
            "pub struct PlantCL { #[state] pub x: u8, #[pending] pub b: PendingBatch<u8, 1> }
             #[cl_impl] impl PlantCL {
                 #[once] pub fn go(&mut self) {
                     self.b.push(1);
                     self.b.push(2);
                 }
             }",
        ),
        (
            "poison",
            "pub struct PlantCL { #[state] pub x: u8, #[state(uninit)] pub p: Poison<u8>, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self) { self.x = *self.p.get(); }
             }",
        ),
        (
            "next-invalid",
            "pub struct PlantCL { #[state] pub x: u8, #[next] pub x_next: Next<u8>, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self) { self.x = *self.x_next.peek(); }
             }",
        ),
        (
            "assert",
            "pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self, v: u8) {
                     assert!(v < 10);
                     self.x = v;
                 }
             }",
        ),
        (
            "option-unwrap",
            "pub struct PlantCL { #[state] pub x: u8, #[state] pub o: Option<u8>, #[pending] pub req: Pending<u8> }
             #[cl_impl] impl PlantCL {
                 #[callee] pub fn go(&mut self) { self.x = self.o.unwrap(); }
             }",
        ),
    ];
    for (class, body) in cases {
        let src = format!(
            "use ratchet::{{cl_component, cl_impl, Pending, PendingBatch, Next, Poison}};
             #[cl_component(synth)]
             {body}"
        );
        let enc = encode(&[&src], &EncodeConfig::new("PlantCL"))
            .unwrap_or_else(|e| panic!("{class}: encode refused: {e}"));
        let ts = &enc.ts;
        let (class_name, bad) = ts
            .obligations
            .iter()
            .find(|(c, _)| c == class)
            .unwrap_or_else(|| {
                panic!(
                    "{class}: obligation class absent (have {:?})",
                    ts.obligation_classes()
                )
            });
        let (z, c) = ts.bmc(2, bad);
        assert!(z.is_sat() && c.is_sat(), "{class}: BMC not SAT on both solvers");
        // Replay witness inputs through the encoded TS.
        let model = z.model().expect("SAT model");
        let per_cycle = ts.witness_inputs(&model, 2);
        let mut state = ts.initial_state();
        let mut seen = false;
        for inputs in &per_cycle {
            let (_, next, _, _legal, violated) = ts.eval_tick(&state, inputs);
            if violated.iter().any(|v| v == class_name) {
                seen = true;
            }
            state = next;
        }
        assert!(seen, "{class}: witness replay did not violate the class");
        println!(
            "negative control {class}: SAT both solvers (z3 {:.3}s cvc5 {:.3}s), replay violates",
            z.elapsed.as_secs_f64(),
            c.elapsed.as_secs_f64()
        );
    }
}

// ---------- G2: safety obligations over the corpus ----------

/// Per-component safety verdicts. Classification:
/// - proven: auto-invariant inductive (mutual induction with
///   obligations) and obligations UNSAT under it, both solvers
/// - bmc-clean: obligations SAT under the (weak) auto-invariant
///   but unreachable within BMC-6 from init, both solvers
/// - bmc-sat: obligation reachable within BMC-6 (genuine)
/// - unknown: a solver timed out (tabled, never green)
/// - refused: named encoder refusal
/// The expected sets are asserted exactly; a verdict change
/// is a visible event. Solver times print per component.
#[test]
fn g2_safety_corpus() {
    if !solver_gate("g2_safety_corpus") {
        return;
    }
    if std::env::var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS").is_err() {
        std::env::set_var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "20");
    }
    use ratchet_formal::smt::Expr;
    let mut proven: Vec<&str> = Vec::new();
    let mut bmc_clean: Vec<&str> = Vec::new();
    let mut bmc_sat: Vec<&str> = Vec::new();
    let mut unknown: Vec<&str> = Vec::new();
    let mut refused: Vec<&str> = Vec::new();
    for entry in STDLIB_CORPUS {
        let enc = match encode_corpus_entry(entry) {
            Ok(e) => e,
            Err(_) => {
                refused.push(entry.name);
                continue;
            }
        };
        let ts = &enc.ts;
        let inv = ts.auto_invariant.clone().unwrap_or(Expr::Bool(true));
        let bad = ts.obligations_bad();
        let proof = ts.prove_safety(&inv, &bad);
        println!("{} classes={:?} {}", entry.name, ts.obligation_classes(), proof.summary());
        let any_unknown = [&proof.base, &proof.step, &proof.safety]
            .iter()
            .any(|p| !p.0.is_sat() && !p.0.is_unsat() || !p.1.is_sat() && !p.1.is_unsat());
        if proof.proven() && !any_unknown {
            proven.push(entry.name);
        } else if any_unknown {
            unknown.push(entry.name);
        } else {
            let (z, c) = ts.bmc(6, &bad);
            println!(
                "  BMC-6: z3 {} {:.3}s cvc5 {} {:.3}s",
                if z.is_sat() { "SAT" } else if z.is_unsat() { "UNSAT" } else { "UNKNOWN" },
                z.elapsed.as_secs_f64(),
                if c.is_sat() { "SAT" } else if c.is_unsat() { "UNSAT" } else { "UNKNOWN" },
                c.elapsed.as_secs_f64()
            );
            if z.is_sat() && c.is_sat() {
                bmc_sat.push(entry.name);
            } else if z.is_unsat() && c.is_unsat() {
                bmc_clean.push(entry.name);
            } else {
                unknown.push(entry.name);
            }
        }
    }
    println!(
        "G2 verdicts: proven {} bmc-clean {} bmc-sat {bmc_sat:?} unknown {unknown:?} refused {refused:?}",
        proven.len(),
        bmc_clean.len()
    );
    assert_eq!(refused, Vec::<&str>::new());
    // IncrStage req+1 overflows at u64::MAX: genuine, reachable.
    assert_eq!(bmc_sat, vec!["IncrStage"]);
    // Core proven set is exact; BufferValidReadyCL (hierarchy
    // encoding, C2 G2) proves on an idle machine and may
    // table as unknown under load (allowlisted below).
    for name in [
        "ArbiterCL",
        "SourceCL",
        "StreamRegisterCL",
        "FallThroughRegisterCL",
        "PipeValidCL",
        "PipeReadyCL",
        "ChiselArbiterCL",
        "ChiselRrArbiterCL",
        "ChiselLockUntilReleaseRrArbiterCL",
        "PrimArbiterFixedCL",
    ] {
        assert!(proven.contains(&name), "{name} must prove, proven={proven:?}");
    }
    for name in &proven {
        assert!(
            *name == "BufferValidReadyCL"
                || [
                    "ArbiterCL",
                    "SourceCL",
                    "StreamRegisterCL",
                    "FallThroughRegisterCL",
                    "PipeValidCL",
                    "PipeReadyCL",
                    "ChiselArbiterCL",
                    "ChiselRrArbiterCL",
                    "ChiselLockUntilReleaseRrArbiterCL",
                    "PrimArbiterFixedCL",
                ]
                .contains(name),
            "unexpected proven {name}"
        );
    }
    // Unknowns are solver timeouts, tabled by name: log-array
    // sink BMC, Execute caller-env BMC, LRU safety (large
    // unrolled helper bodies), SerDiv BMC on one solver.
    for name in &unknown {
        assert!(
            [
                "SinkCL",
                "ExecuteCL",
                "PseudoLruCL",
                "TrueLruCL",
                // Corpus admission 4: set-indexed LRU
                // wrappers, same helper-unroll safety
                // Unknown class (step 6,530 / 16,850).
                "SeqPlruCL",
                "SetAssocLruCL",
                // FpDivSqrtCL: loop-bound + div-zero proven
                // inductive pair-required; slot-lifecycle
                // safety leg Unknown at 20 s both engines,
                // BMC-6 z3 UNSAT / cvc5 Unknown (tabled).
                "FpDivSqrtCL",
                "SerDivCL",
                "MultiplierCL",
                // BMC timeouts are load-sensitive; these
                // discharge clean on an idle machine (see
                // verdict table) but may time out under load.
                "TopCL",
                "BufferValidReadyCL",
                "TopPipelineCL",
                "GearboxCL",
                "ChiselLockingArbiterCL",
                "ChiselLockingRrArbiterCL",
                "CcStreamArbiterCL",
            ]
                .contains(name),
            "unexpected unknown verdict: {name}"
        );
    }
    assert_eq!(
        proven.len() + bmc_clean.len() + bmc_sat.len() + unknown.len() + refused.len(),
        STDLIB_CORPUS.len()
    );
}

// ---------- G3: invariant discharge across corpus ----------

/// Component invariants beyond the auto-invariant, discharged
/// by mutual induction with the safety obligations
/// (prove_safety with bad = ¬invariant under auto∧invariant).
/// Each row: corpus name, invariant description, state-leaf
/// bound (leaf, max) checked as leaf <= max.
#[test]
fn g3_component_invariants() {
    if !solver_gate("g3_component_invariants") {
        return;
    }
    use ratchet_formal::smt::{Expr, Sort};
    // (component, leaf, bound, pending leaf counted too)
    // Queue invariants must count the pending push slot:
    // count alone is not inductive (a valid push_req at
    // count == depth commits to depth+1 in the abstract
    // state; the rdy guard only stops new enqueues).
    let rows: &[(&str, &str, u128, Option<&str>)] = &[
        ("BypassQueueCL", "count", 4, Some("push_req.valid")),
        ("PipeQueueCL", "count", 4, Some("push_req.valid")),
        ("NormalQueueCL", "count", 4, Some("push_req.valid")),
        ("CcFifoCL", "count", 4, Some("push_batch.len")),
        // CcFifoFallThroughCL count invariant needs a
        // stronger fall-through coherence clause; not yet
        // discharged (named open item, G4 report).
        ("PrimFifoSyncCL", "count", 4, Some("push_batch.len")),
        // Corpus admission 4: slice-index bounds (mux wraps
        // at RATIO-1 = 1 / N-1 = 3 in commit).
        ("DownConverterCL", "mux", 1, None),
        ("UnpackCL", "mux", 3, None),
        // SyncFifoCL level invariant likewise needs its
        // head/tail coherence clause; open item.
        // ArbiterCL rr_ptr invariant needs rr_ptr_next
        // coherence; open item.
    ];
    for (name, leaf, bound, pending) in rows {
        let entry = STDLIB_CORPUS.iter().find(|e| e.name == *name).unwrap();
        let enc = encode_corpus_entry(entry).unwrap();
        let ts = &enc.ts;
        let sort = ts.state_sort(leaf).unwrap_or_else(|| {
            panic!(
                "{name}: leaf {leaf} not in state {:?}",
                ts.state.iter().map(|v| &v.name).collect::<Vec<_>>()
            )
        });
        let width = match sort {
            Sort::Bv(w) => w,
            _ => panic!("{name}: leaf {leaf} not BV"),
        };
        // count <= bound, and a valid pending push implies
        // count < bound (spelled without addition: BV wrap
        // would let count = 2^32-1 satisfy count+1 <= bound).
        let mut inv_leaf = Expr::ule(
            Expr::var(leaf.to_string(), sort),
            Expr::bv(*bound, width),
        );
        if let Some(p) = pending {
            // Pending leaf is Bool (slot valid) or Int
            // (batch occupancy).
            let p_active = match ts.state_sort(p) {
                Some(Sort::Bool) => {
                    Expr::var(p.to_string(), Sort::Bool)
                }
                Some(Sort::Int) => Expr::ugt(
                    Expr::var(p.to_string(), Sort::Int),
                    Expr::int(0),
                ),
                other => panic!("{name}: pending leaf {p} sort {other:?}"),
            };
            inv_leaf = Expr::and(vec![
                inv_leaf,
                Expr::or(vec![
                    p_active.not(),
                    Expr::ult(
                        Expr::var(leaf.to_string(), sort),
                        Expr::bv(*bound, width),
                    ),
                    // A pending pop frees the slot the push
                    // will take at COMMIT (NormalQueue rdy).
                    Expr::var("pop_req.valid".to_string(), Sort::Bool),
                ]),
            ]);
        }
        let auto = ts.auto_invariant.clone().unwrap_or(Expr::Bool(true));
        let mut inv_parts = vec![auto, inv_leaf.clone()];
        // Queue slot coherence: a pending pop implies a
        // nonempty queue; a bypassed marker implies the push
        // slot it bypasses is still valid.
        if ts.state_sort("pop_req.valid").is_some() {
            inv_parts.push(Expr::or(vec![
                Expr::var("pop_req.valid".to_string(), Sort::Bool).not(),
                Expr::ugt(
                    Expr::var("count".to_string(), sort),
                    Expr::bv(0, width),
                ),
            ]));
        }
        if ts.state_sort("bypassed.valid").is_some() {
            let push_active =
                if ts.state_sort("push_req.valid").is_some() {
                    Expr::var("push_req.valid".to_string(), Sort::Bool)
                } else {
                    Expr::ugt(
                        Expr::var("push_batch.len".to_string(), Sort::Int),
                        Expr::int(0),
                    )
                };
            inv_parts.push(Expr::or(vec![
                Expr::var("bypassed.valid".to_string(), Sort::Bool).not(),
                push_active,
            ]));
        }
        let inv = Expr::and(inv_parts);
        let proof = ts.prove_safety(&inv, &inv_leaf.not());
        println!("{name} invariant {leaf} <= {bound}: {}", proof.summary());
        assert!(
            proof.proven(),
            "{name}: invariant {leaf} <= {bound} not proven: {}",
            proof.summary()
        );
    }
}

// ---------- G3: witness simulator re-drive ----------

/// Planted violation on a real component: BypassQueueCL
/// count <= 1 at N=2 is false. BMC finds the witness; the
/// witness inputs re-drive the simulator (tick_parts, in
/// schedule order) and the violation is observed in the
/// simulator state, upgrading spike judgment call 10 from
/// encoded-TS replay to simulator re-drive.
#[test]
fn g3_witness_simulator_redrive() {
    if !solver_gate("g3_witness_simulator_redrive") {
        return;
    }
    use ratchet::Sim as _Sim;
    use ratchet_stdlib::BypassQueueCL;
    use ratchet_formal::smt::{Expr, Sort};
    let enc = encode(
        &stdlib_sources("lib"),
        &EncodeConfig::new("BypassQueueCL")
            .type_param("T", "u64")
            .const_param("N", 2),
    )
    .expect("encode BypassQueueCL");
    let ts = &enc.ts;
    // Bad: count > 1 at the start of a tick.
    let bad = Expr::ugt(
        Expr::var("count".to_string(), Sort::Bv(32)),
        Expr::bv(1, 32),
    );
    let (z, c) = ts.bmc(4, &bad);
    assert!(z.is_sat() && c.is_sat(), "planted count<=1 must be SAT");
    let model = z.model().expect("SAT model");
    println!("witness trace:\n{}", ts.render_trace(&model, 4));
    let per_cycle = ts.witness_inputs(&model, 4);
    // Re-drive the simulator with the witness inputs.
    let mut sim = _Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 2>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    bind(&mut enq, &q, BypassQueueCL::enq_ref());
    bind(&mut deq, &q, BypassQueueCL::deq_ref());
    bind(&mut peek, &q, BypassQueueCL::peek_ref());
    let enq_id = sim.declare_external(&enq);
    let deq_id = sim.declare_external(&deq);
    let peek_id = sim.declare_external(&peek);
    sim.elaborate().expect("elaborate");
    let mut violated_at = None;
    for (cycle, inputs) in per_cycle.iter().enumerate() {
        if q.borrow().count > 1 {
            violated_at = Some(cycle);
            break;
        }
        let want_enq = inputs.get("enq_called").copied().unwrap_or(0) != 0;
        let want_deq = inputs.get("deq_called").copied().unwrap_or(0) != 0;
        let want_peek = inputs.get("peek_called").copied().unwrap_or(0) != 0;
        let val = inputs.get("enq_arg0").copied().unwrap_or(0) as u64;
        let mut got = (false, false, false);
        {
            let mut enq_part = || {
                if want_enq {
                    got.0 = enq.try_call(val).is_some();
                }
            };
            let mut deq_part = || {
                if want_deq {
                    got.1 = deq.try_call(()).is_some();
                }
            };
            let mut peek_part = || {
                if want_peek {
                    got.2 = peek.try_call(()).is_some();
                }
            };
            sim.tick_parts(&mut [
                (enq_id, &mut enq_part),
                (deq_id, &mut deq_part),
                (peek_id, &mut peek_part),
            ]);
        }
        // Simulator acceptance must match the witness calls:
        // the witness is legal in the encoded TS, and the
        // differential gate says legality agrees.
        assert_eq!(got.0, want_enq, "enq acceptance cycle {cycle}");
        assert_eq!(got.1, want_deq, "deq acceptance cycle {cycle}");
        assert_eq!(got.2, want_peek, "peek acceptance cycle {cycle}");
    }
    if violated_at.is_none() && q.borrow().count > 1 {
        violated_at = Some(per_cycle.len());
    }
    let cycle = violated_at.expect("simulator re-drive must observe count > 1");
    println!(
        "witness re-drive: simulator count={} > 1 at cycle {cycle}",
        q.borrow().count
    );
}

// ---------- G3: StorageManager seam ----------

/// The full StorageManager block now encodes (DEPTH=4, one
/// thread, unit batch caps, order witnesses from its
/// declare_schedule). The seam that remains: discharge is
/// still over the count projection (spike), because the full
/// encoding's step is ~127k assignments (loop-bound unrolls)
/// and solver discharge over it is not yet feasible; the
/// full encoding is differentially spot-checked concretely
/// here, and the projection invariant discharge stands.
#[test]
fn g3_storage_manager_full_encode() {
    let src = include_str!("corpus/storage_manager.rs");
    let cfg = EncodeConfig::new("StorageManager")
        .type_param("T", "u64")
        .const_param("DEPTH", 4)
        .const_param("NUM_THREADS", 1)
        .const_param("MAX_ALLOCS", 1)
        .const_param("MAX_INSERTS", 1)
        .const_param("MAX_SQUASHES", 1)
        .const_param("MAX_RELEASES", 1)
        .const_param("MAX_POPS", 1)
        .const_param("MAX_CLEARS", 1)
        .const_param("MAX_RESETS", 1)
        .const_param("MAX_WRITE_ENTRIES", 1)
        .const_param("MAX_PEEK_ADVANCES", 1)
        .bool_param("SUPPORT_SQUASH_AT_IDX", false)
        .bool_param("ENABLE_PEEK_PORT", false)
        .order_before("alloc", "insert_after")
        .order_before("insert_after", "push_back")
        .order_before("push_back", "count")
        .order_before("push_back", "is_full")
        .order_before("insert_after", "get_by_index");
    let enc = encode(&[src], &cfg).expect("full StorageManager encodes");
    let ts = &enc.ts;
    println!(
        "StorageManager full encode: state={} inputs={} step={} oblig={:?}",
        ts.state.len(),
        ts.inputs.len(),
        ts.step.len(),
        ts.obligation_classes()
    );
    // Concrete spot-check: idle ticks are legal and stable in
    // free_count after boot.
    let mut state = ts.initial_state();
    for cycle in 0..4 {
        let inputs: BTreeMap<String, u128> =
            ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
        let (_, next, _, legal, violated) = ts.eval_tick(&state, &inputs);
        assert!(legal, "idle cycle {cycle} illegal");
        assert!(
            violated.is_empty(),
            "idle cycle {cycle} violations {violated:?}"
        );
        state = next;
    }
    println!(
        "StorageManager idle: free_count={} boot={}",
        state["free_count"], state["boot"]
    );
}

// ---------- encoder regression: bare None pattern + guard fallthrough ----------

/// syn parses a bare `None` pattern as an identifier binding;
/// the encoder must resolve it as the Option variant pattern
/// (and a failed match guard must fall through to later arms).
/// Before the fix, `None => ..` arms were unconditional, every
/// later arm was dead, and linked-list walks of the
/// StorageManager shape (reachable/count_entries) encoded as
/// no-ops returning zero/false.
#[test]
fn encoder_bare_none_pattern_and_guard_fallthrough() {
    const WALK: &str = "
use ratchet::{cl_component, cl_impl};
#[cl_component]
pub struct WalkCL {
    #[state(default = [None; 4])] pub nxt: [Option<usize>; 4],
    #[state(default = None)] pub head: Option<usize>,
    #[state(default = 0)] pub out: usize,
}
impl WalkCL { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl] impl WalkCL {
    fn reachable(&self, idx: usize) -> bool {
        let mut curr = self.head;
        let mut steps = 0;
        while steps < 4 {
            match curr {
                None => return false,
                Some(c) if c == idx => return true,
                Some(c) => curr = self.nxt[c],
            }
            steps += 1;
        }
        false
    }
    fn count_entries(&self) -> usize {
        let mut cnt = 0;
        let mut curr = self.head;
        let mut steps = 0;
        while steps < 4 {
            match curr {
                None => break,
                Some(c) => { cnt += 1; curr = self.nxt[c]; }
            }
            steps += 1;
        }
        cnt
    }
    #[callee] pub fn is_reachable(&self, idx: usize) -> bool { self.reachable(idx) }
    #[callee] pub fn count(&self) -> usize { self.count_entries() }
    #[callee] pub fn classify(&mut self) {
        match self.head {
            None => self.out = 1,
            Some(c) => self.out = c + 10,
        }
    }
}
";
    let enc = encode(&[WALK], &EncodeConfig::new("WalkCL")).expect("encode WalkCL");
    let ts = &enc.ts;
    let run = |mods: &[(&str, u128)], arg: u128| {
        let mut inputs: BTreeMap<String, u128> =
            ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
        inputs.insert("count_called".into(), 1);
        inputs.insert("is_reachable_called".into(), 1);
        inputs.insert("is_reachable_arg0".into(), arg);
        inputs.insert("classify_called".into(), 1);
        let mut st = ts.initial_state();
        for (k, v) in mods {
            st.insert(k.to_string(), *v);
        }
        ts.step_concrete(&st, &inputs)
    };
    // Chain 0 -> 1 -> 2: count 3, reachable(2), classify Some(0).
    let chain = [
        ("head.is_some", 1),
        ("head.value", 0),
        ("nxt[0].is_some", 1),
        ("nxt[0].value", 1),
        ("nxt[1].is_some", 1),
        ("nxt[1].value", 2),
    ];
    let (next, outputs, _) = run(&chain, 2);
    assert_eq!(outputs["count_ret"], 3, "count_entries walk");
    assert_eq!(outputs["is_reachable_ret"], 1, "reachable(2) via guard fallthrough");
    assert_eq!(next["out"], 10, "classify Some arm");
    let (_, outputs, _) = run(&chain, 3);
    assert_eq!(outputs["is_reachable_ret"], 0, "reachable(3) absent");
    // Empty list: count 0, not reachable, classify None arm.
    let (next, outputs, _) = run(&[], 0);
    assert_eq!(outputs["count_ret"], 0);
    assert_eq!(outputs["is_reachable_ret"], 0);
    assert_eq!(next["out"], 1, "classify None arm");
}

// ---------- sliced step proof differential ----------

/// `prove_step_sliced` (COI slice + constant propagation)
/// agrees with the full unrolled `prove_invariant` step on
/// a corpus component, and a planted false goal is SAT
/// under the sliced query (slicing does not manufacture
/// UNSAT).
#[test]
fn sliced_step_proof_differential() {
    if !solver_gate("sliced_step_proof_differential") {
        return;
    }
    use ratchet_formal::smt::Expr;
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "FetchCL")
        .expect("FetchCL corpus entry");
    let enc = encode_corpus_entry(entry).expect("encode FetchCL");
    let ts = &enc.ts;
    // Redir coherence invariant (inductive; also discharged
    // full-unroll in c2).
    let inv = Expr::implies(
        Expr::bool_var("redir.valid"),
        Expr::bool_var("redir.consumed"),
    );
    let mut assume = vec![inv.clone()];
    if let Some(auto) = &ts.auto_invariant {
        assume.push(auto.clone());
    }
    let proof = ts.prove_step_sliced(&BTreeMap::new(), &assume, &[], &[inv.clone()]);
    println!("sliced FetchCL redir coherence: {}", proof.summary());
    assert!(proof.proven(), "sliced step must prove: {}", proof.summary());
    let (_, step) = ts.prove_invariant(&inv);
    assert!(
        step.0.is_unsat() && step.1.is_unsat(),
        "full step must agree UNSAT"
    );
    // Planted false goal: redir never valid is not preserved.
    let false_goal = Expr::bool_var("redir.valid").not();
    let proof = ts.prove_step_sliced(&BTreeMap::new(), &assume, &[], &[false_goal]);
    println!("sliced planted redir invalid: {}", proof.summary());
    assert!(
        proof.result.0.is_sat() && proof.result.1.is_sat(),
        "planted goal must be SAT: {}",
        proof.summary()
    );
}
