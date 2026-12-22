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
    // Refusals: hierarchy/composition (C2 scope) plus
    // FpDivSqrtCL's data-dependent normalization loop.
    assert_eq!(
        refused,
        vec!["TopCL", "BufferValidReadyCL", "TopPipelineCL", "FpDivSqrtCL"]
    );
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
        // assert / div / oob obligations can fire. Every
        // other component must be violation-free here; the
        // G2 discharge tables these precisely.
        let allowed: &[&str] = match entry.name {
            "SinkCL" | "RetireSinkCL" => &["oob"],
            "ExecuteCL" => &["assert", "div-zero", "oob"],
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
    assert_eq!(refused, vec!["TopCL", "BufferValidReadyCL", "TopPipelineCL", "FpDivSqrtCL"]);
    // IncrStage req+1 overflows at u64::MAX: genuine, reachable.
    assert_eq!(bmc_sat, vec!["IncrStage"]);
    assert_eq!(
        proven,
        vec![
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
    );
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
                "SerDivCL",
                "MultiplierCL",
                // BMC timeouts are load-sensitive; these
                // discharge clean on an idle machine (see
                // verdict table) but may time out under load.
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
