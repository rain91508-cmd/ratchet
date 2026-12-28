//! Spike gates G1–G3 (docs/FORMAL_SPIKE.md). Solver paths via
//! RATCHET_FORMAL_Z3 / RATCHET_FORMAL_CVC5 (default: PATH).

use ratchet::{bind, Caller, Sim};
use ratchet_formal::corpus::*;
use ratchet_formal::prop::Prop;
use ratchet_formal::smt::{Expr, Query};
use ratchet_formal::{encode, solver_gate, EncodeConfig};
use ratchet_stdlib::BypassQueueCL;
use std::collections::BTreeMap;

#[path = "corpus/storage_manager.rs"]
mod storage_manager;
use storage_manager::StorageManager;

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

fn bypass_encoded() -> ratchet_formal::Encoded {
    let src = include_str!("../../ratchet-stdlib/src/lib.rs");
    encode(
        &[src],
        &EncodeConfig::new("BypassQueueCL")
            .type_param("T", "u64")
            .const_param("N", 2),
    )
    .expect("encode BypassQueueCL")
}

// ---------- G1: differential, encoded transition vs simulator --

#[test]
fn g1_bypass_queue_differential() {
    let enc = bypass_encoded();
    let ts = &enc.ts;
    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 2>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    bind(&mut enq, &q, BypassQueueCL::enq_ref());
    bind(&mut deq, &q, BypassQueueCL::deq_ref());
    bind(&mut peek, &q, BypassQueueCL::peek_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&peek);
    sim.elaborate().expect("elaborate");

    let mut state = ts.initial_state();
    let mut rng = Lcg(0x5eed);
    let mut cycles = 0usize;
    for trial in 0..200 {
        // reset both sides per trial by rebuilding
        let mut sim = Sim::new();
        let q = sim.add(BypassQueueCL::<u64, 2>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &q, BypassQueueCL::enq_ref());
        bind(&mut deq, &q, BypassQueueCL::deq_ref());
        bind(&mut peek, &q, BypassQueueCL::peek_ref());
        sim.declare_external(&enq);
        sim.declare_external(&deq);
        sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _cycle in 0..24 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let want_peek = rng.below(3) == 0;
            let val = rng.below(1000);
            let mut got = (false, None, None);
            sim.tick_with(|| {
                if want_enq {
                    got.0 = enq.try_call(val).is_some();
                }
                if want_deq {
                    got.1 = deq.try_call(());
                }
                if want_peek {
                    got.2 = peek.try_call(());
                }
            });
            let mut inputs = BTreeMap::new();
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _leaves) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "deq return trial {trial}");
            }
            if let Some(v) = got.2 {
                assert_eq!(outputs["peek_ret"], v as u128, "peek return trial {trial}");
            }
            let b = q.borrow();
            assert_eq!(next["count"], b.count as u128, "count trial {trial}");
            assert_eq!(next["head"], b.head as u128, "head trial {trial}");
            assert_eq!(next["tail"], b.tail as u128, "tail trial {trial}");
            assert_eq!(
                next["push_req.valid"],
                b.push_req.valid() as u128,
                "push valid trial {trial}"
            );
            assert_eq!(
                next["pop_req.valid"],
                b.pop_req.valid() as u128,
                "pop valid trial {trial}"
            );
            assert_eq!(
                next["bypassed.valid"],
                b.bypassed.valid() as u128,
                "bypassed valid trial {trial}"
            );
            drop(b);
            state = next;
            cycles += 1;
        }
        let _ = (&sim, &state);
    }
    println!("G1 BypassQueue differential: {cycles} cycles agree");
    let _ = state;
}

// ---------- G2: invariant discharge + negative control ----------

#[test]
fn g2_bypass_queue_invariant() {
    if !solver_gate("g2_bypass_queue_invariant") { return; }
    let enc = bypass_encoded();
    let inv = bypass_queue_invariant(2);
    let proof = enc.ts.prove_safety(&inv, &Expr::Bool(false));
    println!("G2 BypassQueue invariant: {}", proof.summary());
    assert!(proof.proven(), "invariant not proven: {}", proof.summary());
}

#[test]
fn g2_bypass_queue_mutated_block_negative_control() {
    if !solver_gate("g2_bypass_queue_mutated_block_negative_control") { return; }
    // Mutate the commit count increment; count <= N must fail.
    let src = include_str!("../../ratchet-stdlib/src/lib.rs");
    let mutated = src.replacen(
        "self.count += 1;\n            }\n        }\n    }\n}\n\n#[cl_component(synth)]\npub struct PipeQueueCL",
        "self.count += 2;\n            }\n        }\n    }\n}\n\n#[cl_component(synth)]\npub struct PipeQueueCL",
        1,
    );
    assert_ne!(mutated, src, "mutation anchor not found");
    let enc = encode(
        &[&mutated],
        &EncodeConfig::new("BypassQueueCL")
            .type_param("T", "u64")
            .const_param("N", 2),
    )
    .expect("encode mutated");
    let bad = Expr::ugt(Expr::bv_var("count", 32), Expr::bv(2, 32));
    let (z, c) = enc.ts.bmc(6, &bad);
    println!(
        "G2 mutated BypassQueue BMC: z3 sat={} {:.3}s cvc5 sat={} {:.3}s",
        z.is_sat(),
        z.elapsed.as_secs_f64(),
        c.is_sat(),
        c.elapsed.as_secs_f64()
    );
    assert!(z.is_sat(), "mutated block must SAT");
    // Replay witness inputs concretely; violation must appear.
    let model = z.model().unwrap();
    println!("{}", enc.ts.render_trace(model, 6));
    let mut state = enc.ts.initial_state();
    let mut violated_at = None;
    for t in 0..6 {
        let mut inputs = BTreeMap::new();
        for v in &enc.ts.inputs {
            inputs.insert(
                v.name.clone(),
                model.get(&format!("{}@{t}", v.name)).copied().unwrap_or(0),
            );
        }
        if state["count"] > 2 {
            violated_at = Some(t);
            break;
        }
        let (next, _, _) = enc.ts.step_concrete(&state, &inputs);
        state = next;
    }
    if state["count"] > 2 && violated_at.is_none() {
        violated_at = Some(6);
    }
    assert!(violated_at.is_some(), "witness did not replay to violation");
    println!("G2 mutated witness replayed: count>2 at cycle {:?}", violated_at);
}

#[test]
fn g2_storage_manager_free_count_invariant() {
    if !solver_gate("g2_storage_manager_free_count_invariant") { return; }
    let ts = storage_manager_projection();
    let inv = sm_invariant();
    let proof = ts.prove_safety(&inv, &Expr::Bool(false));
    println!("G2 StorageManager free-count invariant: {}", proof.summary());
    assert!(proof.proven(), "SM invariant not proven: {}", proof.summary());
    // BMC sanity at depth 10 for the same bad state.
    let bad = Expr::eq(
        Expr::add(Expr::int_var("free"), Expr::int_var("cnt")),
        Expr::int(4),
    )
    .not();
    let (z, c) = ts.bmc(10, &bad);
    println!(
        "G2 SM BMC depth10: z3 unsat={} {:.3}s cvc5 unsat={} {:.3}s",
        z.is_unsat(),
        z.elapsed.as_secs_f64(),
        c.is_unsat(),
        c.elapsed.as_secs_f64()
    );
    assert!(z.is_unsat());
}

// ---------- G1/G3: StorageManager sim differential + P1/P2 -----

type Sm = StorageManager<u64, 4, 1, false, true, 2, 1, 1, 1, 1, 1, 1, 1, 1>;

struct SmSim {
    sim: Sim,
    handle: ratchet::CompHandle<Sm>,
    alloc: Caller<(usize, Option<u64>), usize>,
    push: Caller<usize, Option<usize>>,
    pop: Caller<usize, ()>,
    release: Caller<usize, ()>,
    clear: Caller<usize, ()>,
    reset: Caller<Option<usize>, ()>,
    count: Caller<usize, usize>,
}

fn sm_sim() -> SmSim {
    let mut sim = Sim::new();
    let handle = sim.add(Sm::construct());
    macro_rules! caller {
        ($m:ident) => {{
            let mut c = Caller::unbound();
            bind(&mut c, &handle, Sm::$m());
            sim.declare_external(&c);
            c
        }};
    }
    let alloc = caller!(alloc_ref);
    let push = caller!(push_back_ref);
    let pop = caller!(pop_front_ref);
    let release = caller!(release_head_ref);
    let clear = caller!(clear_ref);
    let reset = caller!(reset_storage_ref);
    let count = caller!(count_ref);
    SmSim {
        sim,
        handle,
        alloc,
        push,
        pop,
        release,
        clear,
        reset,
        count,
    }
}

#[test]
fn g1_g3_storage_manager_differential_and_props() {
    let ts = storage_manager_projection();
    let p1 = sm_p1();
    let p2 = sm_p2();
    let p1_planted = sm_p1_planted();
    let mut rng = Lcg(0xabcdef);
    let mut total_cycles = 0usize;
    let mut planted_violations = 0usize;
    for trial in 0..60 {
        let mut s = sm_sim();
        // schedule witnesses for the reservation ordering
        s.sim.order_before(s.handle.id(), "alloc", s.handle.id(), "push_back");
        s.sim.order_before(s.handle.id(), "push_back", s.handle.id(), "count");
        s.sim.elaborate().expect("elaborate SM");
        let mut state = ts.initial_state();
        let mut rows: Vec<BTreeMap<String, u128>> = Vec::new();
        for _cycle in 0..24 {
            let want = [
                rng.below(3), // alloc attempts
                rng.below(3), // push
                rng.below(2), // pop
                rng.below(2), // release
                (rng.below(16) == 0) as u64, // clear
                (rng.below(16) == 0) as u64, // reset
            ];
            let mut got = [0u128; 6];
            let mut sim_count = 0usize;
            s.sim.tick_with(|| {
                for _ in 0..want[0] {
                    if s.alloc.try_call((0, Some(7))).is_some() {
                        got[0] += 1;
                    }
                }
                for _ in 0..want[1] {
                    if s.push.try_call(0).map(|o| o.is_some()).unwrap_or(false) {
                        got[1] += 1;
                    }
                }
                for _ in 0..want[2] {
                    if s.pop.try_call(0).is_some() {
                        got[2] += 1;
                    }
                }
                for _ in 0..want[3] {
                    if s.release.try_call(0).is_some() {
                        got[3] += 1;
                    }
                }
                if want[4] == 1 && s.clear.try_call(0).is_some() {
                    got[4] = 1;
                }
                if want[5] == 1 && s.reset.try_call(None).is_some() {
                    got[5] = 1;
                }
                sim_count = s.count.call(0);
            });
            let mut inputs = BTreeMap::new();
            for (i, n) in ["i_alloc", "i_push", "i_pop", "i_rel", "i_clear", "i_reset"]
                .iter()
                .enumerate()
            {
                inputs.insert(n.to_string(), got[i]);
            }
            let (next, _outputs, leaves) = ts.step_concrete(&state, &inputs);
            // sim count() = committed cnt + pending reservations
            // issued this cycle; committed cnt is next["cnt"].
            assert_eq!(
                sim_count as u128,
                next["cnt"] + got[0] + got[1],
                "SM count projection trial {trial}"
            );
            assert_eq!(next["free"] + next["cnt"], 4, "free+cnt trial {trial}");
            rows.push(leaves);
            state = next;
            total_cycles += 1;
        }
        assert_eq!(p1.check_trace(&rows), None, "P1 violated in sim trial {trial}");
        assert_eq!(p2.check_trace(&rows), None, "P2 violated in sim trial {trial}");
        if p1_planted.check_trace(&rows).is_some() {
            planted_violations += 1;
        }
    }
    println!(
        "G1/G3 SM differential: {total_cycles} cycles agree; P1/P2 hold in sim; \
         planted P1' violated in {planted_violations}/60 trials (non-vacuity)"
    );
    assert!(planted_violations > 0, "planted property never exercised");
}

#[test]
fn g3_p1_p2_smt_discharge_and_planted() {
    if !solver_gate("g3_p1_p2_smt_discharge_and_planted") { return; }
    let ts = storage_manager_projection();
    let inv = sm_invariant();
    // P1/P2 stated in the SVA surface (primary), lowering to
    // the identical AST as the combinator API.
    let sva_props = ratchet::sva! {
        census(count, count_at_pop, pop_accepted, reset);
        p1: assert property (@(posedge clk) pop_accepted |-> count_at_pop > 0);
        p2: assert property (@(posedge clk) reset |=> count == 0);
    };
    assert_eq!(sva_props.len(), 2);
    assert_eq!(sva_props[0].prop, sm_p1(), "sva! P1 AST != combinator P1");
    assert_eq!(sva_props[1].prop, sm_p2(), "sva! P2 AST != combinator P2");
    for named in &sva_props {
        let name = named.name.as_deref().unwrap();
        let prop = &named.prop;
        prop.validate(&ts).expect("census");
        let w = prop.window().expect("bounded window") as usize;
        let depth = 8;
        // BMC: bad = some attempt fails.
        let mut q = Query::new();
        ts.unroll(&mut q, depth);
        // Strengthened BMC: proven invariant at every cycle.
        for t in 0..=depth {
            q.assert(ts.state_at(&inv, t));
        }
        let bads: Vec<Expr> = (0..depth - w)
            .map(|t| prop.compile_at(&ts, t, depth).unwrap().not())
            .collect();
        q.assert(Expr::or(bads));
        eprintln!("G3 {name} BMC query built, solving");
        let (z, c) = ratchet_formal::smt::check_both(&q);
        println!(
            "G3 {name} BMC depth{depth}: z3 unsat={} {:.3}s cvc5 unsat={} {:.3}s",
            z.is_unsat(),
            z.elapsed.as_secs_f64(),
            c.is_unsat(),
            c.elapsed.as_secs_f64()
        );
        assert!(z.is_unsat(), "{name} BMC must be UNSAT");
        // Induction: invariant + monitor bad at attempt 0
        // (window ticks unrolled from an invariant state).
        let mut q = Query::new();
        for t in 0..=w {
            ts.unroll_tick(&mut q, t);
        }
        q.assert(ts.state_at(&inv, 0));
        q.assert(prop.compile_at(&ts, 0, w + 1).unwrap().not());
        let (z, c) = ratchet_formal::smt::check_both(&q);
        println!(
            "G3 {name} induction (inv + window {w}): z3 unsat={} {:.3}s cvc5 unsat={} {:.3}s",
            z.is_unsat(),
            z.elapsed.as_secs_f64(),
            c.is_unsat(),
            c.elapsed.as_secs_f64()
        );
        assert!(z.is_unsat(), "{name} induction must be UNSAT");
    }
    let _ = &sva_props;
    // Planted P1' must SAT + replay.
    let prop = sm_p1_planted();
    let depth = 6;
    let mut q = Query::new();
    ts.unroll(&mut q, depth);
    let bads: Vec<Expr> = (0..depth)
        .map(|t| prop.compile_at(&ts, t, depth).unwrap().not())
        .collect();
    q.assert(Expr::or(bads));
    let (z, _c) = ratchet_formal::smt::check_both(&q);
    assert!(z.is_sat(), "planted P1' must SAT");
    let model = z.model().unwrap();
    println!("G3 planted P1' counterexample:\n{}", ts.render_trace(model, depth));
    // Replay inputs concretely; evaluator must flag a cycle.
    let mut state = ts.initial_state();
    let mut rows = Vec::new();
    for t in 0..depth {
        let mut inputs = BTreeMap::new();
        for v in &ts.inputs {
            inputs.insert(
                v.name.clone(),
                model.get(&format!("{}@{t}", v.name)).copied().unwrap_or(0),
            );
        }
        let (next, _, leaves) = ts.step_concrete(&state, &inputs);
        rows.push(leaves);
        state = next;
    }
    let at = prop.check_trace(&rows);
    assert!(at.is_some(), "planted witness did not replay");
    println!("G3 planted P1' replayed: evaluator flags cycle {:?}", at);
}

#[test]
fn g3_monitor_evaluator_differential() {
    if !solver_gate("g3_monitor_evaluator_differential") { return; }
    // Random concrete traces: evaluator verdict vs compiled
    // monitor under SMT with inputs pinned to the trace.
    let ts = storage_manager_projection();
    let props = [sm_p1(), sm_p2(), sm_p1_planted()];
    let mut rng = Lcg(0x1234);
    for trial in 0..12 {
        let depth = 8;
        let mut state = ts.initial_state();
        let mut rows = Vec::new();
        let mut trace_inputs: Vec<BTreeMap<String, u128>> = Vec::new();
        for _ in 0..depth {
            // legal-ish random inputs; clamp alloc/push to guard
            let free_after = {
                // approximate: use state free (pending applied
                // this tick only increases free via pop etc.);
                // step_concrete asserts legality, so generate
                // conservatively.
                state["free"].saturating_sub(state["pa"] + state["pp"])
            };
            let mut inputs = BTreeMap::new();
            let ia = rng.below(3) as u128;
            let ip = rng.below(3) as u128;
            let total = ia + ip;
            let (ia, ip) = if total > free_after {
                (free_after.min(2), 0)
            } else {
                (ia, ip)
            };
            inputs.insert("i_alloc".into(), ia);
            inputs.insert("i_push".into(), ip);
            inputs.insert("i_pop".into(), rng.below(2) as u128);
            inputs.insert("i_rel".into(), rng.below(2) as u128);
            inputs.insert("i_clear".into(), (rng.below(8) == 0) as u128);
            inputs.insert("i_reset".into(), (rng.below(8) == 0) as u128);
            let (next, _, leaves) = ts.step_concrete(&state, &inputs);
            rows.push(leaves);
            trace_inputs.push(inputs);
            state = next;
        }
        for prop in &props {
            let w = prop.window().unwrap() as usize;
            let eval_bad = (0..depth - w).any(|t| prop.eval(&rows, t) == Some(false));
            let mut q = Query::new();
            ts.unroll(&mut q, depth);
            for (t, inputs) in trace_inputs.iter().enumerate() {
                for (n, v) in inputs {
                    q.assert(Expr::eq(
                        Expr::int_var(format!("{n}@{t}")),
                        Expr::int(*v as i128),
                    ));
                }
            }
            let bads: Vec<Expr> = (0..depth - w)
                .map(|t| prop.compile_at(&ts, t, depth).unwrap().not())
                .collect();
            q.assert(Expr::or(bads));
            let (z, _c) = ratchet_formal::smt::check_both(&q);
            assert_eq!(
                z.is_sat(),
                eval_bad,
                "monitor/evaluator disagree trial {trial} prop {prop:?}"
            );
        }
    }
    println!("G3 monitor/evaluator differential: 12 traces x 3 props agree");
}

#[test]
fn g3_census_validation_hard_error() {
    let ts = storage_manager_projection();
    let bad = Prop::Overlap(
        Box::new(Prop::leaf("nonexistent_leaf")),
        Box::new(Prop::cmp("count", ">", 0)),
    );
    let e = bad.validate(&ts).unwrap_err();
    assert!(e.contains("nonexistent_leaf"), "{e}");
    println!("G3 census hard error: {e}");
}


#[test]
fn g3_sva_dsl_grammar() {
    // disable iff, ##[1:3], sequence decl, [*n], $rose, assume/cover
    let props = ratchet::sva! {
        census(req, ack, full, reset);
        sequence handshake;
            req ##[1:3] ack;
        endsequence
        assert property (@(posedge clk) disable iff (reset) handshake);
        assume property (@(posedge clk) !(req && ack));
        cover property (@(posedge clk) full ##1 !full);
        assert property (@(posedge clk) $rose(req) |-> ack [*2]);
    };
    assert_eq!(props.len(), 4);
    assert_eq!(props[1].kind, ratchet_formal::prop::PropKind::Assume);
    assert_eq!(props[2].kind, ratchet_formal::prop::PropKind::Cover);
    println!("G3 sva! grammar: disable iff / ##[1:3] / sequence / [*2] / $rose parse");
}

#[test]
fn g3_sva_dsl_refusals() {
    // Refused constructs name themselves and the fragment.
    for (src, needle) in [
        ("census(a,b); assert property (@(posedge clk) a[*+]);", "[*+]"),
        ("census(a,b); assert property (@(posedge clk) a[=0] |-> b);", "count"),
        // Multi-clock authoring landed 2026-12-27:
        // @(negedge clk) spells natively only; a
        // clocking-event expression still refuses.
        (
            "census(a,b); assert property (@(posedge clk + b) a |-> b);",
            "clocking event expression",
        ),
        ("census(a); assert property (@(posedge clk) unknown_leaf);", "unknown_leaf"),
        ("census(a,b); assert property (@(posedge clk) s_always [1:$] a);", "s_always"),
    ] {
        let err = ratchet_derive::expand_sva(src.parse().unwrap())
            .expect_err("must refuse");
        let msg = err.to_string();
        assert!(msg.contains(needle), "{src}: error {msg:?} lacks {needle:?}");
        println!("G3 sva! refusal: {msg}");
    }
}

#[test]
fn g3_macro_census_fixture() {
    // Attribute form census-validates at macro time against the
    // component's fields; unknown leaf is a compile error
    // (exercised via expand_formal_attr_item directly).
    let item: proc_macro2::TokenStream = quote::quote! {
        pub struct Q { pub count: u32 }
    };
    let ok = ratchet_derive::expand_formal_attr_item(
        "assert_prop",
        "p1, events(pop_accepted), overlap(pop_accepted, count > 0)"
            .parse::<proc_macro2::TokenStream>()
            .unwrap(),
        item.clone(),
    );
    assert!(ok.is_ok(), "valid census must expand: {:?}", ok.err());
    let bad = ratchet_derive::expand_formal_attr_item(
        "assert_prop",
        "p1, overlap(nope, count > 0)"
            .parse::<proc_macro2::TokenStream>()
            .unwrap(),
        item,
    );
    let msg = bad.expect_err("unknown leaf must error").to_string();
    assert!(msg.contains("nope"), "error names leaf: {msg}");
    println!("G3 macro census fixture: {msg}");
}
