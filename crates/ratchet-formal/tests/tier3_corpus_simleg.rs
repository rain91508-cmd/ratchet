//! Tier 3 corpus simulator-leg closure: simulator = encoder
//! differentials for the 38 components previously classified
//! abstracted-gated in docs/FORMAL_TIER3_CORPUS.md (Lean =
//! encoder only). Each harness drives the simulator at the
//! corpus specialization with legal random stimulus, records
//! accepted calls / arguments / returns / downstream
//! acceptance, and asserts the encoder transition system
//! agrees every cycle (legality + observable returns).
//! Combined with the Lean corpus trace replay
//! (tier3_corpus.rs + CorpusDifferential.lean), gated
//! components are simulator = encoder = Lean.

use ratchet::{bind, cl_component, cl_impl, Bits, Caller, ExternalId, Pending, Sim};
use ratchet_formal::corpus::*;
use ratchet_formal::TransitionSystem;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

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
    fn coin(&mut self) -> bool {
        self.below(2) == 0
    }
}

/// Per-cycle recorded simulator observations:
/// (encoder inputs, encoder outputs to compare).
type Rec = Rc<RefCell<(Vec<(String, u128)>, Vec<(String, u128)>)>>;

fn new_rec() -> Rec {
    Rc::new(RefCell::new((Vec::new(), Vec::new())))
}
fn rec_in(rec: &Rec, name: &str, val: u128) {
    rec.borrow_mut().0.push((name.to_string(), val));
}
fn rec_out(rec: &Rec, name: &str, val: u128) {
    rec.borrow_mut().1.push((name.to_string(), val));
}

fn enc_ts(name: &str) -> ratchet_formal::encode::Encoded {
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
    encode_corpus_entry(entry).unwrap_or_else(|e| panic!("{name} encode: {e}"))
}

/// One encoder step from recorded simulator observations.
/// Asserts legality and every recorded output; returns the
/// next boundary state.
fn check(
    name: &str,
    ts: &TransitionSystem,
    state: &BTreeMap<String, u128>,
    rec: &Rec,
) -> BTreeMap<String, u128> {
    let (ins, outs) = rec.borrow().clone();
    let mut inputs: BTreeMap<String, u128> =
        ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
    for (k, v) in &ins {
        assert!(
            inputs.contains_key(k),
            "{name}: recorded input {k} not an encoder input"
        );
        inputs.insert(k.clone(), *v);
    }
    let (_, next, outputs, legal, _) = ts.eval_tick(state, &inputs);
    assert!(legal, "{name}: encoder illegal on simulator tick inputs {inputs:?} state {state:?}");
    for (k, v) in &outs {
        let got = outputs.get(k).unwrap_or_else(|| {
            panic!("{name}: recorded output {k} not an encoder output")
        });
        assert_eq!(
            got, v,
            "{name}: output {k} encoder {got} != simulator {v} inputs {inputs:?} state {state:?}"
        );
    }
    next
}

fn assert_state(name: &str, next: &BTreeMap<String, u128>, fields: &[(&str, u128)]) {
    for (k, v) in fields {
        assert_eq!(
            next.get(*k),
            Some(v),
            "{name}: boundary state {k} encoder {:?} != simulator {v}",
            next.get(*k)
        );
    }
}

fn run_parts(sim: &mut Sim, parts: &mut Vec<(ExternalId, Box<dyn FnMut()>)>) {
    let mut refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
        .iter_mut()
        .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
        .collect();
    sim.tick_parts(&mut refs);
}

/// Bind an external caller; returns (caller, external id).
macro_rules! ext {
    ($sim:expr, $comp:expr, $ty:ty, $method:ident) => {{
        let mut c = Caller::unbound();
        bind(&mut c, $comp, <$ty>::$method());
        let id = $sim.declare_external(&c);
        (c, id)
    }};
    ($sim:expr, $comp:expr, $ty:ty, $method:ident, $idx:expr) => {{
        let mut c = Caller::unbound();
        bind(&mut c, $comp, <$ty>::$method($idx));
        let id = $sim.declare_external(&c);
        (c, id)
    }};
}

/// Part: optionally try_call(arg); record `<name>_called`
/// and, on acceptance, the argument leaves via $args and
/// return leaves via $ret (closures taking &Rec).
macro_rules! call_part {
    ($parts:expr, $id:expr, $rec:expr, $caller:expr, $want:expr, $arg:expr,
     $name:literal, $args:expr, $ret:expr) => {{
        let rec = $rec.clone();
        let caller = $caller.clone();
        let want = $want;
        let arg = $arg;
        let args = $args;
        let ret = $ret;
        $parts.push((
            $id,
            Box::new(move || {
                let got = if want { caller.try_call(arg) } else { None };
                rec_in(&rec, concat!($name, "_called"), got.is_some() as u128);
                if let Some(r) = got {
                    args(&rec);
                    ret(&rec, r);
                }
            }),
        ));
    }};
}

/// Part: always try_call(()); record called + return leaves.
macro_rules! query_part {
    ($parts:expr, $id:expr, $rec:expr, $caller:expr, $name:literal, $ret:expr) => {{
        let rec = $rec.clone();
        let caller = $caller.clone();
        let ret = $ret;
        $parts.push((
            $id,
            Box::new(move || {
                let got = caller.try_call(());
                rec_in(&rec, concat!($name, "_called"), got.is_some() as u128);
                if let Some(r) = got {
                    ret(&rec, r);
                }
            }),
        ));
    }};
}

const TRIALS: usize = 25;
const CYCLES: usize = 32;

// ---------- tranche: enq/deq/peek queues (u64) ----------

macro_rules! queue_u64 {
    ($name:literal, $ty:ty, $construct:expr) => {{
        let enc = enc_ts($name);
        let ts = &enc.ts;
        let mut rng = Lcg(0x51d1 ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let q = sim.add($construct);
            let (enq, enq_id) = ext!(sim, &q, $ty, enq_ref);
            let (deq, deq_id) = ext!(sim, &q, $ty, deq_ref);
            let (peek, peek_id) = ext!(sim, &q, $ty, peek_ref);
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                let rec = new_rec();
                let val = rng.below(1000);
                let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
                call_part!(parts, enq_id, rec, enq, rng.coin(), val, "enq",
                    move |r: &Rec| rec_in(r, "enq_arg0", val as u128),
                    |_: &Rec, _: ()| {});
                call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                    |_: &Rec| {},
                    |r: &Rec, v: u64| rec_out(r, "deq_ret", v as u128));
                query_part!(parts, peek_id, rec, peek, "peek",
                    |r: &Rec, v: u64| rec_out(r, "peek_ret", v as u128));
                run_parts(&mut sim, &mut parts);
                state = check($name, ts, &state, &rec);
                cycles += 1;
            }
        }
        println!("simleg {}: {cycles} cycles simulator = encoder", $name);
        cycles
    }};
}

#[test]
fn simleg_queues_u64() {
    use ratchet_stdlib::fifo_flagship::{
        CcFifoFallThroughCL, CcStreamFifoCL, CcStreamFifoFallThroughCL,
    };
    use ratchet_stdlib::sync_fifo::{SyncFifoBufferedCL, SyncFifoCL};
    use ratchet_stdlib::DelayPipeDeq0CL;
    let mut total = 0;
    total += queue_u64!("DelayPipeDeq0CL", DelayPipeDeq0CL<u64>, DelayPipeDeq0CL::<u64>::construct());
    total += queue_u64!("CcFifoFallThroughCL", CcFifoFallThroughCL<u64, 4>, CcFifoFallThroughCL::<u64, 4>::construct());
    total += queue_u64!("CcStreamFifoCL", CcStreamFifoCL<u64, 4>, CcStreamFifoCL::<u64, 4>::construct());
    total += queue_u64!("CcStreamFifoFallThroughCL", CcStreamFifoFallThroughCL<u64, 4>, CcStreamFifoFallThroughCL::<u64, 4>::construct());
    total += queue_u64!("SyncFifoCL", SyncFifoCL<u64, 4>, SyncFifoCL::<u64, 4>::construct());
    total += queue_u64!("SyncFifoBufferedCL", SyncFifoBufferedCL<u64, 4>, SyncFifoBufferedCL::<u64, 4>::construct());
    println!("simleg queues u64: {total} cycles agree");
}


// Part factories: heterogeneous query/mutator callers as
// per-cycle part builders. Bool argument = want (mutators);
// queries ignore it and always call.
type PartFactory =
    Box<dyn Fn(&Rec, bool, &mut Vec<(ExternalId, Box<dyn FnMut()>)>)>;

fn query_factory<R: 'static>(
    caller: Caller<(), R>,
    id: ExternalId,
    name: &'static str,
    conv: fn(R) -> u128,
) -> PartFactory {
    Box::new(move |rec, _want, parts| {
        let rec = rec.clone();
        let caller = caller.clone();
        parts.push((
            id,
            Box::new(move || {
                let got = caller.try_call(());
                rec_in(&rec, &format!("{name}_called"), got.is_some() as u128);
                if let Some(r) = got {
                    rec_out(&rec, &format!("{name}_ret"), conv(r));
                }
            }),
        ));
    })
}

fn mutator_factory(
    caller: Caller<(), ()>,
    id: ExternalId,
    name: &'static str,
) -> PartFactory {
    Box::new(move |rec, want, parts| {
        let rec = rec.clone();
        let caller = caller.clone();
        parts.push((
            id,
            Box::new(move || {
                let got = if want { caller.try_call(()) } else { None };
                rec_in(&rec, &format!("{name}_called"), got.is_some() as u128);
            }),
        ));
    })
}

macro_rules! queue_extra {
    ($name:literal, $ty:ty, $construct:expr,
     queries: [$(($qmethod:ident, $qname:literal, $qconv:expr)),*],
     mutators: [$(($mmethod:ident, $mname:literal)),*]) => {{
        let enc = enc_ts($name);
        let ts = &enc.ts;
        let mut rng = Lcg(0x51d2 ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let q = sim.add($construct);
            let (enq, enq_id) = ext!(sim, &q, $ty, enq_ref);
            let (deq, deq_id) = ext!(sim, &q, $ty, deq_ref);
            let (peek, peek_id) = ext!(sim, &q, $ty, peek_ref);
            let mut factories: Vec<PartFactory> = Vec::new();
            $( {
                let (c, id) = ext!(sim, &q, $ty, $qmethod);
                factories.push(query_factory(c, id, $qname, $qconv));
            } )*
            $( {
                let (c, id) = ext!(sim, &q, $ty, $mmethod);
                factories.push(mutator_factory(c, id, $mname));
            } )*
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                let rec = new_rec();
                let val = rng.below(1000);
                let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
                call_part!(parts, enq_id, rec, enq, rng.coin(), val, "enq",
                    move |r: &Rec| rec_in(r, "enq_arg0", val as u128),
                    |_: &Rec, _: ()| {});
                call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                    |_: &Rec| {},
                    |r: &Rec, v: u64| rec_out(r, "deq_ret", v as u128));
                query_part!(parts, peek_id, rec, peek, "peek",
                    |r: &Rec, v: u64| rec_out(r, "peek_ret", v as u128));
                for f in &factories {
                    let want = rng.below(4) == 0;
                    f(&rec, want, &mut parts);
                }
                run_parts(&mut sim, &mut parts);
                state = check($name, ts, &state, &rec);
                cycles += 1;
            }
        }
        println!("simleg {} (queries/mutators): {cycles} cycles agree", $name);
        cycles
    }};
}

#[test]
fn simleg_queues_queries_mutators() {
    use ratchet_stdlib::fifo_flagship::{
        CcFifoFallThroughCL, CcStreamFifoCL, CcStreamFifoFallThroughCL,
    };
    use ratchet_stdlib::sync_fifo::{SyncFifoBufferedCL, SyncFifoCL};
    let mut total = 0;
    total += queue_extra!("CcFifoFallThroughCL", CcFifoFallThroughCL<u64, 4>,
        CcFifoFallThroughCL::<u64, 4>::construct(),
        queries: [(usage_ref, "usage", |v: u32| v as u128),
                  (full_ref, "full", |v: bool| v as u128),
                  (empty_ref, "empty", |v: bool| v as u128)],
        mutators: [(flush_ref, "flush"), (clr_ref, "clr")]);
    total += queue_extra!("CcStreamFifoCL", CcStreamFifoCL<u64, 4>,
        CcStreamFifoCL::<u64, 4>::construct(),
        queries: [(usage_ref, "usage", |v: u32| v as u128),
                  (ready_ref, "ready", |v: bool| v as u128),
                  (valid_ref, "valid", |v: bool| v as u128)],
        mutators: [(flush_ref, "flush"), (clr_ref, "clr")]);
    total += queue_extra!("CcStreamFifoFallThroughCL", CcStreamFifoFallThroughCL<u64, 4>,
        CcStreamFifoFallThroughCL::<u64, 4>::construct(),
        queries: [(usage_ref, "usage", |v: u32| v as u128),
                  (ready_ref, "ready", |v: bool| v as u128),
                  (valid_ref, "valid", |v: bool| v as u128)],
        mutators: [(flush_ref, "flush"), (clr_ref, "clr")]);
    total += queue_extra!("SyncFifoCL", SyncFifoCL<u64, 4>,
        SyncFifoCL::<u64, 4>::construct(),
        queries: [(level_ref, "level", |v: u32| v as u128),
                  (writable_ref, "writable", |v: bool| v as u128),
                  (readable_ref, "readable", |v: bool| v as u128)],
        mutators: []);
    total += queue_extra!("SyncFifoBufferedCL", SyncFifoBufferedCL<u64, 4>,
        SyncFifoBufferedCL::<u64, 4>::construct(),
        queries: [(level_ref, "level", |v: u32| v as u128),
                  (writable_ref, "writable", |v: bool| v as u128),
                  (readable_ref, "readable", |v: bool| v as u128)],
        mutators: []);
    println!("simleg queues queries/mutators: {total} cycles agree");
}

// ---------- tranche: Bits queues (PrimFifo, Gearbox) ----------

macro_rules! queue_bits {
    ($name:literal, $ty:ty, $construct:expr, $w:expr,
     queries: [$(($qmethod:ident, $qname:literal, $qconv:expr)),*],
     mutators: [$(($mmethod:ident, $mname:literal)),*]) => {{
        let enc = enc_ts($name);
        let ts = &enc.ts;
        let mut rng = Lcg(0x51d3 ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let q = sim.add($construct);
            let (enq, enq_id) = ext!(sim, &q, $ty, enq_ref);
            let (deq, deq_id) = ext!(sim, &q, $ty, deq_ref);
            let (peek, peek_id) = ext!(sim, &q, $ty, peek_ref);
            let mut factories: Vec<PartFactory> = Vec::new();
            $( {
                let (c, id) = ext!(sim, &q, $ty, $qmethod);
                factories.push(query_factory(c, id, $qname, $qconv));
            } )*
            $( {
                let (c, id) = ext!(sim, &q, $ty, $mmethod);
                factories.push(mutator_factory(c, id, $mname));
            } )*
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                let rec = new_rec();
                let val = rng.below(1 << $w);
                let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
                call_part!(parts, enq_id, rec, enq, rng.coin(),
                    Bits::<$w>::from_u64(val), "enq",
                    move |r: &Rec| rec_in(r, "enq_arg0", val as u128),
                    |_: &Rec, _: ()| {});
                call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                    |_: &Rec| {},
                    |r: &Rec, v: Bits<$w>| rec_out(r, "deq_ret", v.to_u64() as u128));
                // Gearbox deq/peek return Bits<O_DW>=Bits<16>;
                // handled by separate harness below if $w != ret.
                query_part!(parts, peek_id, rec, peek, "peek",
                    |r: &Rec, v: Bits<$w>| rec_out(r, "peek_ret", v.to_u64() as u128));
                for f in &factories {
                    let want = rng.below(4) == 0;
                    f(&rec, want, &mut parts);
                }
                run_parts(&mut sim, &mut parts);
                state = check($name, ts, &state, &rec);
                cycles += 1;
            }
        }
        println!("simleg {}: {cycles} cycles agree", $name);
        cycles
    }};
}

#[test]
fn simleg_prim_fifo() {
    use ratchet_stdlib::fifo_flagship::{PrimFifoPassthroughCL, PrimFifoSyncCL};
    let mut total = 0;
    total += queue_bits!("PrimFifoSyncCL",
        PrimFifoSyncCL<8, 4, false, false, false>,
        PrimFifoSyncCL::<8, 4, false, false, false>::construct(), 8,
        queries: [(depth_ref, "depth", |v: u32| v as u128),
                  (err_ref, "err", |v: bool| v as u128),
                  (full_ref, "full", |v: bool| v as u128),
                  (rdata_ref, "rdata", |v: Bits<8>| v.to_u64() as u128),
                  (rvalid_ref, "rvalid", |v: bool| v as u128),
                  (wready_ref, "wready", |v: bool| v as u128)],
        mutators: [(clr_ref, "clr")]);
    total += queue_bits!("PrimFifoPassthroughCL",
        PrimFifoPassthroughCL<8>,
        PrimFifoPassthroughCL::<8>::construct(), 8,
        queries: [(depth_ref, "depth", |v: u32| v as u128),
                  (err_ref, "err", |v: bool| v as u128),
                  (full_ref, "full", |v: bool| v as u128),
                  (rvalid_ref, "rvalid", |v: bool| v as u128),
                  (wready_ref, "wready", |v: bool| v as u128)],
        mutators: []);
    println!("simleg prim fifo: {total} cycles agree");
}

// ---------- tranche: re-specialized gearbox / lfsr ----------


#[test]
fn simleg_gearbox() {
    use ratchet_stdlib::gearbox::GearboxCL;
    // Re-specialized corpus point GearboxCL<8, 16, LCM=32,
    // false>: LCM = gearbox_lcm(8, 16), constructible.
    type C = GearboxCL<8, 16, 32, false>;
    let enc = enc_ts("GearboxCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9ea7);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (enq, enq_id) = ext!(sim, &dut, C, enq_ref);
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (peek, peek_id) = ext!(sim, &dut, C, peek_ref);
        let (level, level_id) = ext!(sim, &dut, C, level_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let val = rng.below(256);
            call_part!(parts, enq_id, rec, enq, rng.coin(),
                Bits::<8>::from_u64(val), "enq",
                move |r: &Rec| rec_in(r, "enq_arg0", val as u128),
                |_: &Rec, _: ()| {});
            call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                |_: &Rec| {},
                |r: &Rec, v: Bits<16>| rec_out(r, "deq_ret", v.to_u64() as u128));
            query_part!(parts, peek_id, rec, peek, "peek",
                |r: &Rec, v: Bits<16>| rec_out(r, "peek_ret", v.to_u64() as u128));
            query_part!(parts, level_id, rec, level, "level",
                |r: &Rec, v: u32| rec_out(r, "level_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("GearboxCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg GearboxCL: {cycles} cycles agree");
}

// ---------- tranche: step-struct components ----------

#[test]
fn simleg_delta_counter() {
    use ratchet_stdlib::counters::{DeltaCounterCL, DeltaCounterInputs};
    type C = DeltaCounterCL<8, false>;
    let enc = enc_ts("DeltaCounterCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xde17a);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let c = sim.add(C::construct());
        let (step, step_id) = ext!(sim, &c, C, step_ref);
        let (q, q_id) = ext!(sim, &c, C, q_ref);
        let (ov, ov_id) = ext!(sim, &c, C, overflow_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let inp = DeltaCounterInputs::<8> {
                clr: rng.below(8) == 0,
                en: rng.coin(),
                load: rng.below(8) == 0,
                down: rng.coin(),
                delta: Bits::<8>::from_u64(rng.below(16)),
                d: Bits::<8>::from_u64(rng.below(256)),
            };
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            call_part!(parts, step_id, rec, step, rng.below(4) != 0, inp, "step",
                move |r: &Rec| {
                    rec_in(r, "step_arg0.clr", inp.clr as u128);
                    rec_in(r, "step_arg0.en", inp.en as u128);
                    rec_in(r, "step_arg0.load", inp.load as u128);
                    rec_in(r, "step_arg0.down", inp.down as u128);
                    rec_in(r, "step_arg0.delta", inp.delta.to_u64() as u128);
                    rec_in(r, "step_arg0.d", inp.d.to_u64() as u128);
                },
                |_: &Rec, _: ()| {});
            query_part!(parts, q_id, rec, q, "q",
                |r: &Rec, v: Bits<8>| rec_out(r, "q_ret", v.to_u64() as u128));
            query_part!(parts, ov_id, rec, ov, "overflow",
                |r: &Rec, v: bool| rec_out(r, "overflow_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("DeltaCounterCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg DeltaCounterCL: {cycles} cycles agree");
}

#[test]
fn simleg_wrap_counter() {
    use ratchet_stdlib::counters::{WrapCounterCL, WrapCounterInputs};
    type C = WrapCounterCL<4>;
    let enc = enc_ts("WrapCounterCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9a9);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let c = sim.add(C::construct());
        let (step, step_id) = ext!(sim, &c, C, step_ref);
        let (value, value_id) = ext!(sim, &c, C, value_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let inp = WrapCounterInputs {
                enable: rng.coin(),
                reset: rng.below(8) == 0,
            };
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            call_part!(parts, step_id, rec, step, rng.below(4) != 0, inp, "step",
                move |r: &Rec| {
                    rec_in(r, "step_arg0.enable", inp.enable as u128);
                    rec_in(r, "step_arg0.reset", inp.reset as u128);
                },
                |r: &Rec, v: bool| rec_out(r, "step_ret", v as u128));
            query_part!(parts, value_id, rec, value, "value",
                |r: &Rec, v: u32| rec_out(r, "value_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("WrapCounterCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg WrapCounterCL: {cycles} cycles agree");
}

#[test]
fn simleg_crc() {
    use ratchet_stdlib::crc_ecc::{CrcInputs, CrcProcessorCL};
    // Corpus: W=8 POLY=0x07 INIT=0 REFLECT_IN/OUT=false
    // XOR_OUT=0 RESIDUE=0.
    type C = CrcProcessorCL<8, 0x07, 0, false, false, 0, 0>;
    let enc = enc_ts("CrcProcessorCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xc7c);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let c = sim.add(C::construct());
        let (step, step_id) = ext!(sim, &c, C, step_ref);
        let (crc, crc_id) = ext!(sim, &c, C, crc_ref);
        let (m, m_id) = ext!(sim, &c, C, match_detected_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let inp = CrcInputs {
                start: rng.below(8) == 0,
                valid: rng.coin(),
                data: rng.below(256) as u8,
            };
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            call_part!(parts, step_id, rec, step, rng.below(4) != 0, inp, "step",
                move |r: &Rec| {
                    rec_in(r, "step_arg0.start", inp.start as u128);
                    rec_in(r, "step_arg0.valid", inp.valid as u128);
                    rec_in(r, "step_arg0.data", inp.data as u128);
                },
                |_: &Rec, _: ()| {});
            query_part!(parts, crc_id, rec, crc, "crc",
                |r: &Rec, v: Bits<8>| rec_out(r, "crc_ret", v.to_u64() as u128));
            query_part!(parts, m_id, rec, m, "match_detected",
                |r: &Rec, v: bool| rec_out(r, "match_detected_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("CrcProcessorCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg CrcProcessorCL: {cycles} cycles agree");
}


#[test]
fn simleg_prim_lfsr() {
    use ratchet_stdlib::lfsr::{LfsrInputs, PrimLfsrCL};
    // Re-specialized corpus config: seed=1,
    // coeffs=table_coeffs::<8>()=0xb8, identity perm,
    // nonlinear_out=false; constructible.
    type C = PrimLfsrCL<8, false, 4, 4, false>;
    let enc = enc_ts("PrimLfsrCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x1f57);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct_with_perm(
            Bits::<8>::from_u64(1),
            Bits::<8>::from_u64(0xb8),
            [0u16, 1, 2, 3],
        ));
        let (step, step_id) = ext!(sim, &dut, C, step_ref);
        let (so, so_id) = ext!(sim, &dut, C, state_out_ref);
        let (fs, fs_id) = ext!(sim, &dut, C, full_state_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let inp = LfsrInputs::<8, 4> {
                seed_en: rng.below(8) == 0,
                seed: Bits::<8>::from_u64(rng.below(256)),
                en: rng.coin(),
                entropy: Bits::<4>::from_u64(rng.below(16)),
            };
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            call_part!(parts, step_id, rec, step, rng.below(4) != 0, inp, "step",
                move |r: &Rec| {
                    rec_in(r, "step_arg0.seed_en", inp.seed_en as u128);
                    rec_in(r, "step_arg0.seed", inp.seed.to_u64() as u128);
                    rec_in(r, "step_arg0.en", inp.en as u128);
                    rec_in(r, "step_arg0.entropy", inp.entropy.to_u64() as u128);
                },
                |_: &Rec, _: ()| {});
            query_part!(parts, so_id, rec, so, "state_out",
                |r: &Rec, v: Bits<4>| rec_out(r, "state_out_ret", v.to_u64() as u128));
            query_part!(parts, fs_id, rec, fs, "full_state",
                |r: &Rec, v: Bits<8>| rec_out(r, "full_state_ret", v.to_u64() as u128));
            run_parts(&mut sim, &mut parts);
            state = check("PrimLfsrCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg PrimLfsrCL: {cycles} cycles agree");
}

// ---------- tranche: sink / source / delay-send ----------

#[test]
fn simleg_sink() {
    use ratchet_stdlib::SinkCL;
    let enc = enc_ts("SinkCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x51c);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let s = sim.add(SinkCL::construct());
        let (recv, recv_id) = ext!(sim, &s, SinkCL, recv_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            // ready is a state field; corpus encoder state
            // includes it at default true. Poke both sides:
            // simulator field + encoder boundary state.
            let ready = rng.coin();
            s.borrow_mut().ready = ready;
            state.insert("ready".into(), ready as u128);
            let rec = new_rec();
            let val = rng.below(1000);
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            call_part!(parts, recv_id, rec, recv, rng.coin(), val, "recv",
                move |r: &Rec| rec_in(r, "recv_arg0", val as u128),
                |_: &Rec, _: ()| {});
            run_parts(&mut sim, &mut parts);
            state = check("SinkCL", ts, &state, &rec);
            let b = s.borrow();
            assert_state("SinkCL", &state, &[
                ("count", b.count as u128),
                ("last", b.last as u128),
                ("sum", b.sum as u128),
                ("req.valid", b.req.valid() as u128),
            ]);
            drop(b);
            cycles += 1;
        }
    }
    println!("simleg SinkCL: {cycles} cycles agree");
}

macro_rules! send_downstream {
    ($name:literal, $ty:ty, $construct:expr, $enq:expr) => {{
        use ratchet_stdlib::SinkCL;
        let enc = enc_ts($name);
        let ts = &enc.ts;
        let mut rng = Lcg(0x5e1d ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let dut = sim.add($construct);
            let sink = sim.add(SinkCL::construct());
            bind(&mut dut.borrow_mut().send, &sink, SinkCL::recv_ref());
            let enq_ext = $enq(&mut sim, &dut);
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                sink.borrow_mut().ready = rng.coin();
                let rec = new_rec();
                let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
                if let Some((caller, id)) = &enq_ext {
                    let val = rng.below(1000);
                    call_part!(parts, *id, rec, caller, rng.coin(), val, "enq",
                        move |r: &Rec| rec_in(r, "enq_arg0", val as u128),
                        |_: &Rec, _: ()| {});
                }
                run_parts(&mut sim, &mut parts);
                // Downstream acceptance this tick: sink req
                // valid at boundary (commit consumed prior).
                let accepted = sink.borrow().req.valid();
                rec_in(&rec, "send_site0_ok", accepted as u128);
                state = check($name, ts, &state, &rec);
                cycles += 1;
            }
        }
        println!("simleg {}: {cycles} cycles agree", $name);
        cycles
    }};
}

#[test]
fn simleg_delay_send_source() {
    use ratchet_stdlib::{DelayPipeSend0CL, DelayPipeSendCL, SourceCL};
    let mut total = 0;
    total += send_downstream!("DelayPipeSendCL", DelayPipeSendCL<u64, 2>,
        DelayPipeSendCL::<u64, 2>::construct(),
        |sim: &mut Sim, dut: &ratchet::CompHandle<DelayPipeSendCL<u64, 2>>| {
            Some(ext!(sim, dut, DelayPipeSendCL<u64, 2>, enq_ref))
        });
    total += send_downstream!("DelayPipeSend0CL", DelayPipeSend0CL<u64>,
        DelayPipeSend0CL::<u64>::construct(),
        |sim: &mut Sim, dut: &ratchet::CompHandle<DelayPipeSend0CL<u64>>| {
            Some(ext!(sim, dut, DelayPipeSend0CL<u64>, enq_ref))
        });
    // SourceCL: out caller, corpus base=0 limit=16. Encoder
    // input is out_site0_ok; harness records it directly.
    {
        let enc = enc_ts("SourceCL");
        let ts = &enc.ts;
        let mut rng = Lcg(0x50c);
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let src = sim.add(SourceCL::construct(0, 16));
            let sink = sim.add(ratchet_stdlib::SinkCL::construct());
            bind(&mut src.borrow_mut().out, &sink, ratchet_stdlib::SinkCL::recv_ref());
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                sink.borrow_mut().ready = rng.coin();
                let rec = new_rec();
                sim.tick();
                let accepted = sink.borrow().req.valid();
                rec_in(&rec, "out_site0_ok", accepted as u128);
                state = check("SourceCL", ts, &state, &rec);
                assert_state("SourceCL", &state, &[("cur", src.borrow().cur as u128)]);
                cycles += 1;
            }
        }
        println!("simleg SourceCL: {cycles} cycles agree");
        total += cycles;
    }
    println!("simleg delay-send/source: {total} cycles agree");
}

// ---------- tranche: arbiters (family recv + downstream) ----------

#[cl_component]
pub struct ArbSinkCL {
    #[pending]
    pub req: Pending<ratchet_stdlib::arbiters::ArbOut<u64>>,
    #[state(default = true)]
    pub ready: bool,
    #[state(default = 0)]
    pub count: u64,
}
impl ArbSinkCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl ArbSinkCL {
    #[callee(rdy = self.ready)]
    pub fn recv(&mut self, msg: ratchet_stdlib::arbiters::ArbOut<u64>) {
        self.req.set(msg);
    }
    #[commit]
    pub fn up_log(&mut self) {
        if self.req.valid() {
            let _ = self.req.consume();
            self.count += 1;
        }
    }
}

macro_rules! arbiter_harness {
    ($name:literal, $ty:ty, $construct:expr, $payload:expr, $args:expr) => {{
        let enc = enc_ts($name);
        let ts = &enc.ts;
        let mut rng = Lcg(0xa7b ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let arb = sim.add($construct);
            let sink = sim.add(ArbSinkCL::construct());
            bind(&mut arb.borrow_mut().send, &sink, ArbSinkCL::recv_ref());
            let mut prods = Vec::new();
            for i in 0..4 {
                prods.push(ext!(sim, &arb, $ty, recv_ref, i));
            }
            let (chosen, chosen_id) = ext!(sim, &arb, $ty, chosen_ref);
            let (ov, ov_id) = ext!(sim, &arb, $ty, out_valid_ref);
            let (od, od_id) = ext!(sim, &arb, $ty, out_data_ref);
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                sink.borrow_mut().ready = rng.coin();
                let rec = new_rec();
                let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
                for (i, (caller, id)) in prods.iter().enumerate() {
                    let val = rng.below(1000);
                    let flag = rng.coin();
                    let want = rng.coin();
                    let payload: fn(u64, bool) -> _ = $payload;
                    let args: fn(&Rec, usize, u64, bool) = $args;
                    let rec2 = rec.clone();
                    let caller = caller.clone();
                    let id = *id;
                    parts.push((
                        id,
                        Box::new(move || {
                            let got = if want {
                                caller.try_call(payload(val, flag))
                            } else {
                                None
                            };
                            rec_in(&rec2, &format!("recv_{i}_called"), got.is_some() as u128);
                            if got.is_some() {
                                args(&rec2, i, val, flag);
                            }
                        }),
                    ));
                }
                query_part!(parts, chosen_id, rec, chosen, "chosen",
                    |r: &Rec, v: u32| rec_out(r, "chosen_ret", v as u128));
                query_part!(parts, ov_id, rec, ov, "out_valid",
                    |r: &Rec, v: bool| rec_out(r, "out_valid_ret", v as u128));
                query_part!(parts, od_id, rec, od, "out_data",
                    |r: &Rec, v: Option<u64>| {
                        rec_out(r, "out_data_ret.is_some", v.is_some() as u128);
                        if let Some(x) = v {
                            rec_out(r, "out_data_ret.value", x as u128);
                        }
                    });
                run_parts(&mut sim, &mut parts);
                let accepted = sink.borrow().req.valid();
                rec_in(&rec, "send_site0_ok", accepted as u128);
                state = check($name, ts, &state, &rec);
                cycles += 1;
            }
        }
        println!("simleg {}: {cycles} cycles agree", $name);
        cycles
    }};
}

#[test]
fn simleg_arbiters() {
    use ratchet_stdlib::arbiters::*;
    let mut total = 0;
    total += arbiter_harness!("ChiselArbiterCL", ChiselArbiterCL<u64, 4>,
        ChiselArbiterCL::<u64, 4>::construct(),
        |v: u64, _f: bool| v,
        |r: &Rec, i: usize, v: u64, _f: bool| {
            rec_in(r, &format!("recv_{i}_arg0"), v as u128);
        });
    total += arbiter_harness!("ChiselRrArbiterCL", ChiselRrArbiterCL<u64, 4>,
        ChiselRrArbiterCL::<u64, 4>::construct(),
        |v: u64, _f: bool| v,
        |r: &Rec, i: usize, v: u64, _f: bool| {
            rec_in(r, &format!("recv_{i}_arg0"), v as u128);
        });
    total += arbiter_harness!("ChiselLockingArbiterCL", ChiselLockingArbiterCL<u64, 4, 2>,
        ChiselLockingArbiterCL::<u64, 4, 2>::construct(),
        |v: u64, f: bool| LockBeat { data: v, wants_lock: f },
        |r: &Rec, i: usize, v: u64, f: bool| {
            rec_in(r, &format!("recv_{i}_arg0.data"), v as u128);
            rec_in(r, &format!("recv_{i}_arg0.wants_lock"), f as u128);
        });
    total += arbiter_harness!("ChiselLockingRrArbiterCL", ChiselLockingRrArbiterCL<u64, 4, 2>,
        ChiselLockingRrArbiterCL::<u64, 4, 2>::construct(),
        |v: u64, f: bool| LockBeat { data: v, wants_lock: f },
        |r: &Rec, i: usize, v: u64, f: bool| {
            rec_in(r, &format!("recv_{i}_arg0.data"), v as u128);
            rec_in(r, &format!("recv_{i}_arg0.wants_lock"), f as u128);
        });
    total += arbiter_harness!("ChiselLockUntilReleaseRrArbiterCL",
        ChiselLockUntilReleaseRrArbiterCL<u64, 4>,
        ChiselLockUntilReleaseRrArbiterCL::<u64, 4>::construct(),
        |v: u64, f: bool| ReleaseBeat { data: v, release: f },
        |r: &Rec, i: usize, v: u64, f: bool| {
            rec_in(r, &format!("recv_{i}_arg0.data"), v as u128);
            rec_in(r, &format!("recv_{i}_arg0.release"), f as u128);
        });
    total += arbiter_harness!("CcStreamArbiterCL", CcStreamArbiterCL<u64, 4>,
        CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin),
        |v: u64, _f: bool| v,
        |r: &Rec, i: usize, v: u64, _f: bool| {
            rec_in(r, &format!("recv_{i}_arg0"), v as u128);
        });
    total += arbiter_harness!("PrimArbiterFixedCL", PrimArbiterFixedCL<u64, 4>,
        PrimArbiterFixedCL::<u64, 4>::construct(),
        |v: u64, _f: bool| v,
        |r: &Rec, i: usize, v: u64, _f: bool| {
            rec_in(r, &format!("recv_{i}_arg0"), v as u128);
        });
    println!("simleg arbiters: {total} cycles agree");
}

// ---------- tranche: packet components + pack/up-converter ----------

fn beat_arg(rec: &Rec, prefix: &str, first: bool, last: bool, payload: u128, param: u128) {
    rec_in(rec, &format!("{prefix}.first"), first as u128);
    rec_in(rec, &format!("{prefix}.last"), last as u128);
    rec_in(rec, &format!("{prefix}.payload"), payload);
    rec_in(rec, &format!("{prefix}.param"), param);
}
/// Beat with unit param (`PacketBeat<T>` default `P = ()`):
/// no param leaf exists encoder-side.
fn beat_arg_unit(rec: &Rec, prefix: &str, first: bool, last: bool, payload: u128) {
    rec_in(rec, &format!("{prefix}.first"), first as u128);
    rec_in(rec, &format!("{prefix}.last"), last as u128);
    rec_in(rec, &format!("{prefix}.payload"), payload);
}
fn beat_out(rec: &Rec, prefix: &str, first: bool, last: bool, payload: u128, param: u128) {
    rec_out(rec, &format!("{prefix}.first"), first as u128);
    rec_out(rec, &format!("{prefix}.last"), last as u128);
    rec_out(rec, &format!("{prefix}.payload"), payload);
    rec_out(rec, &format!("{prefix}.param"), param);
}

#[test]
fn simleg_packet_arbiter() {
    use ratchet_stdlib::packet::{PacketArbiterCL, PacketBeat};
    type C = PacketArbiterCL<u64, u64, 4>;
    let enc = enc_ts("PacketArbiterCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9a7b);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let mut prods = Vec::new();
        for i in 0..4 {
            prods.push(ext!(sim, &dut, C, enq_ref, i));
        }
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (peek, peek_id) = ext!(sim, &dut, C, peek_ref);
        let (grant, grant_id) = ext!(sim, &dut, C, grant_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            for (i, (caller, id)) in prods.iter().enumerate() {
                let beat = PacketBeat {
                    first: rng.coin(),
                    last: rng.coin(),
                    payload: rng.below(1000),
                    param: rng.below(100),
                };
                let want = rng.coin();
                let rec2 = rec.clone();
                let caller = caller.clone();
                let id = *id;
                parts.push((id, Box::new(move || {
                    let got = if want { caller.try_call(beat) } else { None };
                    rec_in(&rec2, &format!("enq_{i}_called"), got.is_some() as u128);
                    if got.is_some() {
                        beat_arg(&rec2, &format!("enq_{i}_arg0"), beat.first, beat.last,
                            beat.payload as u128, beat.param as u128);
                    }
                })));
            }
            call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                |_: &Rec| {},
                |r: &Rec, b: PacketBeat<u64, u64>| {
                    beat_out(r, "deq_ret", b.first, b.last, b.payload as u128, b.param as u128);
                });
            query_part!(parts, peek_id, rec, peek, "peek",
                |r: &Rec, b: PacketBeat<u64, u64>| {
                    beat_out(r, "peek_ret", b.first, b.last, b.payload as u128, b.param as u128);
                });
            query_part!(parts, grant_id, rec, grant, "grant",
                |r: &Rec, v: u32| rec_out(r, "grant_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("PacketArbiterCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg PacketArbiterCL: {cycles} cycles agree");
}

#[test]
fn simleg_packet_dispatcher() {
    use ratchet_stdlib::packet::{PacketBeat, PacketDispatcherCL};
    type C = PacketDispatcherCL<u64, u64, 4, false>;
    let enc = enc_ts("PacketDispatcherCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xd159);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (enq, enq_id) = ext!(sim, &dut, C, enq_ref);
        let (set_sel, set_sel_id) = ext!(sim, &dut, C, set_sel_ref);
        let mut deqs = Vec::new();
        let mut peeks = Vec::new();
        for i in 0..4 {
            deqs.push(ext!(sim, &dut, C, deq_ref, i));
            peeks.push(ext!(sim, &dut, C, peek_ref, i));
        }
        let (route, route_id) = ext!(sim, &dut, C, route_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let beat = PacketBeat {
                first: rng.coin(),
                last: rng.coin(),
                payload: rng.below(1000),
                param: rng.below(100),
            };
            call_part!(parts, enq_id, rec, enq, rng.coin(), beat, "enq",
                move |r: &Rec| beat_arg(r, "enq_arg0", beat.first, beat.last,
                    beat.payload as u128, beat.param as u128),
                |_: &Rec, _: ()| {});
            let sel = rng.below(6) as u32;
            call_part!(parts, set_sel_id, rec, set_sel, rng.below(4) != 0, sel, "set_sel",
                move |r: &Rec| rec_in(r, "set_sel_arg0", sel as u128),
                |_: &Rec, _: ()| {});
            for (i, (caller, id)) in deqs.iter().enumerate() {
                let want = rng.coin();
                let rec2 = rec.clone();
                let caller = caller.clone();
                let id = *id;
                parts.push((id, Box::new(move || {
                    let got = if want { caller.try_call(()) } else { None };
                    rec_in(&rec2, &format!("deq_{i}_called"), got.is_some() as u128);
                    if let Some(b) = got {
                        beat_out(&rec2, &format!("deq_{i}_ret"), b.first, b.last,
                            b.payload as u128, b.param as u128);
                    }
                })));
            }
            for (i, (caller, id)) in peeks.iter().enumerate() {
                let rec2 = rec.clone();
                let caller = caller.clone();
                let id = *id;
                parts.push((id, Box::new(move || {
                    let got = caller.try_call(());
                    rec_in(&rec2, &format!("peek_{i}_called"), got.is_some() as u128);
                    if let Some(b) = got {
                        beat_out(&rec2, &format!("peek_{i}_ret"), b.first, b.last,
                            b.payload as u128, b.param as u128);
                    }
                })));
            }
            query_part!(parts, route_id, rec, route, "route",
                |r: &Rec, v: u32| rec_out(r, "route_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("PacketDispatcherCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg PacketDispatcherCL: {cycles} cycles agree");
}

#[test]
fn simleg_packet_fifo() {
    use ratchet_stdlib::packet::{PacketBeat, PacketFifoCL};
    type C = PacketFifoCL<u64, u64, 4, 2, false>;
    let enc = enc_ts("PacketFifoCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9f1f0);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (enq, enq_id) = ext!(sim, &dut, C, enq_ref);
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (peek, peek_id) = ext!(sim, &dut, C, peek_ref);
        let (pl, pl_id) = ext!(sim, &dut, C, payload_level_ref);
        let (ql, ql_id) = ext!(sim, &dut, C, param_level_query_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let beat = PacketBeat {
                first: rng.coin(),
                last: rng.coin(),
                payload: rng.below(1000),
                param: rng.below(100),
            };
            call_part!(parts, enq_id, rec, enq, rng.coin(), beat, "enq",
                move |r: &Rec| beat_arg(r, "enq_arg0", beat.first, beat.last,
                    beat.payload as u128, beat.param as u128),
                |_: &Rec, _: ()| {});
            call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                |_: &Rec| {},
                |r: &Rec, b: PacketBeat<u64, u64>| {
                    beat_out(r, "deq_ret", b.first, b.last, b.payload as u128, b.param as u128);
                });
            query_part!(parts, peek_id, rec, peek, "peek",
                |r: &Rec, b: PacketBeat<u64, u64>| {
                    beat_out(r, "peek_ret", b.first, b.last, b.payload as u128, b.param as u128);
                });
            query_part!(parts, pl_id, rec, pl, "payload_level",
                |r: &Rec, v: u32| rec_out(r, "payload_level_ret", v as u128));
            query_part!(parts, ql_id, rec, ql, "param_level_query",
                |r: &Rec, v: u32| rec_out(r, "param_level_query_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("PacketFifoCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg PacketFifoCL: {cycles} cycles agree");
}

#[test]
fn simleg_pack() {
    use ratchet_stdlib::gearbox::PackCL;
    use ratchet_stdlib::packet::PacketBeat;
    type C = PackCL<u64, u64, 4, false>;
    let enc = enc_ts("PackCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9ac);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (enq, enq_id) = ext!(sim, &dut, C, enq_ref);
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (peek, peek_id) = ext!(sim, &dut, C, peek_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let beat = PacketBeat {
                first: rng.coin(),
                last: rng.coin(),
                payload: rng.below(1000),
                param: rng.below(100),
            };
            call_part!(parts, enq_id, rec, enq, rng.coin(), beat, "enq",
                move |r: &Rec| beat_arg(r, "enq_arg0", beat.first, beat.last,
                    beat.payload as u128, beat.param as u128),
                |_: &Rec, _: ()| {});
            let pack_out = |r: &Rec, prefix: &str, b: PacketBeat<[Option<u64>; 4], u64>| {
                rec_out(r, &format!("{prefix}.first"), b.first as u128);
                rec_out(r, &format!("{prefix}.last"), b.last as u128);
                for (i, chunk) in b.payload.iter().enumerate() {
                    rec_out(r, &format!("{prefix}.payload[{i}].is_some"),
                        chunk.is_some() as u128);
                    if let Some(x) = chunk {
                        rec_out(r, &format!("{prefix}.payload[{i}].value"), *x as u128);
                    }
                }
                rec_out(r, &format!("{prefix}.param"), b.param as u128);
            };
            call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                |_: &Rec| {},
                move |r: &Rec, b: PacketBeat<[Option<u64>; 4], u64>| pack_out(r, "deq_ret", b));
            query_part!(parts, peek_id, rec, peek, "peek",
                move |r: &Rec, b: PacketBeat<[Option<u64>; 4], u64>| pack_out(r, "peek_ret", b));
            run_parts(&mut sim, &mut parts);
            state = check("PackCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg PackCL: {cycles} cycles agree");
}

#[test]
fn simleg_up_converter() {
    use ratchet_stdlib::gearbox::UpConverterCL;
    use ratchet_stdlib::packet::PacketBeat;
    type C = UpConverterCL<8, 16, 2, false>;
    let enc = enc_ts("UpConverterCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x09c);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (enq, enq_id) = ext!(sim, &dut, C, enq_ref);
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (peek, peek_id) = ext!(sim, &dut, C, peek_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let beat = PacketBeat {
                first: rng.coin(),
                last: rng.coin(),
                payload: Bits::<8>::from_u64(rng.below(256)),
                param: (),
            };
            call_part!(parts, enq_id, rec, enq, rng.coin(), beat, "enq",
                move |r: &Rec| beat_arg_unit(r, "enq_arg0", beat.first, beat.last,
                    beat.payload.to_u64() as u128),
                |_: &Rec, _: ()| {});
            call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                |_: &Rec| {},
                |r: &Rec, b: PacketBeat<Bits<16>, u32>| {
                    beat_out(r, "deq_ret", b.first, b.last,
                        b.payload.to_u64() as u128, b.param as u128);
                });
            query_part!(parts, peek_id, rec, peek, "peek",
                |r: &Rec, b: PacketBeat<Bits<16>, u32>| {
                    beat_out(r, "peek_ret", b.first, b.last,
                        b.payload.to_u64() as u128, b.param as u128);
                });
            run_parts(&mut sim, &mut parts);
            state = check("UpConverterCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg UpConverterCL: {cycles} cycles agree");
}

// ---------- tranche: replacement / reorder CAM ----------

macro_rules! lru_harness {
    ($name:literal, $ty:ty) => {{
        let enc = enc_ts($name);
        let ts = &enc.ts;
        let mut rng = Lcg(0x17 ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _ in 0..TRIALS {
            let mut sim = Sim::new();
            let dut = sim.add(<$ty>::construct());
            let (access, access_id) = ext!(sim, &dut, $ty, access_ref);
            let (way, way_id) = ext!(sim, &dut, $ty, way_ref);
            let (sr, sr_id) = ext!(sim, &dut, $ty, state_read_ref);
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..CYCLES {
                let rec = new_rec();
                let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
                let touch = rng.below(4) as u32;
                call_part!(parts, access_id, rec, access, rng.below(4) != 0, touch, "access",
                    move |r: &Rec| rec_in(r, "access_arg0", touch as u128),
                    |_: &Rec, _: ()| {});
                query_part!(parts, way_id, rec, way, "way",
                    |r: &Rec, v: u32| rec_out(r, "way_ret", v as u128));
                query_part!(parts, sr_id, rec, sr, "state_read",
                    |r: &Rec, v: Bits<32>| rec_out(r, "state_read_ret", v.to_u64() as u128));
                run_parts(&mut sim, &mut parts);
                state = check($name, ts, &state, &rec);
                cycles += 1;
            }
        }
        println!("simleg {}: {cycles} cycles agree", $name);
        cycles
    }};
}

#[test]
fn simleg_lru_reorder() {
    use ratchet_stdlib::replacement::{PseudoLruCL, ReorderEnq, ReorderQueueCamCL, TrueLruCL};
    let mut total = 0;
    total += lru_harness!("PseudoLruCL", PseudoLruCL<4>);
    total += lru_harness!("TrueLruCL", TrueLruCL<4>);
    // ReorderQueueCamCL<u64, 4>
    type C = ReorderQueueCamCL<u64, 4>;
    let enc = enc_ts("ReorderQueueCamCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xca9);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (enq, enq_id) = ext!(sim, &dut, C, enq_ref);
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (query, query_id) = ext!(sim, &dut, C, query_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let msg = ReorderEnq { tag: rng.below(6) as u32, data: rng.below(1000) };
            call_part!(parts, enq_id, rec, enq, rng.coin(), msg, "enq",
                move |r: &Rec| {
                    rec_in(r, "enq_arg0.tag", msg.tag as u128);
                    rec_in(r, "enq_arg0.data", msg.data as u128);
                },
                |_: &Rec, _: ()| {});
            let dtag = rng.below(6) as u32;
            call_part!(parts, deq_id, rec, deq, rng.coin(), dtag, "deq",
                move |r: &Rec| rec_in(r, "deq_arg0", dtag as u128),
                |r: &Rec, v: Option<u64>| {
                    rec_out(r, "deq_ret.is_some", v.is_some() as u128);
                    if let Some(x) = v { rec_out(r, "deq_ret.value", x as u128); }
                });
            let qtag = rng.below(6) as u32;
            call_part!(parts, query_id, rec, query, true, qtag, "query",
                move |r: &Rec| rec_in(r, "query_arg0", qtag as u128),
                |r: &Rec, v: Option<u64>| {
                    rec_out(r, "query_ret.is_some", v.is_some() as u128);
                    if let Some(x) = v { rec_out(r, "query_ret.value", x as u128); }
                });
            run_parts(&mut sim, &mut parts);
            state = check("ReorderQueueCamCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg ReorderQueueCamCL: {cycles} cycles agree");
    total += cycles;
    println!("simleg lru/reorder: {total} cycles agree");
}

// ---------- tranche: M-unit ----------

#[test]
fn simleg_multiplier() {
    use ratchet_stdlib::m_unit::{MulOp, MulReq, MultiplierCL};
    type C = MultiplierCL<64, 2>;
    let ops = [
        MulOp::Mul, MulOp::Mulh, MulOp::Mulhsu, MulOp::Mulhu,
        MulOp::Mulw, MulOp::Clmul, MulOp::Clmulh, MulOp::Clmulr,
    ];
    let enc = enc_ts("MultiplierCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9a1);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (issue, issue_id) = ext!(sim, &dut, C, issue_ref);
        let (valid, valid_id) = ext!(sim, &dut, C, valid_ref);
        let (tid, tid_id) = ext!(sim, &dut, C, trans_id_ref);
        let (result, result_id) = ext!(sim, &dut, C, result_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let op_idx = rng.below(8) as usize;
            let req = MulReq::<64, 2> {
                op: ops[op_idx],
                a: Bits::<64>::from_u64(rng.next()),
                b: Bits::<64>::from_u64(rng.next()),
                id: Bits::<2>::from_u64(rng.below(4)),
            };
            call_part!(parts, issue_id, rec, issue, rng.below(4) != 0, req, "issue",
                move |r: &Rec| {
                    rec_in(r, "issue_arg0.op.tag", op_idx as u128);
                    rec_in(r, "issue_arg0.a", req.a.to_u64() as u128);
                    rec_in(r, "issue_arg0.b", req.b.to_u64() as u128);
                    rec_in(r, "issue_arg0.id", req.id.to_u64() as u128);
                },
                |_: &Rec, _: ()| {});
            query_part!(parts, valid_id, rec, valid, "valid",
                |r: &Rec, v: bool| rec_out(r, "valid_ret", v as u128));
            query_part!(parts, tid_id, rec, tid, "trans_id",
                |r: &Rec, v: Bits<2>| rec_out(r, "trans_id_ret", v.to_u64() as u128));
            query_part!(parts, result_id, rec, result, "result",
                |r: &Rec, v: Bits<64>| rec_out(r, "result_ret", v.to_u64() as u128));
            run_parts(&mut sim, &mut parts);
            state = check("MultiplierCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg MultiplierCL: {cycles} cycles agree");
}

#[test]
fn simleg_serdiv() {
    use ratchet_stdlib::m_unit::{DivOp, DivReq, SerDivCL};
    // Corpus: WIDTH=32 IDW=2.
    type C = SerDivCL<32, 2>;
    let ops = [
        DivOp::Div, DivOp::Divu, DivOp::Rem, DivOp::Remu,
        DivOp::Divw, DivOp::Divuw, DivOp::Remw, DivOp::Remuw,
    ];
    let enc = enc_ts("SerDivCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x5e7d);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (flush, flush_id) = ext!(sim, &dut, C, flush_ref);
        let (issue, issue_id) = ext!(sim, &dut, C, issue_ref);
        let (take, take_id) = ext!(sim, &dut, C, take_result_ref);
        let (in_ready, in_ready_id) = ext!(sim, &dut, C, in_ready_ref);
        let (out_valid, out_valid_id) = ext!(sim, &dut, C, out_valid_ref);
        let (id_out, id_out_id) = ext!(sim, &dut, C, id_out_ref);
        let (result, result_id) = ext!(sim, &dut, C, result_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..64 {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            call_part!(parts, flush_id, rec, flush, rng.below(16) == 0, (), "flush",
                |_: &Rec| {}, |_: &Rec, _: ()| {});
            let op_idx = rng.below(8) as usize;
            let req = DivReq::<32, 2> {
                op: ops[op_idx],
                a: Bits::<32>::from_u64(rng.next() & 0xffff_ffff),
                b: Bits::<32>::from_u64(rng.below(1000)),
                id: Bits::<2>::from_u64(rng.below(4)),
            };
            call_part!(parts, issue_id, rec, issue, rng.coin(), req, "issue",
                move |r: &Rec| {
                    rec_in(r, "issue_arg0.op.tag", op_idx as u128);
                    rec_in(r, "issue_arg0.a", req.a.to_u64() as u128);
                    rec_in(r, "issue_arg0.b", req.b.to_u64() as u128);
                    rec_in(r, "issue_arg0.id", req.id.to_u64() as u128);
                },
                |_: &Rec, _: ()| {});
            call_part!(parts, take_id, rec, take, rng.coin(), (), "take_result",
                |_: &Rec| {}, |_: &Rec, _: ()| {});
            query_part!(parts, in_ready_id, rec, in_ready, "in_ready",
                |r: &Rec, v: bool| rec_out(r, "in_ready_ret", v as u128));
            query_part!(parts, out_valid_id, rec, out_valid, "out_valid",
                |r: &Rec, v: bool| rec_out(r, "out_valid_ret", v as u128));
            query_part!(parts, id_out_id, rec, id_out, "id_out",
                |r: &Rec, v: Bits<2>| rec_out(r, "id_out_ret", v.to_u64() as u128));
            query_part!(parts, result_id, rec, result, "result",
                |r: &Rec, v: Bits<32>| rec_out(r, "result_ret", v.to_u64() as u128));
            run_parts(&mut sim, &mut parts);
            state = check("SerDivCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg SerDivCL: {cycles} cycles agree");
}


#[test]
fn simleg_fpdivsqrt() {
    use ratchet_stdlib::fp_divsqrt::{FpDivSqrtCL, FpDivSqrtOp, FpDivSqrtReq};
    // Corpus: W=8 EXP=4 MAN=3 (tiny format; recurrence
    // latency MAN+5 = 8 cycles, specials 2).
    type C = FpDivSqrtCL<8, 4, 3>;
    let enc = enc_ts("FpDivSqrtCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xf9d1);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(C::construct());
        let (req, req_id) = ext!(sim, &dut, C, req_ref);
        let (deq, deq_id) = ext!(sim, &dut, C, deq_ref);
        let (busy, busy_id) = ext!(sim, &dut, C, busy_ref);
        let (resp_ready, resp_ready_id) = ext!(sim, &dut, C, resp_ready_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let op_idx = rng.below(2);
            let rq = FpDivSqrtReq::<8> {
                op: if op_idx == 0 { FpDivSqrtOp::Div } else { FpDivSqrtOp::Sqrt },
                rm: Bits::<3>::from_u64(rng.below(8)),
                a: Bits::<8>::from_u64(rng.below(256)),
                b: Bits::<8>::from_u64(rng.below(256)),
            };
            call_part!(parts, req_id, rec, req, rng.coin(), rq, "req",
                move |r: &Rec| {
                    rec_in(r, "req_arg0.op.tag", op_idx as u128);
                    rec_in(r, "req_arg0.rm", rq.rm.to_u64() as u128);
                    rec_in(r, "req_arg0.a", rq.a.to_u64() as u128);
                    rec_in(r, "req_arg0.b", rq.b.to_u64() as u128);
                },
                |_: &Rec, _: ()| {});
            call_part!(parts, deq_id, rec, deq, rng.coin(), (), "deq",
                |_: &Rec| {},
                |r: &Rec, v: ratchet_stdlib::fp_divsqrt::FpDivSqrtResp<8>| {
                    rec_out(r, "deq_ret.result", v.result.to_u64() as u128);
                    rec_out(r, "deq_ret.fflags", v.fflags.to_u64() as u128);
                });
            query_part!(parts, busy_id, rec, busy, "busy",
                |r: &Rec, v: bool| rec_out(r, "busy_ret", v as u128));
            query_part!(parts, resp_ready_id, rec, resp_ready, "resp_ready",
                |r: &Rec, v: bool| rec_out(r, "resp_ready_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("FpDivSqrtCL", ts, &state, &rec);
            cycles += 1;
        }
    }
    println!("simleg FpDivSqrtCL: {cycles} cycles agree");
}

// ---------- tranche: pipeline stages ----------

macro_rules! sink_type {
    ($name:ident, $payload:ty) => {
        #[cl_component]
        pub struct $name {
            #[pending]
            pub req: Pending<$payload>,
            #[state(default = true)]
            pub ready: bool,
            #[state(default = 0)]
            pub count: u64,
        }
        impl $name {
            pub fn construct() -> Self {
                Self::cl_new()
            }
        }
        #[cl_impl]
        impl $name {
            #[callee(rdy = self.ready)]
            pub fn recv(&mut self, msg: $payload) {
                self.req.set(msg);
            }
            #[commit]
            pub fn up_log(&mut self) {
                if self.req.valid() {
                    let _ = self.req.consume();
                    self.count += 1;
                }
            }
        }
    };
}
sink_type!(FetchSinkCL, ratchet_stdlib::pipeline::FetchPkt);
sink_type!(DecSinkCL, ratchet_stdlib::pipeline::DecPkt);
sink_type!(U32SinkCL, u32);

macro_rules! source_type {
    ($name:ident, $payload:ty) => {
        #[cl_component]
        pub struct $name {
            #[pending]
            pub taken: Pending<()>,
            #[state(default = false)]
            pub ready: bool,
            pub pkt: $payload,
        }
        impl $name {
            pub fn construct(pkt: $payload) -> Self {
                Self::cl_new(pkt)
            }
        }
        #[cl_impl]
        impl $name {
            #[callee(rdy = self.ready)]
            pub fn deq(&mut self) -> $payload {
                self.taken.set(());
                self.pkt
            }
            #[commit]
            pub fn up_clear(&mut self) {
                if self.taken.valid() {
                    let _ = self.taken.consume();
                }
            }
        }
    };
}
source_type!(FetchSourceCL, ratchet_stdlib::pipeline::FetchPkt);
source_type!(DecSourceCL, ratchet_stdlib::pipeline::DecPkt);

fn instr_leaves(
    rec: &Rec,
    prefix: &str,
    pc: u32,
    op_tag: u128,
    rd: u8,
    rs1: u8,
    rs2: u8,
    imm: i64,
    target: u32,
    fresh: bool,
) {
    rec_in(rec, &format!("{prefix}.pc"), pc as u128);
    rec_in(rec, &format!("{prefix}.instr.op.tag"), op_tag);
    rec_in(rec, &format!("{prefix}.instr.rd"), rd as u128);
    rec_in(rec, &format!("{prefix}.instr.rs1"), rs1 as u128);
    rec_in(rec, &format!("{prefix}.instr.rs2"), rs2 as u128);
    rec_in(rec, &format!("{prefix}.instr.imm"), (imm as u64) as u128);
    rec_in(rec, &format!("{prefix}.instr.target"), target as u128);
    rec_in(rec, &format!("{prefix}.fresh"), fresh as u128);
}

#[test]
fn simleg_fetch() {
    use ratchet_stdlib::pipeline::{FetchCL, Instr, Op};
    let enc = enc_ts("FetchCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xfe7c);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let imem = [Instr { op: Op::Halt, rd: 0, rs1: 0, rs2: 0, imm: 0, target: 0 }; 16];
        let dut = sim.add(FetchCL::construct(imem));
        let sink = sim.add(FetchSinkCL::construct());
        bind(&mut dut.borrow_mut().send, &sink, FetchSinkCL::recv_ref());
        let (redirect, redirect_id) = ext!(sim, &dut, FetchCL, redirect_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            sink.borrow_mut().ready = rng.coin();
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let target = rng.below(20) as u32;
            call_part!(parts, redirect_id, rec, redirect, rng.below(4) == 0, target,
                "redirect",
                move |r: &Rec| rec_in(r, "redirect_arg0", target as u128),
                |_: &Rec, _: ()| {});
            run_parts(&mut sim, &mut parts);
            let accepted = sink.borrow().req.valid();
            rec_in(&rec, "send_site0_ok", accepted as u128);
            state = check("FetchCL", ts, &state, &rec);
            let b = dut.borrow();
            assert_state("FetchCL", &state, &[
                ("pc", b.pc as u128),
                ("halted", b.halted as u128),
                ("issued", b.issued as u128),
                ("stall_cycles", b.stall_cycles as u128),
            ]);
            drop(b);
            cycles += 1;
        }
    }
    println!("simleg FetchCL: {cycles} cycles agree");
}

#[test]
fn simleg_decode() {
    use ratchet_stdlib::pipeline::{DecodeCL, FetchPkt, Instr, Op};
    let ops = [Op::Addi, Op::Add, Op::Sub, Op::Div, Op::Beq, Op::Bne, Op::Halt];
    let enc = enc_ts("DecodeCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xdec0);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let pkt0 = FetchPkt {
            pc: 0,
            instr: Instr { op: Op::Halt, rd: 0, rs1: 0, rs2: 0, imm: 0, target: 0 },
            fresh: false,
        };
        let dut = sim.add(DecodeCL::construct());
        let src = sim.add(FetchSourceCL::construct(pkt0));
        let sink = sim.add(DecSinkCL::construct());
        bind(&mut dut.borrow_mut().deq_in, &src, FetchSourceCL::deq_ref());
        bind(&mut dut.borrow_mut().send, &sink, DecSinkCL::recv_ref());
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let op_idx = rng.below(7) as usize;
            let pkt = FetchPkt {
                pc: rng.below(16) as u32,
                instr: Instr {
                    op: ops[op_idx],
                    rd: rng.below(8) as u8,
                    rs1: rng.below(8) as u8,
                    rs2: rng.below(8) as u8,
                    imm: rng.below(21) as i64 - 10,
                    target: rng.below(16) as u32,
                },
                fresh: rng.coin(),
            };
            {
                let mut s = src.borrow_mut();
                s.ready = rng.coin();
                s.pkt = pkt;
            }
            sink.borrow_mut().ready = rng.coin();
            let rec = new_rec();
            sim.tick();
            let deq_ok = src.borrow().taken.valid();
            rec_in(&rec, "deq_in_site0_ok", deq_ok as u128);
            instr_leaves(&rec, "deq_in_site0_ret", pkt.pc, op_idx as u128,
                pkt.instr.rd, pkt.instr.rs1, pkt.instr.rs2, pkt.instr.imm,
                pkt.instr.target, pkt.fresh);
            let send_ok = sink.borrow().req.valid();
            rec_in(&rec, "send_site0_ok", send_ok as u128);
            state = check("DecodeCL", ts, &state, &rec);
            let b = dut.borrow();
            assert_state("DecodeCL", &state, &[
                ("forwarded", b.forwarded as u128),
                ("stall_cycles", b.stall_cycles as u128),
                ("held.valid", b.held.valid() as u128),
            ]);
            drop(b);
            cycles += 1;
        }
    }
    println!("simleg DecodeCL: {cycles} cycles agree");
}

#[test]
fn simleg_execute() {
    use ratchet_stdlib::pipeline::{DecPkt, ExecuteCL, Instr, Op, RetireSinkCL};
    // Div excluded from stimulus: simulator divides by regs[rs2]
    // which may be zero (panic); latency>1 path still exercised
    // via latency field. Named stimulus restriction.
    let ops = [Op::Addi, Op::Add, Op::Sub, Op::Beq, Op::Bne, Op::Halt];
    let op_tags = [0u128, 1, 2, 4, 5, 6];
    let enc = enc_ts("ExecuteCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xe7ec);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let pkt0 = DecPkt {
            pc: 0,
            instr: Instr { op: Op::Halt, rd: 0, rs1: 0, rs2: 0, imm: 0, target: 0 },
            fresh: false,
            latency: 1,
        };
        let dut = sim.add(ExecuteCL::construct());
        let src = sim.add(DecSourceCL::construct(pkt0));
        let retire = sim.add(RetireSinkCL::construct());
        let redir = sim.add(U32SinkCL::construct());
        bind(&mut dut.borrow_mut().deq_in, &src, DecSourceCL::deq_ref());
        bind(&mut dut.borrow_mut().retire, &retire, RetireSinkCL::recv_ref());
        bind(&mut dut.borrow_mut().redirect, &redir, U32SinkCL::recv_ref());
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let op_idx = rng.below(6) as usize;
            let pkt = DecPkt {
                pc: rng.below(16) as u32,
                instr: Instr {
                    op: ops[op_idx],
                    rd: rng.below(8) as u8,
                    rs1: rng.below(8) as u8,
                    rs2: rng.below(8) as u8,
                    imm: rng.below(21) as i64 - 10,
                    target: rng.below(16) as u32,
                },
                fresh: rng.coin(),
                latency: if rng.below(4) == 0 { 6 } else { 1 },
            };
            {
                let mut s = src.borrow_mut();
                s.ready = rng.coin();
                s.pkt = pkt;
            }
            let rec = new_rec();
            sim.tick();
            let deq_ok = src.borrow().taken.valid();
            rec_in(&rec, "deq_in_site0_ok", deq_ok as u128);
            instr_leaves(&rec, "deq_in_site0_ret", pkt.pc, op_tags[op_idx],
                pkt.instr.rd, pkt.instr.rs1, pkt.instr.rs2, pkt.instr.imm,
                pkt.instr.target, pkt.fresh);
            rec_in(&rec, "deq_in_site0_ret.latency", pkt.latency as u128);
            rec_in(&rec, "retire_site0_ok", retire.borrow().req.valid() as u128);
            rec_in(&rec, "redirect_site0_ok", redir.borrow().req.valid() as u128);
            state = check("ExecuteCL", ts, &state, &rec);
            let b = dut.borrow();
            assert_state("ExecuteCL", &state, &[
                ("completed", b.completed as u128),
                ("dropped", b.dropped as u128),
                ("div_rem", b.div_rem as u128),
                ("flushing", b.flushing as u128),
            ]);
            drop(b);
            cycles += 1;
        }
    }
    println!("simleg ExecuteCL: {cycles} cycles agree (Div stimulus excluded, named)");
}

#[test]
fn simleg_retire_sink() {
    use ratchet_stdlib::pipeline::{RetirePkt, RetireSinkCL};
    let enc = enc_ts("RetireSinkCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x7e71);
    let mut cycles = 0usize;
    for _ in 0..TRIALS {
        let mut sim = Sim::new();
        let dut = sim.add(RetireSinkCL::construct());
        let (recv, recv_id) = ext!(sim, &dut, RetireSinkCL, recv_ref);
        let (rc, rc_id) = ext!(sim, &dut, RetireSinkCL, retired_count_ref);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..CYCLES {
            let rec = new_rec();
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            let pkt = RetirePkt {
                pc: rng.below(16) as u32,
                result: rng.below(2001) as i64 - 1000,
                halt: rng.below(8) == 0,
            };
            call_part!(parts, recv_id, rec, recv, rng.coin(), pkt, "recv",
                move |r: &Rec| {
                    rec_in(r, "recv_arg0.pc", pkt.pc as u128);
                    rec_in(r, "recv_arg0.result", (pkt.result as u64) as u128);
                    rec_in(r, "recv_arg0.halt", pkt.halt as u128);
                },
                |_: &Rec, _: ()| {});
            query_part!(parts, rc_id, rec, rc, "retired_count",
                |r: &Rec, v: u64| rec_out(r, "retired_count_ret", v as u128));
            run_parts(&mut sim, &mut parts);
            state = check("RetireSinkCL", ts, &state, &rec);
            let b = dut.borrow();
            assert_state("RetireSinkCL", &state, &[
                ("count", b.count as u128),
                ("halted", b.halted as u128),
            ]);
            drop(b);
            cycles += 1;
        }
    }
    println!("simleg RetireSinkCL: {cycles} cycles agree");
}

// ---------- mutation control + ledger reconciliation ----------

#[test]
fn simleg_mutation_control() {
    // Flip a recorded simulator output: check must reject
    // naming component and field.
    let enc = enc_ts("SyncFifoCL");
    let ts = &enc.ts;
    let state = ts.initial_state();
    let rec = new_rec();
    rec_in(&rec, "level_called", 1);
    rec_out(&rec, "level_ret", 999);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        check("SyncFifoCL", ts, &state, &rec)
    }));
    let err = r.expect_err("mutated output must be rejected");
    let msg = err
        .downcast_ref::<String>()
        .cloned()
        .unwrap_or_default();
    assert!(
        msg.contains("SyncFifoCL") && msg.contains("level_ret"),
        "mutation rejection must name component and field: {msg}"
    );
    println!("simleg mutation control: rejected naming SyncFifoCL level_ret");
}

/// Components closed by this file: 39 gated (36 prior +
/// GearboxCL/PrimLfsrCL after 2026-12-24 re-specialization
/// + FpDivSqrtCL after the 2026-12-24 bounded-unroll
/// loop-bound obligation). Ledger in
/// docs/FORMAL_TIER3_CORPUS.md must reconcile
/// 60 = 60 gated (17 prior + 39 here + 4 corpus-admission-4
/// simulator representative harnesses) + 0 refused-named.
const SIMLEG_GATED: &[&str] = &[
    "DelayPipeDeq0CL", "DelayPipeSendCL", "DelayPipeSend0CL",
    "SinkCL", "SourceCL", "DeltaCounterCL", "WrapCounterCL",
    "CrcProcessorCL", "CcFifoFallThroughCL", "CcStreamFifoCL",
    "CcStreamFifoFallThroughCL", "PrimFifoSyncCL",
    "PrimFifoPassthroughCL", "PackCL", "UpConverterCL",
    "ChiselArbiterCL", "ChiselRrArbiterCL",
    "ChiselLockingArbiterCL", "ChiselLockingRrArbiterCL",
    "ChiselLockUntilReleaseRrArbiterCL", "CcStreamArbiterCL",
    "PrimArbiterFixedCL", "PacketArbiterCL",
    "PacketDispatcherCL", "PacketFifoCL", "FetchCL",
    "DecodeCL", "ExecuteCL", "RetireSinkCL", "PseudoLruCL",
    "TrueLruCL", "ReorderQueueCamCL", "SyncFifoCL",
    "SyncFifoBufferedCL", "MultiplierCL", "SerDivCL",
    "GearboxCL", "PrimLfsrCL", "FpDivSqrtCL",
];
const SIMLEG_REFUSED: &[&str] = &[];

#[test]
fn simleg_ledger_reconciles() {
    assert_eq!(STDLIB_CORPUS.len(), 60);
    assert_eq!(SIMLEG_GATED.len(), 39);
    assert_eq!(SIMLEG_REFUSED.len(), 0);
    let mut seen = std::collections::BTreeSet::new();
    for name in SIMLEG_GATED.iter().chain(SIMLEG_REFUSED) {
        assert!(seen.insert(name), "duplicate {name}");
        assert!(
            STDLIB_CORPUS.iter().any(|e| e.name == *name),
            "{name} not in corpus"
        );
    }
    // Doc ledger rows: every simleg-gated component is marked
    // gated, refused ones refused-named, no abstracted-gated
    // rows remain.
    let doc = std::fs::read_to_string(format!(
        "{}/../../docs/FORMAL_TIER3_CORPUS.md",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read corpus ledger");
    for name in SIMLEG_GATED {
        let row = doc
            .lines()
            .find(|l| l.starts_with(&format!("| {name} |")))
            .unwrap_or_else(|| panic!("{name} missing from ledger"));
        assert!(row.contains("| gated |"), "{name} ledger row not gated: {row}");
    }
    for name in SIMLEG_REFUSED {
        let row = doc
            .lines()
            .find(|l| l.starts_with(&format!("| {name} |")))
            .unwrap_or_else(|| panic!("{name} missing from ledger"));
        assert!(
            row.contains("| refused-named |"),
            "{name} ledger row not refused-named: {row}"
        );
    }
    let abstracted = doc
        .lines()
        .filter(|l| l.starts_with("| ") && l.contains("| abstracted-gated |"))
        .count();
    assert_eq!(abstracted, 0, "abstracted-gated rows remain");
    println!("simleg ledger: 60 = 60 gated + 0 refused-named, 0 abstracted-gated");
}

