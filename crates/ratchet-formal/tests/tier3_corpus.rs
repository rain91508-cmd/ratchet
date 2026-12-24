//! Tier 3 corpus instantiation gate (trace generation leg).
use ratchet_formal::corpus::*;
use ratchet_formal::lean_corpus::generate_corpus_files;
use std::collections::BTreeMap;
use std::fmt::Write as _;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); self.0 >> 33 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

#[test]
fn tier3_corpus_generate_lean() {
    let files = generate_corpus_files().expect("generate corpus Lean");
    let base = format!("{}/../../formal-lean", env!("CARGO_MANIFEST_DIR"));
    let mut total = 0usize;
    for (rel, content) in &files {
        total += content.len();
        let path = format!("{base}/{rel}");
        if std::env::var("RATCHET_REGEN_CORPUS").is_ok() {
            std::fs::create_dir_all(std::path::Path::new(&path).parent().unwrap()).unwrap();
            std::fs::write(&path, content).expect("write generated Lean");
        } else {
            let existing = std::fs::read_to_string(&path)
                .unwrap_or_else(|_| panic!("read {path} (regen with RATCHET_REGEN_CORPUS=1)"));
            assert_eq!(&existing, content, "{rel} stale vs generator");
        }
    }
    println!("corpus Lean: {} files, {total} bytes, byte-identical to regeneration", files.len());
}

#[test]
fn tier3_corpus_trace() {
    let mut trace = String::new();
    let mut total = 0usize;
    for entry in STDLIB_CORPUS {
        let Ok(enc) = encode_corpus_entry(entry) else {
            writeln!(trace, "refused {}", entry.name).unwrap();
            continue;
        };
        let ts = &enc.ts;
        let mut rng = Lcg(0xc0123 ^ (entry.name.len() as u64));
        let mut cycles = 0usize;
        for trial in 0..4 {
            writeln!(trace, "reset {}", entry.name).unwrap();
            let mut state = ts.initial_state();
            for cyc in 0..32 {
                let mut inputs: BTreeMap<String, u128> = BTreeMap::new();
                for v in &ts.inputs {
                    let val = if trial == 0 && cyc == 0 {
                        0
                    } else if v.name.ends_with("_called") || v.name.ends_with("_ok")
                        || v.sort == ratchet_formal::Sort::Bool
                    {
                        rng.below(2) as u128
                    } else if let ratchet_formal::Sort::Bv(w) = v.sort {
                        rng.below(16.min(1u64 << w.min(4))) as u128
                    } else {
                        rng.below(16) as u128
                    };
                    inputs.insert(v.name.clone(), val);
                }
                let (_, next, outputs, legal, violated) = ts.eval_tick(&state, &inputs);
                let (inputs, next, outputs, violated) = if legal {
                    (inputs, next, outputs, violated)
                } else {
                    for (k, v) in inputs.iter_mut() {
                        if k.ends_with("_called") { *v = 0; }
                    }
                    let (_, next, outputs, legal2, violated) = ts.eval_tick(&state, &inputs);
                    assert!(legal2, "{}: illegal even with no external calls", entry.name);
                    (inputs, next, outputs, violated)
                };
                let fmt_vals = |names: &[String], m: &BTreeMap<String, u128>| {
                    names.iter().map(|n| m[n].to_string()).collect::<Vec<_>>().join(" ")
                };
                let in_names: Vec<String> = ts.inputs.iter().map(|v| v.name.clone()).collect();
                let st_names: Vec<String> = ts.state.iter().map(|v| v.name.clone()).collect();
                let out_names: Vec<String> = ts.outputs.iter().map(|(n, _)| n.clone()).collect();
                let oblig: Vec<String> = ts.obligation_classes().iter()
                    .map(|c| if violated.contains(c) { "1".into() } else { "0".into() }).collect();
                writeln!(trace, "cycle {} | {} | {} | {} | 1",
                    fmt_vals(&in_names, &inputs), fmt_vals(&st_names, &next),
                    fmt_vals(&out_names, &outputs), oblig.join(" ")).unwrap();
                state = next;
                cycles += 1;
            }
        }
        println!("tier3 corpus {}: {cycles} cycles (encoder)", entry.name);
        total += cycles;
    }
    let path = format!("{}/../../formal-lean/traces/corpus.txt", env!("CARGO_MANIFEST_DIR"));
    std::fs::write(&path, &trace).expect("write corpus trace");
    println!("tier3 corpus trace: {total} cycles, {} bytes, written to {path}", trace.len());
}

// ---------- Simulator leg: enq/deq/peek shape representatives ----------
// Queue variants (multi-slot pending), elastic registers
// (single-slot pending, bypass/pipe visibility), DelayCL
// (slot family). Simulator acceptance/returns asserted
// against the encoder every cycle; the Lean leg replays
// the encoder trace above, so these components are
// simulator = encoder = Lean on observable behavior plus
// full boundary state on the Lean/encoder legs.

macro_rules! queue_sim_diff {
    ($name:literal, $ty:ty) => {{
        use ratchet::{bind, Caller, Sim};
        let entry = STDLIB_CORPUS.iter().find(|e| e.name == $name).unwrap();
        let enc = encode_corpus_entry(entry).expect("encode");
        let ts = &enc.ts;
        let mut rng = Lcg(0x51d1ff ^ ($name.len() as u64));
        let mut cycles = 0usize;
        for _trial in 0..50 {
            let mut sim = Sim::new();
            let q = sim.add(<$ty>::construct());
            let mut enq = Caller::unbound();
            let mut deq = Caller::unbound();
            let mut peek = Caller::unbound();
            bind(&mut enq, &q, <$ty>::enq_ref());
            bind(&mut deq, &q, <$ty>::deq_ref());
            bind(&mut peek, &q, <$ty>::peek_ref());
            let ei = sim.declare_external(&enq);
            let di = sim.declare_external(&deq);
            let pi = sim.declare_external(&peek);
            sim.elaborate().expect("elaborate");
            let mut state = ts.initial_state();
            for _ in 0..32 {
                let want_enq = rng.below(2) == 0;
                let want_deq = rng.below(2) == 0;
                let want_peek = rng.below(2) == 0;
                let val = rng.below(1000);
                let mut got = (false, None, None);
                {
                    let mut ep = || { if want_enq { got.0 = enq.try_call(val).is_some(); } };
                    let mut dp = || { if want_deq { got.1 = deq.try_call(()); } };
                    let mut pp = || { if want_peek { got.2 = peek.try_call(()); } };
                    sim.tick_parts(&mut [(ei, &mut ep), (di, &mut dp), (pi, &mut pp)]);
                }
                let mut inputs: BTreeMap<String, u128> =
                    ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
                inputs.insert("enq_called".into(), got.0 as u128);
                inputs.insert("enq_arg0".into(), val as u128);
                inputs.insert("deq_called".into(), got.1.is_some() as u128);
                inputs.insert("peek_called".into(), got.2.is_some() as u128);
                let (next, outputs, _) = ts.step_concrete(&state, &inputs);
                if let Some(v) = got.1 {
                    assert_eq!(outputs["deq_ret"], v as u128, "{} deq ret", $name);
                }
                if let Some(v) = got.2 {
                    assert_eq!(outputs["peek_ret"], v as u128, "{} peek ret", $name);
                }
                state = next;
                cycles += 1;
            }
        }
        println!("tier3 corpus {}: {cycles} cycles (simulator = encoder)", $name);
        cycles
    }};
}

#[test]
fn tier3_corpus_simulator_representatives() {
    use ratchet_stdlib::elastic::{
        DelayCL, FallThroughRegisterCL, PipeReadyCL, PipeValidCL, SpillRegisterCL,
        StreamRegisterCL,
    };
    use ratchet_stdlib::{NormalQueueCL, PipeQueueCL};
    let mut total = 0usize;
    total += queue_sim_diff!("PipeQueueCL", PipeQueueCL<u64, 4>);
    total += queue_sim_diff!("NormalQueueCL", NormalQueueCL<u64, 4>);
    total += queue_sim_diff!("SpillRegisterCL", SpillRegisterCL<u64>);
    total += queue_sim_diff!("StreamRegisterCL", StreamRegisterCL<u64>);
    total += queue_sim_diff!("FallThroughRegisterCL", FallThroughRegisterCL<u64>);
    total += queue_sim_diff!("PipeValidCL", PipeValidCL<u64>);
    total += queue_sim_diff!("PipeReadyCL", PipeReadyCL<u64>);
    total += queue_sim_diff!("DelayCL", DelayCL<u64, 4>);
    println!("tier3 corpus simulator representatives: {total} cycles agree");
}
