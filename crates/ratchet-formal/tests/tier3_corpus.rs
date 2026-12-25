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
// (slot family), plus the corpus-admission-4 gearbox slice
// shapes and set-indexed LRU wrappers. Simulator
// acceptance/returns asserted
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
    // Corpus admission 4 representatives: gearbox slice
    // shapes (DownConverter/Unpack, 1,600 cycles each) and
    // set-indexed LRU wrappers (SeqPlru/SetAssocLru, 320
    // cycles each: 6.5k/16.9k-assign encoder steps make
    // 1,600 concrete evals disproportionate in debug), at
    // the corpus specializations, caller set indices in
    // range (the documented precondition).
    total += down_converter_sim_diff();
    total += unpack_sim_diff();
    total += seq_plru_sim_diff();
    total += set_assoc_sim_diff();
    println!("tier3 corpus simulator representatives: {total} cycles agree");
}

fn corpus_ts(name: &str) -> ratchet_formal::TransitionSystem {
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
    encode_corpus_entry(entry).expect("encode").ts
}

fn zero_inputs(
    ts: &ratchet_formal::TransitionSystem,
) -> BTreeMap<String, u128> {
    ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect()
}

/// DownConverterCL<16, 8, 2, false>: enq/deq/peek in
/// schedule order; acceptance, slice beats, mux and slot
/// validity asserted against the encoder every cycle.
fn down_converter_sim_diff() -> usize {
    use ratchet::{bind, Bits, Caller, Sim};
    use ratchet_stdlib::gearbox::DownConverterCL;
    use ratchet_stdlib::packet::PacketBeat;
    type Dut = DownConverterCL<16, 8, 2, false>;
    let ts = corpus_ts("DownConverterCL");
    let mut rng = Lcg(0xd04c ^ 16);
    let mut cycles = 0usize;
    for _trial in 0..50 {
        let mut sim = Sim::new();
        let q = sim.add(Dut::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &q, Dut::enq_ref());
        bind(&mut deq, &q, Dut::deq_ref());
        bind(&mut peek, &q, Dut::peek_ref());
        let ei = sim.declare_external(&enq);
        let di = sim.declare_external(&deq);
        let pi = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let want_peek = rng.below(2) == 0;
            let first = rng.below(2) == 0;
            let last = rng.below(2) == 0;
            let data = rng.below(65536);
            let mut got = (false, None, None);
            {
                let mut ep = || {
                    if want_enq {
                        got.0 = enq
                            .try_call(PacketBeat::no_param(
                                first,
                                last,
                                Bits::<16>::from_u64(data),
                            ))
                            .is_some();
                    }
                };
                let mut dp = || {
                    if want_deq {
                        got.1 = deq.try_call(());
                    }
                };
                let mut pp = || {
                    if want_peek {
                        got.2 = peek.try_call(());
                    }
                };
                sim.tick_parts(&mut [(ei, &mut ep), (di, &mut dp), (pi, &mut pp)]);
            }
            let mut inputs = zero_inputs(&ts);
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0.first".into(), first as u128);
            inputs.insert("enq_arg0.last".into(), last as u128);
            inputs.insert("enq_arg0.payload".into(), data as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            for (got_beat, prefix) in [(got.1, "deq_ret"), (got.2, "peek_ret")] {
                if let Some(b) = got_beat {
                    assert_eq!(outputs[&format!("{prefix}.first")], b.first as u128);
                    assert_eq!(outputs[&format!("{prefix}.last")], b.last as u128);
                    assert_eq!(
                        outputs[&format!("{prefix}.payload")],
                        b.payload.to_u64() as u128
                    );
                    assert_eq!(outputs[&format!("{prefix}.param")], b.param as u128);
                }
            }
            {
                let b = q.borrow();
                assert_eq!(next["mux"], b.mux as u128, "DownConverterCL mux");
                assert_eq!(
                    next["in_req.valid"],
                    b.in_req.valid() as u128,
                    "DownConverterCL in_req.valid"
                );
                assert_eq!(
                    next["taken.valid"],
                    b.taken.valid() as u128,
                    "DownConverterCL taken.valid"
                );
            }
            state = next;
            cycles += 1;
        }
    }
    println!("tier3 corpus DownConverterCL: {cycles} cycles (simulator = encoder)");
    cycles
}

/// UnpackCL<u64, u64, 4, false>: enq/deq/peek in schedule
/// order; acceptance, slice beats, mux and slot validity
/// asserted against the encoder every cycle.
fn unpack_sim_diff() -> usize {
    use ratchet::{bind, Caller, Sim};
    use ratchet_stdlib::gearbox::UnpackCL;
    use ratchet_stdlib::packet::PacketBeat;
    type Dut = UnpackCL<u64, u64, 4, false>;
    let ts = corpus_ts("UnpackCL");
    let mut rng = Lcg(0x09ac ^ 8);
    let mut cycles = 0usize;
    for _trial in 0..50 {
        let mut sim = Sim::new();
        let q = sim.add(Dut::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &q, Dut::enq_ref());
        bind(&mut deq, &q, Dut::deq_ref());
        bind(&mut peek, &q, Dut::peek_ref());
        let ei = sim.declare_external(&enq);
        let di = sim.declare_external(&deq);
        let pi = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let want_peek = rng.below(2) == 0;
            let first = rng.below(2) == 0;
            let last = rng.below(2) == 0;
            let payload = [
                rng.below(1000),
                rng.below(1000),
                rng.below(1000),
                rng.below(1000),
            ];
            let param = rng.below(100);
            let mut got = (false, None, None);
            {
                let mut ep = || {
                    if want_enq {
                        got.0 = enq
                            .try_call(PacketBeat::new(first, last, payload, param))
                            .is_some();
                    }
                };
                let mut dp = || {
                    if want_deq {
                        got.1 = deq.try_call(());
                    }
                };
                let mut pp = || {
                    if want_peek {
                        got.2 = peek.try_call(());
                    }
                };
                sim.tick_parts(&mut [(ei, &mut ep), (di, &mut dp), (pi, &mut pp)]);
            }
            let mut inputs = zero_inputs(&ts);
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0.first".into(), first as u128);
            inputs.insert("enq_arg0.last".into(), last as u128);
            for (i, v) in payload.iter().enumerate() {
                inputs.insert(format!("enq_arg0.payload[{i}]"), *v as u128);
            }
            inputs.insert("enq_arg0.param".into(), param as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            for (got_beat, prefix) in [(got.1, "deq_ret"), (got.2, "peek_ret")] {
                if let Some(b) = got_beat {
                    assert_eq!(outputs[&format!("{prefix}.first")], b.first as u128);
                    assert_eq!(outputs[&format!("{prefix}.last")], b.last as u128);
                    assert_eq!(outputs[&format!("{prefix}.payload")], b.payload as u128);
                    assert_eq!(outputs[&format!("{prefix}.param")], b.param as u128);
                }
            }
            {
                let b = q.borrow();
                assert_eq!(next["mux"], b.mux as u128, "UnpackCL mux");
                assert_eq!(
                    next["in_req.valid"],
                    b.in_req.valid() as u128,
                    "UnpackCL in_req.valid"
                );
                assert_eq!(
                    next["taken.valid"],
                    b.taken.valid() as u128,
                    "UnpackCL taken.valid"
                );
            }
            state = next;
            cycles += 1;
        }
    }
    println!("tier3 corpus UnpackCL: {cycles} cycles (simulator = encoder)");
    cycles
}

/// SeqPlruCL<4, 4>: access/current_state/update/way in
/// schedule order, set indices in range; acceptance,
/// returns, per-set state and slot validity asserted
/// against the encoder every cycle.
fn seq_plru_sim_diff() -> usize {
    use ratchet::{bind, Caller, Sim};
    use ratchet_stdlib::replacement::{SeqPlruCL, SeqPlruUpdate};
    type Dut = SeqPlruCL<4, 4>;
    let ts = corpus_ts("SeqPlruCL");
    let mut rng = Lcg(0x5e91 ^ 10);
    let mut cycles = 0usize;
    for _trial in 0..10 {
        let mut sim = Sim::new();
        let q = sim.add(Dut::construct());
        let mut access = Caller::unbound();
        let mut cur = Caller::unbound();
        let mut update = Caller::unbound();
        let mut way = Caller::unbound();
        bind(&mut access, &q, Dut::access_ref());
        bind(&mut cur, &q, Dut::current_state_ref());
        bind(&mut update, &q, Dut::update_ref());
        bind(&mut way, &q, Dut::way_ref());
        let ai = sim.declare_external(&access);
        let ci = sim.declare_external(&cur);
        let ui = sim.declare_external(&update);
        let wi = sim.declare_external(&way);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_access = rng.below(2) == 0;
            let access_set = rng.below(4) as u32;
            let want_cur = rng.below(2) == 0;
            let want_update = rng.below(2) == 0;
            let msg = SeqPlruUpdate {
                valid: rng.below(2) == 0,
                hit: rng.below(2) == 0,
                set: rng.below(4) as u32,
                way: rng.below(8) as u32,
            };
            let want_way = rng.below(2) == 0;
            let mut got = (false, None, false, None);
            {
                let mut ap = || {
                    if want_access {
                        got.0 = access.try_call(access_set).is_some();
                    }
                };
                let mut cp = || {
                    if want_cur {
                        got.1 = cur.try_call(());
                    }
                };
                let mut up = || {
                    if want_update {
                        got.2 = update.try_call(msg).is_some();
                    }
                };
                let mut wp = || {
                    if want_way {
                        got.3 = way.try_call(());
                    }
                };
                sim.tick_parts(&mut [
                    (ai, &mut ap),
                    (ci, &mut cp),
                    (ui, &mut up),
                    (wi, &mut wp),
                ]);
            }
            let mut inputs = zero_inputs(&ts);
            inputs.insert("access_called".into(), got.0 as u128);
            inputs.insert("access_arg0".into(), access_set as u128);
            inputs.insert("current_state_called".into(), got.1.is_some() as u128);
            inputs.insert("update_called".into(), got.2 as u128);
            inputs.insert("update_arg0.valid".into(), msg.valid as u128);
            inputs.insert("update_arg0.hit".into(), msg.hit as u128);
            inputs.insert("update_arg0.set".into(), msg.set as u128);
            inputs.insert("update_arg0.way".into(), msg.way as u128);
            inputs.insert("way_called".into(), got.3.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["current_state_ret"], v.to_u64() as u128);
            }
            if let Some(v) = got.3 {
                assert_eq!(outputs["way_ret"], v as u128);
            }
            {
                let b = q.borrow();
                for i in 0..4 {
                    assert_eq!(
                        next[&format!("state[{i}]")],
                        b.state[i].to_u64() as u128,
                        "SeqPlruCL state[{i}]"
                    );
                }
                assert_eq!(next["cur_state"], b.cur_state.to_u64() as u128);
                assert_eq!(next["access_req.valid"], b.access_req.valid() as u128);
                assert_eq!(next["update_req.valid"], b.update_req.valid() as u128);
            }
            state = next;
            cycles += 1;
        }
    }
    println!("tier3 corpus SeqPlruCL: {cycles} cycles (simulator = encoder)");
    cycles
}

/// SetAssocLruCL<2, 4, false, 3>: access/lanes/state_read/
/// way in schedule order, set indices in range; acceptance,
/// returns, per-set state and slot validity asserted
/// against the encoder every cycle.
fn set_assoc_sim_diff() -> usize {
    use ratchet::{bind, Caller, Sim};
    use ratchet_stdlib::replacement::{SetAssocAccess, SetAssocLruCL};
    type Dut = SetAssocLruCL<2, 4, false, 3>;
    let ts = corpus_ts("SetAssocLruCL");
    let mut rng = Lcg(0x5a71 ^ 13);
    let mut cycles = 0usize;
    for _trial in 0..10 {
        let mut sim = Sim::new();
        let q = sim.add(Dut::construct());
        let mut access = Caller::unbound();
        let mut lanes: Vec<Caller<Option<SetAssocAccess>, ()>> = Vec::new();
        let mut state_read = Caller::unbound();
        let mut way = Caller::unbound();
        bind(&mut access, &q, Dut::access_ref());
        for i in 0..3 {
            let mut lane = Caller::unbound();
            bind(&mut lane, &q, Dut::access_lane_ref(i));
            lanes.push(lane);
        }
        bind(&mut state_read, &q, Dut::state_read_ref());
        bind(&mut way, &q, Dut::way_ref());
        let ai = sim.declare_external(&access);
        let lane_ids: Vec<_> = lanes.iter().map(|l| sim.declare_external(l)).collect();
        let si = sim.declare_external(&state_read);
        let wi = sim.declare_external(&way);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_access = rng.below(2) == 0;
            let access_msg = SetAssocAccess {
                set: rng.below(2) as u32,
                touch_way: rng.below(8) as u32,
            };
            let mut lane_msgs: [Option<SetAssocAccess>; 3] = [None; 3];
            let mut want_lane = [false; 3];
            for i in 0..3 {
                want_lane[i] = rng.below(2) == 0;
                if rng.below(2) == 0 {
                    lane_msgs[i] = Some(SetAssocAccess {
                        set: rng.below(2) as u32,
                        touch_way: rng.below(8) as u32,
                    });
                }
            }
            let want_sr = rng.below(2) == 0;
            let sr_set = rng.below(2) as u32;
            let want_way = rng.below(2) == 0;
            let way_set = rng.below(2) as u32;
            let mut got_access = false;
            let (mut got_lane0, mut got_lane1, mut got_lane2) = (false, false, false);
            let mut got_sr = None;
            let mut got_way = None;
            {
                let mut ap = || {
                    if want_access {
                        got_access = access.try_call(access_msg).is_some();
                    }
                };
                let mut lp0 = || {
                    if want_lane[0] {
                        got_lane0 = lanes[0].try_call(lane_msgs[0]).is_some();
                    }
                };
                let mut lp1 = || {
                    if want_lane[1] {
                        got_lane1 = lanes[1].try_call(lane_msgs[1]).is_some();
                    }
                };
                let mut lp2 = || {
                    if want_lane[2] {
                        got_lane2 = lanes[2].try_call(lane_msgs[2]).is_some();
                    }
                };
                let mut sp = || {
                    if want_sr {
                        got_sr = state_read.try_call(sr_set);
                    }
                };
                let mut wp = || {
                    if want_way {
                        got_way = way.try_call(way_set);
                    }
                };
                sim.tick_parts(&mut [
                    (ai, &mut ap),
                    (lane_ids[0], &mut lp0),
                    (lane_ids[1], &mut lp1),
                    (lane_ids[2], &mut lp2),
                    (si, &mut sp),
                    (wi, &mut wp),
                ]);
            }
            let mut inputs = zero_inputs(&ts);
            inputs.insert("access_called".into(), got_access as u128);
            inputs.insert("access_arg0.set".into(), access_msg.set as u128);
            inputs.insert(
                "access_arg0.touch_way".into(),
                access_msg.touch_way as u128,
            );
            for i in 0..3 {
                inputs.insert(
                    format!("access_lane_{i}_called"),
                    [got_lane0, got_lane1, got_lane2][i] as u128,
                );
                if let Some(m) = lane_msgs[i] {
                    inputs.insert(
                        format!("access_lane_{i}_arg0.is_some"),
                        1,
                    );
                    inputs.insert(
                        format!("access_lane_{i}_arg0.value.set"),
                        m.set as u128,
                    );
                    inputs.insert(
                        format!("access_lane_{i}_arg0.value.touch_way"),
                        m.touch_way as u128,
                    );
                }
            }
            inputs.insert("state_read_called".into(), got_sr.is_some() as u128);
            inputs.insert("state_read_arg0".into(), sr_set as u128);
            inputs.insert("way_called".into(), got_way.is_some() as u128);
            inputs.insert("way_arg0".into(), way_set as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got_sr {
                assert_eq!(outputs["state_read_ret"], v.to_u64() as u128);
            }
            if let Some(v) = got_way {
                assert_eq!(outputs["way_ret"], v as u128);
            }
            {
                let b = q.borrow();
                for i in 0..2 {
                    assert_eq!(
                        next[&format!("state[{i}]")],
                        b.state[i].to_u64() as u128,
                        "SetAssocLruCL state[{i}]"
                    );
                }
                assert_eq!(next["access_req.valid"], b.access_req.valid() as u128);
                for i in 0..3 {
                    assert_eq!(
                        next[&format!("lane_req[{i}].valid")],
                        b.lane_req[i].valid() as u128,
                        "SetAssocLruCL lane_req[{i}].valid"
                    );
                }
            }
            state = next;
            cycles += 1;
        }
    }
    println!("tier3 corpus SetAssocLruCL: {cycles} cycles (simulator = encoder)");
    cycles
}

#[test]
fn tier3_corpus_action_programs_partition() {
    // Per-action SSA slices partition the tick step after any
    // pre-COMMIT default assigns, and every component's
    // generated module carries a hypothesis-free schedule
    // invariance theorem with no tabled reason.
    let files = generate_corpus_files().expect("generate corpus Lean");
    let mut invariant = 0usize;
    for (rel, content) in &files {
        if rel.contains("/Corpus/") {
            assert!(
                content.contains("_schedule_invariant"),
                "{rel}: no schedule invariance theorem"
            );
            assert!(
                content.contains("scheduleTabled := none"),
                "{rel}: schedule invariance tabled"
            );
            invariant += 1;
        }
    }
    assert_eq!(invariant, 60, "corpus components with invariance");
    for entry in STDLIB_CORPUS {
        let enc = encode_corpus_entry(entry).expect("encode");
        let progs = &enc.action_programs;
        assert!(!progs.is_empty(), "{}: no action programs", entry.name);
        assert_eq!(progs[0].kind, "commit", "{}: first program", entry.name);
        let mut cursor = progs[0].assign_start;
        for prog in progs {
            assert_eq!(
                prog.assign_start, cursor,
                "{}: {} slice not contiguous",
                entry.name, prog.display
            );
            assert!(prog.assign_end >= prog.assign_start);
            cursor = prog.assign_end;
        }
        assert_eq!(
            cursor,
            enc.ts.step.len(),
            "{}: slices do not cover tick step",
            entry.name
        );
        let once = progs.iter().filter(|p| p.action_index.is_some()).count();
        assert_eq!(
            once,
            enc.schedule_dag.actions.len(),
            "{}: ONCE program count vs DAG",
            entry.name
        );
    }
    println!("tier3 corpus action programs: 60 components partition, 60 invariance theorems");
}
