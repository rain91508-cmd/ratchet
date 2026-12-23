//! Tests for `ratchet_stdlib::replacement`: firtool-SV replay
//! (stateful and combinational-exhaustive) for `PseudoLRU` /
//! `TrueLRU`, exhaustive pure-helper checks against an
//! independent recursive transliteration of the Scala,
//! `ReorderQueue` CAM stimulus replay, directed quirk tests,
//! randomized golden cross-check, schedule-seed invariance.
//! See the module docs in `src/replacement.rs` for the judge
//! method and the pinned order/quirk contract.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::replacement::pure;
use ratchet_stdlib::replacement::{
    PseudoLruCL, ReorderEnq, ReorderQueueCamCL, SeqPlruCL, SeqPlruUpdate, SetAssocAccess,
    SetAssocLruCL, TrueLruCL,
};

// ============================ LRU stateful replay ============================

macro_rules! run_lru {
    ($comp:ty, $construct:expr) => {{
        let mut sim = Sim::new();
        let dut = sim.add($construct);
        let mut access = Caller::unbound();
        bind(&mut access, &dut, <$comp>::access_ref());
        let mut way = Caller::unbound();
        bind(&mut way, &dut, <$comp>::way_ref());
        let mut state = Caller::unbound();
        bind(&mut state, &dut, <$comp>::state_read_ref());
        sim.declare_external(&access);
        sim.declare_external(&way);
        sim.declare_external(&state);
        sim.elaborate().expect("elaborate");
        let mut obs = Vec::new();
        for cyc in 0..TOUCH_VALID.len() {
            let mut got = (0u32, 0u32);
            sim.tick_with(|| {
                got.0 = way.try_call(()).expect("way query");
                got.1 = state.try_call(()).expect("state query").to_u64() as u32;
                if TOUCH_VALID[cyc] {
                    assert!(
                        access.try_call(TOUCH_WAY[cyc]).is_some(),
                        "cycle {cyc} access"
                    );
                }
            });
            obs.push(got);
        }
        obs
    }};
}

fn parse_pairs(s: &str) -> Vec<(u32, u32)> {
    s.split(';')
        .map(|entry| {
            let f: Vec<u32> = entry.split(',').map(|x| x.parse().unwrap()).collect();
            (f[0], f[1])
        })
        .collect()
}

#[test]
fn lru_stateful_sv_replay() {
    let obs = run_lru!(PseudoLruCL<4>, PseudoLruCL::<4>::construct());
    assert_eq!(obs, parse_pairs(EXP_PLRU4), "PseudoLRU(4) way/state trace");
    let obs = run_lru!(TrueLruCL<4>, TrueLruCL::<4>::construct());
    assert_eq!(obs, parse_pairs(EXP_LRU4), "TrueLRU(4) way/state trace");
}

fn comb_got<const WAYS: usize>(is_plru: bool, state: Bits<32>, touch: u32) -> (u32, u32) {
    if is_plru {
        (
            pure::plru_next::<WAYS>(state, touch).to_u64() as u32,
            pure::plru_way::<WAYS>(state),
        )
    } else {
        (
            pure::lru_next::<WAYS>(state, touch).to_u64() as u32,
            pure::lru_way::<WAYS>(state),
        )
    }
}

#[test]
fn lru_comb_sv_exhaustive() {
    // Every state x every truncated touch value, firtool SV.
    for (ways, expected, is_plru) in [
        (3u32, EXP_PLRU_COMB3, true),
        (4, EXP_PLRU_COMB4, true),
        (5, EXP_PLRU_COMB5, true),
        (3, EXP_LRU_COMB3, false),
        (4, EXP_LRU_COMB4, false),
    ] {
        let expected = parse_pairs(expected);
        let nbits = if is_plru {
            pure::plru_nbits(ways)
        } else {
            pure::lru_nbits(ways)
        };
        let touch_values = 1u32 << (32 - (ways - 1).leading_zeros());
        let mut idx = 0;
        for state in 0..(1u32 << nbits) {
            for touch in 0..touch_values {
                let state_bits = Bits::<32>::from_u64(state as u64);
                let got = match (is_plru, ways) {
                    (true, 3) => comb_got::<3>(true, state_bits, touch),
                    (true, 4) => comb_got::<4>(true, state_bits, touch),
                    (true, 5) => comb_got::<5>(true, state_bits, touch),
                    (false, 3) => comb_got::<3>(false, state_bits, touch),
                    (false, 4) => comb_got::<4>(false, state_bits, touch),
                    _ => unreachable!(),
                };
                assert_eq!(
                    got, expected[idx],
                    "{} ways={ways} state={state} touch={touch}",
                    if is_plru { "plru" } else { "lru" }
                );
                idx += 1;
            }
        }
        assert_eq!(idx, expected.len());
    }
}

// ============================ pure exhaustive vs Scala transliteration ============================

fn ceil_log2(x: u32) -> u32 {
    let mut bits = 0;
    let mut covered = 1;
    while covered < x {
        covered *= 2;
        bits += 1;
    }
    bits
}

/// Recursive transliteration of `PseudoLRU.get_next_state`
/// (state segment, touch, tree ways) from the Scala.
fn scala_plru_next(state: u32, touch: u32, tree: u32) -> u32 {
    if tree > 2 {
        let right = 1u32 << (ceil_log2(tree) - 1);
        let left = tree - right;
        let set_left_older = (touch >> (ceil_log2(tree) - 1)) & 1 == 0;
        let left_state = (state >> (right - 1)) & ((1u32 << (left - 1)) - 1);
        let right_state = state & ((1u32 << (right - 1)) - 1);
        let top = (set_left_older as u32) << (tree - 2);
        if left > 1 {
            let new_left = if set_left_older {
                left_state
            } else {
                scala_plru_next(left_state, touch & ((1u32 << ceil_log2(left)) - 1), left)
            };
            let new_right = if set_left_older {
                scala_plru_next(right_state, touch & (right - 1), right)
            } else {
                right_state
            };
            top | (new_left << (right - 1)) | new_right
        } else {
            let new_right = if set_left_older {
                scala_plru_next(right_state, touch & (right - 1), right)
            } else {
                right_state
            };
            top | new_right
        }
    } else if tree == 2 {
        (touch & 1) ^ 1
    } else {
        0
    }
}

/// Recursive transliteration of `PseudoLRU.get_replace_way`.
fn scala_plru_way(state: u32, tree: u32) -> u32 {
    if tree > 2 {
        let right = 1u32 << (ceil_log2(tree) - 1);
        let left = tree - right;
        let left_older = (state >> (tree - 2)) & 1 != 0;
        let left_state = (state >> (right - 1)) & ((1u32 << (left - 1)) - 1);
        let right_state = state & ((1u32 << (right - 1)) - 1);
        if left > 1 {
            ((left_older as u32) << ceil_log2(tree).saturating_sub(1))
                | if left_older {
                    scala_plru_way(left_state, left)
                } else {
                    scala_plru_way(right_state, right)
                }
        } else if left_older {
            1u32 << ceil_log2(tree).saturating_sub(1)
        } else {
            scala_plru_way(right_state, right)
        }
    } else if tree == 2 {
        state & 1
    } else {
        0
    }
}

/// Transliteration of `TrueLRU` via the extracted
/// more-recent matrix, as the Scala computes it.
fn scala_lru(state: u32, touch: u32, ways: u32) -> (u32, u32) {
    // more_recent[i] has bit j set iff j is more recent than i
    // (only j > i is stored, in the packed segment for i).
    let mut more_recent = vec![0u32; ways as usize];
    let mut lsb = 0u32;
    for i in 0..ways.saturating_sub(1) {
        let width = ways - i - 1;
        let seg = (state >> lsb) & ((1u32 << width) - 1);
        more_recent[i as usize] = seg << (i + 1);
        lsb += width;
    }
    // get_replace_way: OHToUInt of the LRU decode.
    let mut way = 0u32;
    for i in 0..ways {
        let upper = i == ways - 1
            || (more_recent[i as usize] >> (i + 1)) == (1u32 << (ways - i - 1)) - 1;
        let lower = i == 0 || (0..ways).all(|e| (more_recent[e as usize] >> i) & 1 == 0);
        if upper && lower {
            way |= i;
        }
    }
    // get_next_state: touched row cleared, touch bit set in
    // every other row; then repack the segments.
    let touch_trunc = touch & ((1u32 << ceil_log2(ways)) - 1);
    let way_dec = if touch_trunc < ways {
        1u32 << touch_trunc
    } else {
        0
    };
    let mut next = 0u32;
    let mut lsb = 0u32;
    for i in 0..ways.saturating_sub(1) {
        let row = if i == touch_trunc {
            0
        } else {
            more_recent[i as usize] | way_dec
        };
        let width = ways - i - 1;
        next |= ((row >> (i + 1)) & ((1u32 << width) - 1)) << lsb;
        lsb += width;
    }
    (next, way)
}

fn check_plru<const WAYS: usize>() {
    let ways = WAYS as u32;
    let nbits = pure::plru_nbits(ways);
    let touch_values = 1u32 << ceil_log2(ways).max(1);
    for state in 0..(1u32 << nbits) {
        assert_eq!(
            pure::plru_way::<WAYS>(Bits::<32>::from_u64(state as u64)),
            scala_plru_way(state, ways),
            "plru_way ways={ways} state={state}"
        );
        for touch in 0..touch_values {
            let trunc = touch & ((1u32 << ceil_log2(ways)) - 1);
            let expect = if ways <= 1 {
                0
            } else {
                scala_plru_next(state, trunc, ways)
            };
            assert_eq!(
                pure::plru_next::<WAYS>(Bits::<32>::from_u64(state as u64), touch)
                    .to_u64() as u32,
                expect,
                "plru_next ways={ways} state={state} touch={touch}"
            );
        }
    }
}

fn check_lru<const WAYS: usize>() {
    let ways = WAYS as u32;
    let nbits = pure::lru_nbits(ways);
    // Exhaustive over states up to ways = 6 (2^15); ways 7/8
    // sample states deterministically (firtool fixture and
    // the matrix form cover the structure; the state space
    // is 2^21 / 2^28).
    let states: Vec<u32> = if ways <= 6 {
        (0..(1u32 << nbits)).collect()
    } else {
        (0..200_000u32)
            .map(|k| k.wrapping_mul(2654435761) >> (32 - nbits))
            .collect()
    };
    let touch_values = 1u32 << ceil_log2(ways).max(1);
    for state in states {
        for touch in 0..touch_values {
            let (expect_next, expect_way) = if ways <= 1 {
                (0, 0)
            } else {
                scala_lru(state, touch, ways)
            };
            assert_eq!(
                pure::lru_way::<WAYS>(Bits::<32>::from_u64(state as u64)),
                expect_way,
                "lru_way ways={ways} state={state}"
            );
            assert_eq!(
                pure::lru_next::<WAYS>(Bits::<32>::from_u64(state as u64), touch)
                    .to_u64() as u32,
                expect_next,
                "lru_next ways={ways} state={state} touch={touch}"
            );
        }
    }
}

#[test]
fn pure_lru_exhaustive_small_ways() {
    check_plru::<1>();
    check_plru::<2>();
    check_plru::<3>();
    check_plru::<4>();
    check_plru::<5>();
    check_plru::<6>();
    check_plru::<7>();
    check_plru::<8>();
    check_plru::<9>();
    check_lru::<1>();
    check_lru::<2>();
    check_lru::<3>();
    check_lru::<4>();
    check_lru::<5>();
    check_lru::<6>();
    check_lru::<7>();
    check_lru::<8>();
}

#[test]
fn directed_lru_timing_and_degenerate() {
    // way() in the access cycle is the pre-access victim; the
    // update lands at the edge. ways = 1 is constant.
    let mut sim = Sim::new();
    let dut = sim.add(TrueLruCL::<4>::construct());
    let one = sim.add(PseudoLruCL::<1>::construct());
    let mut access = Caller::unbound();
    bind(&mut access, &dut, TrueLruCL::<4>::access_ref());
    let mut way = Caller::unbound();
    bind(&mut way, &dut, TrueLruCL::<4>::way_ref());
    let mut access1 = Caller::unbound();
    bind(&mut access1, &one, PseudoLruCL::<1>::access_ref());
    let mut way1 = Caller::unbound();
    bind(&mut way1, &one, PseudoLruCL::<1>::way_ref());
    sim.declare_external(&access);
    sim.declare_external(&way);
    sim.declare_external(&access1);
    sim.declare_external(&way1);
    sim.elaborate().expect("elaborate");
    // Reset victim: PLRU way 0, TrueLRU the highest way.
    sim.tick_with(|| {
        assert_eq!(way.try_call(()), Some(3));
        assert_eq!(way1.try_call(()), Some(0));
        assert!(access.try_call(3).is_some());
        assert!(access1.try_call(0).is_some());
    });
    // After touching way 3 it is most recent; victim is way 2.
    sim.tick_with(|| {
        assert_eq!(way.try_call(()), Some(2));
        assert_eq!(way1.try_call(()), Some(0));
    });
}

// ============================ ReorderQueue CAM ============================

/// One cycle: `(enq_valid, enq_tag, enq_data, deq_valid,
/// deq_tag)` in, `(enq_ready, deq_result)` out. `deq_result`
/// is `None` when no dequeue is presented that cycle.
fn run_roq(stim: &[(bool, u32, u64, bool, u32)], seed: Option<u64>) -> Vec<(bool, Option<Option<u64>>)> {
    let mut sim = Sim::new();
    if let Some(seed) = seed {
        sim.set_sched_seed(seed);
    }
    let dut = sim.add(ReorderQueueCamCL::<u64, 3>::construct());
    let mut enq = Caller::unbound();
    bind(&mut enq, &dut, ReorderQueueCamCL::<u64, 3>::enq_ref());
    let mut deq = Caller::unbound();
    bind(&mut deq, &dut, ReorderQueueCamCL::<u64, 3>::deq_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");
    let mut obs = Vec::new();
    for &(ev, etag, edata, dv, dtag) in stim {
        let mut enq_ready = false;
        let mut deq_result = None;
        sim.tick_with(|| {
            enq_ready = enq.rdy();
            if ev {
                assert_eq!(
                    enq.try_call(ReorderEnq { tag: etag, data: edata }).is_some(),
                    enq_ready,
                    "enq attempt outcome must equal enq.ready"
                );
            }
            if dv {
                deq_result = Some(deq.try_call(dtag).expect("deq always ready"));
            }
        });
        obs.push((enq_ready, deq_result));
    }
    obs
}

#[test]
fn reorder_cam_sv_replay() {
    let stim: Vec<(bool, u32, u64, bool, u32)> = ROQ_STIM
        .split(';')
        .map(|entry| {
            let f: Vec<u64> = entry.split(',').map(|x| x.parse().unwrap()).collect();
            (f[0] != 0, f[1] as u32, f[2], f[3] != 0, f[4] as u32)
        })
        .collect();
    let expected: Vec<(bool, bool, u64)> = EXP_ROQ
        .split(';')
        .map(|entry| {
            let f: Vec<u64> = entry.split(',').map(|x| x.parse().unwrap()).collect();
            (f[0] != 0, f[1] != 0, f[2])
        })
        .collect();
    assert_eq!(stim.len(), expected.len());
    let obs = run_roq(&stim, None);
    for (cyc, (&(enq_ready, deq_result), &(e_ready, e_matches, e_data))) in
        obs.iter().zip(expected.iter()).enumerate()
    {
        assert_eq!(enq_ready, e_ready, "cycle {cyc}: enq.ready");
        // deq.data/matches are combinational outputs every
        // cycle; the harness only samples them on deq cycles,
        // where they must match exactly (data masked on
        // no-match).
        if stim[cyc].3 {
            let result = deq_result.expect("deq presented");
            assert_eq!(result.is_some(), e_matches, "cycle {cyc}: deq.matches");
            if e_matches {
                assert_eq!(result, Some(e_data), "cycle {cyc}: deq.data");
            }
        }
    }
}

#[test]
fn directed_reorder_order_and_quirk() {
    // Duplicate tags: lowest slot wins dequeue; enqueue takes
    // the lowest free slot; no-match dequeue frees slot 0.
    let stim = vec![
        (true, 1, 0xA1, false, 0),  // slot0 = (1,A1)
        (true, 2, 0xB2, false, 0),  // slot1 = (2,B2)
        (true, 1, 0xC3, false, 0),  // slot2 = (1,C3), full
        (true, 3, 0xD4, false, 0),  // enq not ready (full)
        (false, 0, 0, true, 1),     // deq tag1 -> A1 (lowest slot), frees slot0
        (true, 3, 0xD4, false, 0),  // slot0 = (3,D4)
        (false, 0, 0, true, 9),     // no match: frees slot0, D4 lost (quirk)
        (false, 0, 0, true, 3),     // tag3 now absent
        (false, 0, 0, true, 1),     // deq tag1 -> C3
        (false, 0, 0, true, 2),     // deq tag2 -> B2
    ];
    let obs = run_roq(&stim, None);
    assert!(!obs[3].0, "full queue: enq not ready");
    assert_eq!(obs[4].1, Some(Some(0xA1)));
    assert_eq!(obs[6].1, Some(None), "no-match deq");
    assert_eq!(obs[7].1, Some(None), "slot0 entry lost to the quirk");
    assert_eq!(obs[8].1, Some(Some(0xC3)));
    assert_eq!(obs[9].1, Some(Some(0xB2)));

    // Same-cycle enq + deq: enq ready is state-only (a freeing
    // deq does not refill), and an accepted enq is not visible
    // to the same-cycle deq.
    let stim = vec![
        (true, 4, 0xE5, false, 0),
        (true, 5, 0xF6, false, 0),
        (true, 6, 0x67, false, 0), // full
        (true, 7, 0x78, true, 5),  // enq not ready; deq tag5 -> F6
        (true, 7, 0x78, true, 7),  // enq accepted; deq tag7 same cycle: no match
        (false, 0, 0, true, 7),    // now tag7 present... unless the
                                   // no-match deq freed its slot:
                                   // enq took slot1, no-match frees
                                   // slot0, so tag7 survives.
    ];
    let obs = run_roq(&stim, None);
    assert!(!obs[3].0, "same-cycle deq does not refill enq ready");
    assert_eq!(obs[3].1, Some(Some(0xF6)));
    assert!(obs[4].0);
    assert_eq!(obs[4].1, Some(None), "enq not visible same cycle");
    assert_eq!(obs[5].1, Some(Some(0x78)));
}

#[test]
fn directed_reorder_query() {
    // query(tag) is the combinational lookup without freeing:
    // lowest matching slot wins, a miss is None, and the entry
    // is still there for a later dequeue.
    let mut sim = Sim::new();
    let dut = sim.add(ReorderQueueCamCL::<u64, 3>::construct());
    let mut enq = Caller::unbound();
    bind(&mut enq, &dut, ReorderQueueCamCL::<u64, 3>::enq_ref());
    let mut query = Caller::unbound();
    bind(&mut query, &dut, ReorderQueueCamCL::<u64, 3>::query_ref());
    let mut deq = Caller::unbound();
    bind(&mut deq, &dut, ReorderQueueCamCL::<u64, 3>::deq_ref());
    sim.declare_external(&enq);
    sim.declare_external(&query);
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(enq.try_call(ReorderEnq { tag: 1, data: 0xA1 }).is_some());
        // Not visible to a same-cycle query.
        assert_eq!(query.try_call(1), Some(None));
    });
    sim.tick_with(|| {
        assert!(enq.try_call(ReorderEnq { tag: 1, data: 0xC3 }).is_some());
        assert_eq!(query.try_call(1), Some(Some(0xA1)), "lowest slot wins");
        assert_eq!(query.try_call(9), Some(None), "miss");
    });
    sim.tick_with(|| {
        // Query did not free: dequeue still returns A1, then C3.
        assert_eq!(deq.try_call(1), Some(Some(0xA1)));
    });
    sim.tick_with(|| {
        assert_eq!(query.try_call(1), Some(Some(0xC3)));
        assert_eq!(deq.try_call(1), Some(Some(0xC3)));
    });
}

/// Golden slot model, quirk included, written from the pinned
/// contract in the module docs.
struct RoqGolden {
    slots: [Option<(u32, u64)>; 3],
}
impl RoqGolden {
    fn step(&mut self, ev: bool, etag: u32, edata: u64, dv: bool, dtag: u32) -> (bool, Option<Option<u64>>) {
        let enq_ready = self.slots.iter().any(|s| s.is_none());
        let deq_addr = self
            .slots
            .iter()
            .position(|s| matches!(s, Some((t, _)) if *t == dtag))
            .unwrap_or(0);
        let deq_result = if dv {
            Some(
                self.slots
                    .iter()
                    .find(|s| matches!(s, Some((t, _)) if *t == dtag))
                    .map(|s| s.unwrap().1),
            )
        } else {
            None
        };
        if ev && enq_ready {
            let addr = self.slots.iter().position(|s| s.is_none()).unwrap();
            self.slots[addr] = Some((etag, edata));
        }
        if dv {
            self.slots[deq_addr] = None;
        }
        (enq_ready, deq_result)
    }
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
}

#[test]
fn randomized_reorder_golden_and_seed() {
    for seed in [3u64, 99, 20261222] {
        let mut rng = Lcg(seed);
        let stim: Vec<(bool, u32, u64, bool, u32)> = (0..300)
            .map(|_| {
                (
                    rng.next() % 100 < 55,
                    (rng.next() % 10) as u32,
                    rng.next() % 256,
                    rng.next() % 100 < 50,
                    (rng.next() % 10) as u32,
                )
            })
            .collect();
        let obs = run_roq(&stim, None);
        let mut golden = RoqGolden { slots: [None; 3] };
        for (cyc, &(ev, etag, edata, dv, dtag)) in stim.iter().enumerate() {
            assert_eq!(
                obs[cyc],
                golden.step(ev, etag, edata, dv, dtag),
                "seed {seed} cycle {cyc}"
            );
        }
        assert_eq!(obs, run_roq(&stim, Some(42)), "sched-seed invariance");
        assert_eq!(obs, run_roq(&stim, Some(7)), "sched-seed invariance");
    }
}

// ============================ SeqPLRU ============================

struct SeqH<const SETS: usize, const WAYS: usize> {
    sim: Sim,
    access: Caller<u32, ()>,
    update: Caller<SeqPlruUpdate, ()>,
    way: Caller<(), u32>,
    cur: Caller<(), Bits<32>>,
}

impl<const SETS: usize, const WAYS: usize> SeqH<SETS, WAYS> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(seed) = seed {
            sim.set_sched_seed(seed);
        }
        let dut = sim.add(SeqPlruCL::<SETS, WAYS>::construct());
        let mut access = Caller::unbound();
        bind(&mut access, &dut, SeqPlruCL::<SETS, WAYS>::access_ref());
        let mut update = Caller::unbound();
        bind(&mut update, &dut, SeqPlruCL::<SETS, WAYS>::update_ref());
        let mut way = Caller::unbound();
        bind(&mut way, &dut, SeqPlruCL::<SETS, WAYS>::way_ref());
        let mut cur = Caller::unbound();
        bind(&mut cur, &dut, SeqPlruCL::<SETS, WAYS>::current_state_ref());
        sim.declare_external(&access);
        sim.declare_external(&update);
        sim.declare_external(&way);
        sim.declare_external(&cur);
        sim.elaborate().expect("elaborate SeqPlruCL");
        SeqH { sim, access, update, way, cur }
    }

    /// One cycle: observe (way, current_state), then present
    /// the optional access / update.
    fn cycle(
        &mut self,
        access: Option<u32>,
        update: Option<SeqPlruUpdate>,
    ) -> (u32, u32) {
        let mut obs = (0u32, 0u32);
        let access_c = &self.access;
        let update_c = &self.update;
        let way_c = &self.way;
        let cur_c = &self.cur;
        self.sim.tick_with(|| {
            obs.0 = way_c.try_call(()).expect("way query");
            obs.1 = cur_c.try_call(()).expect("current_state query").to_u64() as u32;
            if let Some(set) = access {
                assert!(access_c.try_call(set).is_some(), "access accepted");
            }
            if let Some(msg) = update {
                assert!(update_c.try_call(msg).is_some(), "update accepted");
            }
        });
        obs
    }
}

fn seq_update(valid: bool, hit: bool, set: u32, way: u32) -> SeqPlruUpdate {
    SeqPlruUpdate { valid, hit, set, way }
}

#[test]
fn directed_seq_plru_latency_update_and_hazard() {
    let mut h = SeqH::<4, 4>::new(None);
    // Cycle 0: reset current_state = 0, victim way 0.
    // access(0) lands at the edge, not combinationally.
    assert_eq!(h.cycle(Some(0), None), (0, 0));
    // Cycle 1: current_state = state[0] = 0. Miss update
    // writes plru_next(0, victim 0) = 0b101 to set 0, and a
    // same-cycle access(0) captures the pre-write state 0
    // (read-under-write = old, no bypass).
    assert_eq!(
        h.cycle(Some(0), Some(seq_update(true, false, 0, 0))),
        (0, 0)
    );
    // Cycle 2: stale current_state 0 / victim 0, where the
    // fresh state 0b101 would give victim 2. A hit update
    // for way 2 computed from the stale state writes
    // plru_next(0, 2) = 0b010, losing the cycle-1 update
    // (fresh would be plru_next(0b101, 2) = 0b011).
    // access(0) this cycle captures state[0] = 0b101.
    assert_eq!(
        h.cycle(Some(0), Some(seq_update(true, true, 0, 2))),
        (0, 0),
        "same-set back-to-back access sees stale state"
    );
    // Cycle 3: current_state = 0b101, victim 2.
    // valid = false writes nothing; access(0) captures the
    // cycle-2 write 0b010.
    assert_eq!(
        h.cycle(Some(0), Some(seq_update(false, true, 0, 3))),
        (2, 0b101)
    );
    // Cycle 4: current_state = 0b010 (first update lost),
    // victim 0. No access: current_state holds next cycle.
    assert_eq!(h.cycle(None, None), (0, 0b010));
    assert_eq!(h.cycle(None, None), (0, 0b010), "current_state holds");
    // Set isolation: set 1 was never written.
    assert_eq!(h.cycle(Some(1), None), (0, 0b010));
    assert_eq!(h.cycle(None, None), (0, 0), "set 1 still reset state");
}

#[test]
fn randomized_seq_plru_golden_and_seed() {
    // Golden model of the module-doc contract, built on the
    // SV-verified pure helpers. Non-power-of-two sets/ways.
    fn run(seed: Option<u64>, stim_seed: u64) -> Vec<(u32, u32)> {
        let mut h = SeqH::<5, 5>::new(seed);
        let mut rng = Lcg(stim_seed);
        let mut mem = [Bits::<32>::ZERO; 5];
        let mut cur = Bits::<32>::ZERO;
        let mut obs = Vec::new();
        for cyc in 0..500 {
            let access = if rng.next() % 100 < 70 {
                Some((rng.next() % 5) as u32)
            } else {
                None
            };
            let update = if rng.next() % 100 < 70 {
                Some(seq_update(
                    rng.next() % 100 < 80,
                    rng.next() % 2 == 0,
                    (rng.next() % 5) as u32,
                    (rng.next() % 8) as u32,
                ))
            } else {
                None
            };
            let expected = (
                pure::plru_way::<5>(cur),
                cur.to_u64() as u32,
            );
            let got = h.cycle(access, update);
            assert_eq!(got, expected, "cycle {cyc}");
            obs.push(got);
            // Golden edge: capture pre-write, then write.
            let captured = access.map(|set| mem[set as usize]);
            if let Some(msg) = update {
                if msg.valid {
                    let touch = if msg.hit {
                        msg.way
                    } else {
                        pure::plru_way::<5>(cur)
                    };
                    mem[msg.set as usize] = pure::plru_next::<5>(cur, touch);
                }
            }
            if let Some(v) = captured {
                cur = v;
            }
        }
        obs
    }
    let obs = run(None, 20261223);
    assert_eq!(obs, run(Some(42), 20261223), "sched-seed invariance");
    assert_eq!(obs, run(Some(7), 20261223), "sched-seed invariance");
    run(None, 99);
}

// ============================ SetAssocLRU ============================

struct SetAssocH<const SETS: usize, const WAYS: usize, const PLRU: bool, const LANES: usize> {
    sim: Sim,
    access: Caller<SetAssocAccess, ()>,
    lanes: Vec<Caller<Option<SetAssocAccess>, ()>>,
    way: Caller<u32, u32>,
    state: Caller<u32, Bits<32>>,
}

impl<const SETS: usize, const WAYS: usize, const PLRU: bool, const LANES: usize>
    SetAssocH<SETS, WAYS, PLRU, LANES>
{
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(seed) = seed {
            sim.set_sched_seed(seed);
        }
        let dut = sim.add(SetAssocLruCL::<SETS, WAYS, PLRU, LANES>::construct());
        let mut access = Caller::unbound();
        bind(
            &mut access,
            &dut,
            SetAssocLruCL::<SETS, WAYS, PLRU, LANES>::access_ref(),
        );
        let mut lanes = Vec::new();
        for i in 0..LANES {
            let mut lane = Caller::unbound();
            bind(
                &mut lane,
                &dut,
                SetAssocLruCL::<SETS, WAYS, PLRU, LANES>::access_lane_ref(i),
            );
            lanes.push(lane);
        }
        let mut way = Caller::unbound();
        bind(
            &mut way,
            &dut,
            SetAssocLruCL::<SETS, WAYS, PLRU, LANES>::way_ref(),
        );
        let mut state = Caller::unbound();
        bind(
            &mut state,
            &dut,
            SetAssocLruCL::<SETS, WAYS, PLRU, LANES>::state_read_ref(),
        );
        sim.declare_external(&access);
        for lane in &lanes {
            sim.declare_external(lane);
        }
        sim.declare_external(&way);
        sim.declare_external(&state);
        sim.elaborate().expect("elaborate SetAssocLruCL");
        SetAssocH { sim, access, lanes, way, state }
    }

    /// One cycle: observe (way(query), state_read(query)),
    /// then present the optional single access and lanes.
    fn cycle(
        &mut self,
        query: u32,
        access: Option<SetAssocAccess>,
        lanes: &[Option<SetAssocAccess>],
    ) -> (u32, u32) {
        assert_eq!(lanes.len(), LANES);
        let mut obs = (0u32, 0u32);
        let access_c = &self.access;
        let lanes_c = &self.lanes;
        let way_c = &self.way;
        let state_c = &self.state;
        self.sim.tick_with(|| {
            obs.0 = way_c.try_call(query).expect("way query");
            obs.1 = state_c.try_call(query).expect("state query").to_u64() as u32;
            if let Some(msg) = access {
                assert!(access_c.try_call(msg).is_some(), "access accepted");
            }
            for (i, lane) in lanes.iter().enumerate() {
                assert!(
                    lanes_c[i].try_call(*lane).is_some(),
                    "lane {i} accepted"
                );
            }
        });
        obs
    }
}

fn sa(set: u32, touch_way: u32) -> SetAssocAccess {
    SetAssocAccess { set, touch_way }
}

#[test]
fn directed_set_assoc_plru_and_lru() {
    // PLRU: single access folds before the lane touches
    // (pinned order); invalid lane is a no-op; way() in the
    // access cycle is the pre-access victim.
    let mut h = SetAssocH::<2, 4, true, 3>::new(None);
    let obs = h.cycle(
        0,
        Some(sa(0, 0)),
        &[Some(sa(0, 2)), None, Some(sa(1, 3))],
    );
    assert_eq!(obs, (0, 0), "pre-access victim/state");
    // set 0: plru_next(plru_next(0, 0) = 0b101, 2) = 0b011,
    // victim 1. set 1: plru_next(0, 3) = 0, victim 0.
    assert_eq!(h.cycle(0, None, &[None, None, None]), (1, 0b011));
    assert_eq!(h.cycle(1, None, &[None, None, None]), (0, 0));

    // TrueLRU: reset victim is the highest way; two lanes
    // touching the same set fold in lane order (3 then 0),
    // leaving way 2 the victim.
    let mut h = SetAssocH::<2, 4, false, 3>::new(None);
    let obs = h.cycle(0, None, &[Some(sa(0, 3)), Some(sa(0, 0)), None]);
    assert_eq!(obs, (3, 0), "reset victim is highest way");
    let expected_state = pure::lru_next::<4>(
        pure::lru_next::<4>(Bits::<32>::ZERO, 3),
        0,
    )
    .to_u64() as u32;
    assert_eq!(
        h.cycle(0, None, &[None, None, None]),
        (2, expected_state)
    );
    assert_eq!(h.cycle(1, None, &[None, None, None]), (3, 0));
}

#[test]
fn randomized_set_assoc_golden_and_seed() {
    fn run<const SETS: usize, const WAYS: usize, const PLRU: bool>(
        seed: Option<u64>,
        stim_seed: u64,
    ) -> Vec<(u32, u32)> {
        let mut h = SetAssocH::<SETS, WAYS, PLRU, 3>::new(seed);
        let mut rng = Lcg(stim_seed);
        let mut mem = vec![Bits::<32>::ZERO; SETS];
        let mut obs = Vec::new();
        for cyc in 0..500 {
            let query = (rng.next() % SETS as u64) as u32;
            let access = if rng.next() % 100 < 40 {
                Some(sa(
                    (rng.next() % SETS as u64) as u32,
                    (rng.next() % 8) as u32,
                ))
            } else {
                None
            };
            let mut lanes = [None; 3];
            for lane in lanes.iter_mut() {
                if rng.next() % 100 < 60 {
                    *lane = Some(sa(
                        (rng.next() % SETS as u64) as u32,
                        (rng.next() % 8) as u32,
                    ));
                }
            }
            let q = mem[query as usize];
            let expected = (
                if PLRU {
                    pure::plru_way::<WAYS>(q)
                } else {
                    pure::lru_way::<WAYS>(q)
                },
                q.to_u64() as u32,
            );
            let got = h.cycle(query, access, &lanes);
            assert_eq!(got, expected, "PLRU={PLRU} cycle {cyc}");
            obs.push(got);
            // Golden edge: single first, then lane fold.
            let apply = |mem: &mut Vec<Bits<32>>, msg: SetAssocAccess| {
                let s = msg.set as usize;
                mem[s] = if PLRU {
                    pure::plru_next::<WAYS>(mem[s], msg.touch_way)
                } else {
                    pure::lru_next::<WAYS>(mem[s], msg.touch_way)
                };
            };
            if let Some(msg) = access {
                apply(&mut mem, msg);
            }
            for lane in lanes.iter().flatten() {
                apply(&mut mem, *lane);
            }
        }
        obs
    }
    // Non-power-of-two sets/ways for PLRU; TrueLRU ways cap.
    let obs = run::<5, 5, true>(None, 20261223);
    assert_eq!(obs, run::<5, 5, true>(Some(42), 20261223), "sched-seed invariance");
    run::<3, 4, false>(None, 99);
    run::<4, 8, false>(None, 7);
}

// ============================ firtool SV fixtures ============================
// Captured 2026-12-22 from firtool 1.166.1 SV elaborating the
// upstream Rocket Chip sources, Verilator 5.020 C++ harness.
// Comb fixtures: next_state,replace_way per (state, touch)
// in ascending order. Reorder: enq_ready,deq_matches,deq_data.
const TOUCH_VALID: &[bool] = &[true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true];
const TOUCH_WAY: &[u32] = &[2,0,1,1,2,3,3,3,3,0,3,2,0,0,2,2,2,3,2,3,1,3,3,3,3,2,0,2,2,2,1,2,3,3,3,2,1,0,3,3,3,3,2,3,3,2,2,1,3,0,2,2,2,2,3,3,0,0,2,3,2,0,0,1,3,2,0,2,1,1,1,2,2,1,3,0,2,1,0,2];
const EXP_PLRU4: &str = "0,0;0,2;3,7;3,6;3,6;3,6;0,0;0,0;0,0;0,0;2,5;1,1;1,3;3,7;3,7;1,3;1,3;1,3;1,1;1,3;1,1;2,4;0,0;0,0;0,0;0,0;0,2;3,7;1,3;1,3;1,3;3,6;3,6;0,0;0,0;0,0;0,2;3,6;3,7;1,1;1,1;1,1;1,1;1,3;1,1;1,1;1,3;1,3;3,6;0,0;0,0;0,2;0,2;0,2;0,2;0,0;0,0;2,5;2,5;2,5;1,1;1,3;3,7;3,7;3,6;0,0;0,2;3,7;3,7;3,6;3,6;3,6;0,2;0,2;3,6;0,0;2,5;2,5;2,4;2,5";
const EXP_LRU4: &str = "3,0;3,10;3,8;3,1;3,1;3,1;2,53;2,53;2,53;2,53;2,48;2,52;1,30;1,24;1,24;1,26;1,26;1,26;1,62;1,30;1,62;0,39;0,55;0,55;0,55;0,55;0,31;1,24;1,26;1,26;1,26;3,3;3,3;0,55;0,55;0,55;0,31;0,7;3,0;2,52;2,52;2,52;2,52;1,30;1,62;1,62;1,30;1,30;0,7;0,55;0,55;0,31;0,31;0,31;0,31;0,63;0,63;1,56;1,56;1,56;1,60;1,30;1,24;1,24;3,1;2,53;0,31;1,24;1,24;3,1;3,1;3,1;3,11;3,11;3,3;0,55;2,48;2,48;2,33;2,32";
const EXP_PLRU_COMB3: &str = "3,0;2,0;0,0;0,0;3,1;2,1;1,1;1,1;3,2;2,2;0,2;0,2;3,2;2,2;1,2;1,2";
const EXP_PLRU_COMB4: &str = "5,0;4,0;2,0;0,0;5,1;4,1;3,1;1,1;7,0;6,0;2,0;0,0;7,1;6,1;3,1;1,1;5,2;4,2;2,2;0,2;5,2;4,2;3,2;1,2;7,3;6,3;2,3;0,3;7,3;6,3;3,3;1,3";
const EXP_PLRU_COMB5: &str = "13,0;12,0;10,0;8,0;0,0;0,0;0,0;0,0;13,1;12,1;11,1;9,1;1,1;1,1;1,1;1,1;15,0;14,0;10,0;8,0;2,0;2,0;2,0;2,0;15,1;14,1;11,1;9,1;3,1;3,1;3,1;3,1;13,2;12,2;10,2;8,2;4,2;4,2;4,2;4,2;13,2;12,2;11,2;9,2;5,2;5,2;5,2;5,2;15,3;14,3;10,3;8,3;6,3;6,3;6,3;6,3;15,3;14,3;11,3;9,3;7,3;7,3;7,3;7,3;13,4;12,4;10,4;8,4;0,4;0,4;0,4;0,4;13,4;12,4;11,4;9,4;1,4;1,4;1,4;1,4;15,4;14,4;10,4;8,4;2,4;2,4;2,4;2,4;15,4;14,4;11,4;9,4;3,4;3,4;3,4;3,4;13,4;12,4;10,4;8,4;4,4;4,4;4,4;4,4;13,4;12,4;11,4;9,4;5,4;5,4;5,4;5,4;15,4;14,4;10,4;8,4;6,4;6,4;6,4;6,4;15,4;14,4;11,4;9,4;7,4;7,4;7,4;7,4";
const EXP_LRU_COMB3: &str = "0,2;1,2;6,2;0,2;0,2;1,2;7,2;1,2;0,0;3,0;6,0;2,0;0,0;3,0;7,0;3,0;4,1;1,1;6,1;4,1;4,0;1,0;7,0;5,0;4,1;3,1;6,1;6,1;4,0;3,0;7,0;7,0";
const EXP_LRU_COMB4: &str = "0,3;1,3;10,3;52,3;0,3;1,3;11,3;53,3;0,3;3,3;10,3;54,3;0,3;3,3;11,3;55,3;0,0;5,0;14,0;52,0;0,0;5,0;15,0;53,0;0,0;7,0;14,0;54,0;0,0;7,0;15,0;55,0;8,3;1,3;10,3;60,3;8,3;1,3;11,3;61,3;8,3;3,3;10,3;62,3;8,3;3,3;11,3;63,3;8,0;5,0;14,0;60,0;8,0;5,0;15,0;61,0;8,0;7,0;14,0;62,0;8,0;7,0;15,0;63,0;16,0;1,0;26,0;52,0;16,0;1,0;27,0;53,0;16,0;3,0;26,0;54,0;16,0;3,0;27,0;55,0;16,0;5,0;30,0;52,0;16,0;5,0;31,0;53,0;16,0;7,0;30,0;54,0;16,0;7,0;31,0;55,0;24,1;1,1;26,1;60,1;24,0;1,0;27,0;61,0;24,1;3,1;26,1;62,1;24,0;3,0;27,0;63,0;24,1;5,1;30,1;60,1;24,0;5,0;31,0;61,0;24,1;7,1;30,1;62,1;24,0;7,0;31,0;63,0;32,2;33,2;10,2;52,2;32,2;33,2;11,2;53,2;32,0;35,0;10,0;54,0;32,0;35,0;11,0;55,0;32,2;37,2;14,2;52,2;32,2;37,2;15,2;53,2;32,0;39,0;14,0;54,0;32,0;39,0;15,0;55,0;40,0;33,0;10,0;60,0;40,0;33,0;11,0;61,0;40,0;35,0;10,0;62,0;40,0;35,0;11,0;63,0;40,0;37,0;14,0;60,0;40,0;37,0;15,0;61,0;40,0;39,0;14,0;62,0;40,0;39,0;15,0;63,0;48,2;33,2;26,2;52,2;48,2;33,2;27,2;53,2;48,0;35,0;26,0;54,0;48,0;35,0;27,0;55,0;48,2;37,2;30,2;52,2;48,2;37,2;31,2;53,2;48,0;39,0;30,0;54,0;48,0;39,0;31,0;55,0;56,1;33,1;26,1;60,1;56,0;33,0;27,0;61,0;56,1;35,1;26,1;62,1;56,0;35,0;27,0;63,0;56,1;37,1;30,1;60,1;56,0;37,0;31,0;61,0;56,1;39,1;30,1;62,1;56,0;39,0;31,0;63,0";
const ROQ_STIM: &str = "1,1,161,0,0;1,2,178,0,0;1,1,195,0,0;1,3,212,0,0;0,0,0,1,1;1,3,212,0,0;0,0,0,1,9;0,0,0,1,3;0,0,0,1,1;0,0,0,1,2;1,4,229,0,0;1,5,246,0,0;1,6,103,0,0;1,7,120,1,5;1,7,120,0,0;0,0,0,1,4;0,0,0,1,7;0,0,0,1,6;0,0,0,1,6;1,8,137,1,8;0,0,0,1,8;0,8,165,0,6;0,9,63,0,8;1,9,161,0,1;0,8,83,1,4;0,1,249,1,2;1,1,184,1,2;1,0,62,1,6;0,4,39,1,2;1,8,42,1,3;0,7,209,1,4;1,0,142,0,3;1,7,233,0,6;0,3,104,1,3;1,3,80,1,1;1,9,242,1,7;0,7,149,1,2;0,7,104,1,9;0,7,137,1,4;0,8,64,1,8;0,0,26,1,4;0,1,180,1,2;0,3,217,1,5;1,4,230,1,2;0,4,28,0,6;1,6,191,0,8;1,1,14,0,7;0,3,138,1,9;0,5,165,0,9;0,2,9,1,0;1,9,40,0,9;0,5,208,1,4;0,1,104,0,3;0,6,69,1,1;0,8,133,1,7;1,1,161,1,0;1,2,251,1,0;0,9,36,1,2;0,8,253,0,4;0,2,54,0,5;0,3,154,1,1;1,7,223,0,5;0,6,2,0,6;0,2,229,0,0;0,5,102,1,6;0,0,9,1,3;0,1,191,1,6;1,6,74,0,5;1,3,242,0,3;0,6,36,0,6;0,8,233,0,8;0,9,113,1,4;1,7,166,1,8;1,1,74,0,5;0,8,207,1,9;0,7,126,1,9;0,4,128,1,0;0,9,187,0,8;0,9,175,0,8;0,3,76,0,7;1,4,95,1,5";
const EXP_ROQ: &str = "1,0,0;1,0,0;1,0,0;0,0,0;0,1,161;1,0,0;0,0,0;1,0,0;1,1,195;1,1,178;1,0,0;1,0,0;1,0,0;0,1,246;1,0,0;0,1,229;1,1,120;1,1,103;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,1,233;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,1,14;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,1,74;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0;1,0,0";
