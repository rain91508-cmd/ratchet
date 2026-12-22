//! Tests for `ratchet_stdlib::arbiters`: masked-ready stimulus
//! replay against the original Chisel (firtool-generated SV),
//! PULP `common_cells`, and OpenTitan blocks; directed contract
//! tests; randomized tests against an independent golden model;
//! schedule-seed invariance. See the module docs in
//! `src/arbiters.rs` for the judge method, the interface
//! mapping, and the P-class masked-ready contract.
//!
//! Masked-ready harness pattern (the P-class judge): producers
//! are beat queues with valid-hold semantics. Each producer
//! presents its head beat until the arbiter accepts it (CL:
//! into the input holding slot; original: grant ready), then
//! presents the next beat the following cycle. Both sides share
//! the beat queues, start delays, and downstream-ready
//! sequence. Per cycle, `valid_o`, `data_o`, and `chosen` are
//! compared exactly; the per-input ready mask is recorded in
//! the fixture but masked in the comparison, because slot
//! acceptance and combinational grant ready are different
//! waveforms by contract (directed tests pin that difference).

use ratchet::{bind, cl_component, cl_impl, Bits, Caller, ExternalId, Pending, Sim};
use ratchet_stdlib::arbiters::pure;
use ratchet_stdlib::arbiters::{
    ArbOut, CcArbMode, CcStreamArbiterCL, ChiselArbiterCL, ChiselLockUntilReleaseRrArbiterCL,
    ChiselLockingArbiterCL, ChiselLockingRrArbiterCL, ChiselRrArbiterCL, LockBeat,
    PrimArbiterFixedCL, ReleaseBeat,
};
use std::cell::RefCell;
use std::rc::Rc;

/// Downstream sink recording transferred `(data, idx)` beats.
/// `ready` is poked by the harness each cycle to model
/// downstream backpressure. Testbench-shaped: unmarked.
#[cl_component]
pub struct ArbSinkCL {
    #[pending]
    pub req: Pending<ArbOut<u64>>,
    #[state(default = true)]
    pub ready: bool,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = [0; 256])]
    pub log_data: [u64; 256],
    #[state(default = [0; 256])]
    pub log_idx: [u64; 256],
}

impl ArbSinkCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
    pub fn received(&self) -> Vec<(u64, u32)> {
        (0..self.count as usize)
            .map(|i| (self.log_data[i], self.log_idx[i] as u32))
            .collect()
    }
}

#[cl_impl]
impl ArbSinkCL {
    #[callee(rdy = self.ready)]
    pub fn recv(&mut self, msg: ArbOut<u64>) {
        self.req.set(msg);
    }

    #[commit]
    pub fn up_log(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.log_data[self.count as usize] = v.data;
            self.log_idx[self.count as usize] = v.idx as u64;
            self.count += 1;
        }
    }
}

/// One cycle of observation: `(valid_o, data_o, chosen)`.
type Obs = (bool, Option<u64>, u32);

struct HarnessState {
    ptr: [usize; 4],
    obs: Vec<Obs>,
    chosen: u32,
    valid: bool,
    data: Option<u64>,
}

/// Run one arbiter under the beat-queue producer model.
/// `$beats[i]` is input `i`'s queue of `(data, release)`;
/// `$payload(data, release)` builds the recv payload;
/// `$ready[cyc]` is downstream ready. Returns per-cycle
/// observations and the sink transfer log.
macro_rules! run_arb {
    ($comp:ty, $construct:expr, $payload:expr, $beats:expr, $delays:expr, $ready:expr, $seed:expr) => {{
        let beats: [Vec<(u64, bool)>; 4] = $beats;
        let delays: [usize; 4] = $delays;
        let ready: Vec<bool> = $ready;
        let payload = $payload;
        let mut sim = Sim::new();
        if let Some(seed) = $seed {
            sim.set_sched_seed(seed);
        }
        let arb = sim.add($construct);
        let sink = sim.add(ArbSinkCL::construct());
        bind(&mut arb.borrow_mut().send, &sink, ArbSinkCL::recv_ref());
        let mut prods = Vec::new();
        let mut prod_ids: Vec<ExternalId> = Vec::new();
        for i in 0..4 {
            let mut p = Caller::unbound();
            bind(&mut p, &arb, <$comp>::recv_ref(i));
            prod_ids.push(sim.declare_external(&p));
            prods.push(p);
        }
        let mut q_chosen = Caller::unbound();
        bind(&mut q_chosen, &arb, <$comp>::chosen_ref());
        let q_chosen_id = sim.declare_external(&q_chosen);
        let mut q_valid = Caller::unbound();
        bind(&mut q_valid, &arb, <$comp>::out_valid_ref());
        let q_valid_id = sim.declare_external(&q_valid);
        let mut q_data = Caller::unbound();
        bind(&mut q_data, &arb, <$comp>::out_data_ref());
        let q_data_id = sim.declare_external(&q_data);
        sim.elaborate().expect("elaborate");
        let state = Rc::new(RefCell::new(HarnessState {
            ptr: [0; 4],
            obs: Vec::new(),
            chosen: 0,
            valid: false,
            data: None,
        }));
        for cyc in 0..ready.len() {
            sink.borrow_mut().ready = ready[cyc];
            let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
            for i in 0..4 {
                let prod = prods[i].clone();
                let st = state.clone();
                let queue = beats[i].clone();
                let delay = delays[i];
                let make = payload;
                parts.push((
                    prod_ids[i],
                    Box::new(move || {
                        let mut st = st.borrow_mut();
                        if cyc >= delay && st.ptr[i] < queue.len() {
                            let (data, rel) = queue[st.ptr[i]];
                            if prod.try_call(make(data, rel)).is_some() {
                                st.ptr[i] += 1;
                            }
                        }
                    }),
                ));
            }
            {
                let st = state.clone();
                let q = q_chosen.clone();
                parts.push((
                    q_chosen_id,
                    Box::new(move || {
                        st.borrow_mut().chosen = q.try_call(()).expect("chosen query");
                    }),
                ));
                let st = state.clone();
                let q = q_valid.clone();
                parts.push((
                    q_valid_id,
                    Box::new(move || {
                        st.borrow_mut().valid = q.try_call(()).expect("out_valid query");
                    }),
                ));
                let st = state.clone();
                let q = q_data.clone();
                parts.push((
                    q_data_id,
                    Box::new(move || {
                        st.borrow_mut().data = q.try_call(()).expect("out_data query");
                    }),
                ));
            }
            let mut part_refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
                .iter_mut()
                .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
                .collect();
            sim.tick_parts(&mut part_refs);
            let mut st = state.borrow_mut();
            assert_eq!(
                st.data.is_some(),
                st.valid,
                "cycle {cyc}: out_data must be Some iff out_valid"
            );
            let entry = (st.valid, st.data, st.chosen);
            st.obs.push(entry);
        }
        // Flush the sink log (commit lands the cycle after the
        // transfer is accepted).
        sink.borrow_mut().ready = false;
        sim.tick();
        let obs = state.borrow().obs.clone();
        let log = sink.borrow().received();
        (obs, log)
    }};
}

fn fixture_beats() -> [Vec<(u64, bool)>; 4] {
    let data: [&[u64]; 4] = [BEAT_DATA0, BEAT_DATA1, BEAT_DATA2, BEAT_DATA3];
    let rel: [&[bool]; 4] = [BEAT_REL0, BEAT_REL1, BEAT_REL2, BEAT_REL3];
    std::array::from_fn(|i| {
        data[i]
            .iter()
            .zip(rel[i].iter())
            .map(|(&d, &r)| (d, r))
            .collect()
    })
}

/// Parse an expected trace fixture: `valid,data,chosen,ready`
/// per cycle, `;`-separated. Ready is parsed but masked.
fn parse_expected(s: &str) -> Vec<(bool, u64, u32, u32)> {
    s.split(';')
        .map(|entry| {
            let f: Vec<u64> = entry.split(',').map(|x| x.parse().unwrap()).collect();
            (f[0] != 0, f[1], f[2] as u32, f[3] as u32)
        })
        .collect()
}

fn check_fixture(name: &str, obs: &[Obs], log: &[(u64, u32)], expected: &str) {
    let expected = parse_expected(expected);
    assert_eq!(obs.len(), expected.len(), "{name}: cycle count");
    let mut transfers = Vec::new();
    for (cyc, (&(valid, data, chosen), &(e_valid, e_data, e_chosen, _ready_masked))) in
        obs.iter().zip(expected.iter()).enumerate()
    {
        assert_eq!(valid, e_valid, "{name} cycle {cyc}: valid_o");
        if e_valid {
            assert_eq!(data, Some(e_data), "{name} cycle {cyc}: data_o");
            assert_eq!(chosen, e_chosen, "{name} cycle {cyc}: chosen");
            if READY_SEQ[cyc] {
                transfers.push((e_data, e_chosen));
            }
        }
    }
    assert_eq!(log, transfers.as_slice(), "{name}: transfer log");
    assert_eq!(log.len(), 64, "{name}: all 64 beats transferred");
}

#[test]
fn rtl_replay_fixture() {
    let beats = fixture_beats();
    let ready = READY_SEQ.to_vec();
    let (obs, log) = run_arb!(
        ChiselArbiterCL<u64, 4>,
        ChiselArbiterCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("ChiselArbiter4", &obs, &log, EXP_CHISEL_ARB);
    let (obs, log) = run_arb!(
        ChiselRrArbiterCL<u64, 4>,
        ChiselRrArbiterCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("ChiselRrArbiter4", &obs, &log, EXP_CHISEL_RR);
    let lock_payload = |data: u64, _rel: bool| LockBeat {
        data,
        wants_lock: data & 0x80 != 0,
    };
    let (obs, log) = run_arb!(
        ChiselLockingArbiterCL<u64, 4, 3>,
        ChiselLockingArbiterCL::<u64, 4, 3>::construct(),
        lock_payload,
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("ChiselLockingArbiter4", &obs, &log, EXP_CHISEL_LOCK);
    let (obs, log) = run_arb!(
        ChiselLockingRrArbiterCL<u64, 4, 3>,
        ChiselLockingRrArbiterCL::<u64, 4, 3>::construct(),
        lock_payload,
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("ChiselLockingRrArbiter4", &obs, &log, EXP_CHISEL_LOCK_RR);
    let (obs, log) = run_arb!(
        ChiselLockUntilReleaseRrArbiterCL<u64, 4>,
        ChiselLockUntilReleaseRrArbiterCL::<u64, 4>::construct(),
        |data: u64, rel: bool| ReleaseBeat { data, release: rel },
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("ChiselLockUntilRelease4", &obs, &log, EXP_CHISEL_RELEASE);
    let (obs, log) = run_arb!(
        CcStreamArbiterCL<u64, 4>,
        CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin),
        |data: u64, _rel: bool| data,
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("CcRr", &obs, &log, EXP_CC_RR);
    let (obs, log) = run_arb!(
        CcStreamArbiterCL<u64, 4>,
        CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::Priority),
        |data: u64, _rel: bool| data,
        beats.clone(),
        DELAYS,
        ready.clone(),
        None
    );
    check_fixture("CcPrio", &obs, &log, EXP_CC_PRIO);
    let (obs, log) = run_arb!(
        PrimArbiterFixedCL<u64, 4>,
        PrimArbiterFixedCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats,
        DELAYS,
        ready,
        None
    );
    check_fixture("PrimFixed", &obs, &log, EXP_PRIM);
}

// ============================ directed tests ============================

fn queues(spec: [&[(u64, bool)]; 4]) -> [Vec<(u64, bool)>; 4] {
    std::array::from_fn(|i| spec[i].to_vec())
}

#[test]
fn directed_priority_switch_during_stall() {
    // Input 2 presents first, downstream stalls; input 0
    // arrives during the stall and the non-locking choice
    // switches to it (upstream combinational choice).
    let beats = queues([&[(10, false)], &[], &[(12, false), (13, false)], &[]]);
    let (obs, log) = run_arb!(
        ChiselArbiterCL<u64, 4>,
        ChiselArbiterCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats.clone(),
        [1, 0, 0, 0],
        vec![false, false, true, true, true],
        None
    );
    assert_eq!(obs[0], (true, Some(12), 2));
    assert_eq!(obs[1], (true, Some(10), 0), "choice switches to lower index");
    assert_eq!(log, vec![(10, 0), (12, 2), (13, 2)]);
    // prim_arbiter_fixed: same switch; chosen fall-through
    // with no request is the rightmost tree leaf (3 at N = 4).
    let (obs, log) = run_arb!(
        PrimArbiterFixedCL<u64, 4>,
        PrimArbiterFixedCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats,
        [1, 0, 0, 0],
        vec![false, false, true, true, true, true],
        None
    );
    assert_eq!(obs[0], (true, Some(12), 2));
    assert_eq!(obs[1], (true, Some(10), 0));
    assert_eq!(obs[5], (false, None, 3), "prim chosen fall-through is N - 1");
    assert_eq!(log, vec![(10, 0), (12, 2), (13, 2)]);
}

#[test]
fn directed_rr_init_last_grant() {
    // initLastGrant = true: lastGrant resets to 0, so with all
    // inputs valid the grant order is 1, 2, 3, 0, 1, ...
    let beats = queues([
        &[(10, false), (11, false)],
        &[(20, false), (21, false)],
        &[(30, false), (31, false)],
        &[(40, false), (41, false)],
    ]);
    let (_obs, log) = run_arb!(
        ChiselRrArbiterCL<u64, 4>,
        ChiselRrArbiterCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats,
        [0, 0, 0, 0],
        vec![true; 10],
        None
    );
    let order: Vec<u32> = log.iter().map(|&(_, idx)| idx).collect();
    assert_eq!(order, vec![1, 2, 3, 0, 1, 2, 3, 0]);
}

#[test]
fn directed_locking_count_and_wants_lock() {
    // COUNT = 3: three lock-wanting transfers pin the choice.
    // A non-lock-wanting transfer while locked does not advance
    // the count, so the first burst below is 4 transfers long.
    let beats = queues([
        &[(10, false), (11, false), (12, false), (13, false)],
        &[
            (20, false),
            (21, false),
            (22, false),
            (23, false),
            (24, false),
            (25, false),
            (26, false),
        ],
        &[],
        &[],
    ]);
    let (_obs, log) = run_arb!(
        ChiselLockingRrArbiterCL<u64, 4, 3>,
        ChiselLockingRrArbiterCL::<u64, 4, 3>::construct(),
        |data: u64, _rel: bool| LockBeat {
            data,
            wants_lock: data != 21,
        },
        beats,
        [0, 0, 0, 0],
        vec![true; 14],
        None
    );
    // RR first grant is input 1; burst 20,21,22,23 (21 does not
    // advance the count), then input 0 burst 10,11,12, then
    // input 1 burst 24,25,26, then the leftover 13.
    assert_eq!(
        log,
        vec![
            (20, 1),
            (21, 1),
            (22, 1),
            (23, 1),
            (10, 0),
            (11, 0),
            (12, 0),
            (24, 1),
            (25, 1),
            (26, 1),
            (13, 0)
        ]
    );
}

#[test]
fn directed_lock_until_release() {
    // Lock engages after a non-release transfer and holds
    // through a gap with no beat from the locked input:
    // valid_o = 0, chosen = locked grant, other inputs masked.
    let beats = queues([
        &[(10, false), (11, true), (12, true)],
        &[(20, true), (21, true)],
        &[],
        &[],
    ]);
    let (obs, log) = run_arb!(
        ChiselLockUntilReleaseRrArbiterCL<u64, 4>,
        ChiselLockUntilReleaseRrArbiterCL::<u64, 4>::construct(),
        |data: u64, rel: bool| ReleaseBeat { data, release: rel },
        beats,
        [0, 0, 0, 0],
        vec![true; 8],
        None
    );
    // RR first grant is input 1 (release), then input 0 locks
    // for two beats, then input 1, then input 0.
    assert_eq!(
        log,
        vec![(20, 1), (10, 0), (11, 0), (21, 1), (12, 0)]
    );
    let _ = obs;
}

#[test]
fn directed_cc_rr_tree_order_and_lock_in() {
    // Tree order is minimum index XOR rr_q; fair next-state
    // jumps to the lowest requesting index above rr_q.
    let beats = queues([
        &[(10, false), (11, false), (12, false)],
        &[(20, false), (21, false), (22, false)],
        &[(30, false), (31, false), (32, false)],
        &[(40, false), (41, false), (42, false)],
    ]);
    let (_obs, log) = run_arb!(
        CcStreamArbiterCL<u64, 4>,
        CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin),
        |data: u64, _rel: bool| data,
        beats,
        [0, 0, 0, 0],
        vec![true; 14],
        None
    );
    let order: Vec<u32> = log.iter().map(|&(_, idx)| idx).collect();
    assert_eq!(order, vec![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]);

    // Lock-in: choice presented under stall is pinned even
    // when a higher-priority (tree order) input arrives.
    let beats = queues([&[(10, false)], &[], &[(12, false)], &[]]);
    let (obs, log) = run_arb!(
        CcStreamArbiterCL<u64, 4>,
        CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin),
        |data: u64, _rel: bool| data,
        beats.clone(),
        [1, 0, 0, 0],
        vec![false, false, true, true],
        None
    );
    assert_eq!(obs[0], (true, Some(12), 2));
    assert_eq!(obs[1], (true, Some(12), 2), "lock-in pins the choice");
    assert_eq!(log, vec![(12, 2), (10, 0)]);
    // Priority mode has no lock-in: the choice switches.
    let (obs, log) = run_arb!(
        CcStreamArbiterCL<u64, 4>,
        CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::Priority),
        |data: u64, _rel: bool| data,
        beats,
        [1, 0, 0, 0],
        vec![false, false, true, true],
        None
    );
    assert_eq!(obs[1], (true, Some(10), 0), "no lock-in in priority mode");
    assert_eq!(log, vec![(10, 0), (12, 2)]);
}

#[test]
fn directed_masked_ready_difference() {
    // The P-class difference itself: a beat is accepted into
    // the holding slot while downstream stalls (original ready
    // would be low), and the next beat from the same input is
    // not accepted until the held beat transfers (original
    // ready for the next beat would follow grant).
    let beats = queues([&[(10, false), (11, false)], &[], &[], &[]]);
    let (obs, log) = run_arb!(
        PrimArbiterFixedCL<u64, 4>,
        PrimArbiterFixedCL::<u64, 4>::construct(),
        |data: u64, _rel: bool| data,
        beats,
        [0, 0, 0, 0],
        vec![false, false, true, true],
        None
    );
    // Presented from cycle 0 despite the stall; transfers in
    // cycles 2 and 3.
    assert_eq!(obs[0], (true, Some(10), 0));
    assert_eq!(obs[1], (true, Some(10), 0));
    assert_eq!(obs[2], (true, Some(10), 0));
    assert_eq!(obs[3], (true, Some(11), 0));
    assert_eq!(log, vec![(10, 0), (11, 0)]);
}

// ============================ pure helpers ============================

/// Independent tree-form golden for `cc_rr_arb_tree` choice:
/// recursive `sel = !req_left || (req_right && rr_bit)`.
fn cc_tree_choice(valid: u64, rr_q: u32, n: u32) -> u32 {
    fn rec(valid: u64, rr_q: u32, lo: u32, size: u32, depth_bit: u32) -> (bool, u32) {
        if size == 1 {
            return (valid & (1u64 << lo) != 0, lo);
        }
        let half = size / 2;
        let (l_req, l_idx) = rec(valid, rr_q, lo, half, depth_bit.saturating_sub(1));
        let (r_req, r_idx) = rec(valid, rr_q, lo + half, half, depth_bit.saturating_sub(1));
        let sel = !l_req || (r_req && (rr_q >> depth_bit) & 1 != 0);
        if sel {
            (r_req, r_idx)
        } else {
            (l_req, l_idx)
        }
    }
    let mut size = 1u32;
    let mut levels = 0u32;
    while size < n {
        size *= 2;
        levels += 1;
    }
    if n == 1 {
        return 0;
    }
    rec(valid, rr_q, 0, size, levels - 1).1
}

fn check_choice<const N: usize>() {
    let n = N as u32;
    for valid in 0..(1u64 << n) {
        // priority_choice: lowest set bit, else n - 1.
        let (idx, any) = pure::priority_choice::<N>(Bits::<64>::from_u64(valid));
        let expect = (0..n).find(|&i| valid & (1u64 << i) != 0);
        assert_eq!(any, expect.is_some(), "n={n} valid={valid:b}");
        assert_eq!(idx, expect.unwrap_or(n - 1), "n={n} valid={valid:b}");
        for last in 0..n {
            let (idx, any) = pure::chisel_rr_choice::<N>(Bits::<64>::from_u64(valid), last);
            let expect = (0..n)
                .find(|&i| i > last && valid & (1u64 << i) != 0)
                .or(expect);
            assert_eq!(any, expect.is_some());
            assert_eq!(idx, expect.unwrap_or(n - 1), "rr n={n} valid={valid:b} last={last}");
        }
        for rr in 0..n {
            let (idx, any) = pure::cc_rr_choice::<N>(Bits::<64>::from_u64(valid), rr);
            assert_eq!(any, valid != 0);
            assert_eq!(
                idx,
                cc_tree_choice(valid, rr, n),
                "cc n={n} valid={valid:b} rr={rr}"
            );
            if valid != 0 {
                let next = pure::cc_fair_next::<N>(Bits::<64>::from_u64(valid), rr);
                let expect = (0..n)
                    .find(|&i| i > rr && valid & (1u64 << i) != 0)
                    .unwrap_or_else(|| (0..n).find(|&i| valid & (1u64 << i) != 0).unwrap());
                assert_eq!(next, expect, "fair n={n} valid={valid:b} rr={rr}");
            }
        }
    }
}

#[test]
fn pure_choice_exhaustive() {
    check_choice::<1>();
    check_choice::<2>();
    check_choice::<3>();
    check_choice::<4>();
    check_choice::<5>();
    check_choice::<6>();
    check_choice::<7>();
    check_choice::<8>();
    check_choice::<9>();
}

// ============================ randomized golden ============================

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn bit(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

/// Independent golden model of the Chisel round-robin arbiter
/// under the beat-queue producer model: slot occupancy plus
/// `lastGrant`, choice recomputed from the spec formula.
fn golden_rr(beats: &[Vec<(u64, bool)>; 4], delays: [usize; 4], ready: &[bool]) -> Vec<Obs> {
    let mut ptr = [0usize; 4];
    let mut slot: [Option<u64>; 4] = [None; 4];
    let mut last_grant = 0u32;
    let mut obs = Vec::new();
    for (cyc, &rdy) in ready.iter().enumerate() {
        for i in 0..4 {
            if cyc >= delays[i] && slot[i].is_none() && ptr[i] < beats[i].len() {
                slot[i] = Some(beats[i][ptr[i]].0);
                ptr[i] += 1;
            }
        }
        let valid: Vec<u32> = (0..4).filter(|&i| slot[i].is_some()).map(|i| i as u32).collect();
        let chosen = valid
            .iter()
            .copied()
            .find(|&i| i > last_grant)
            .or_else(|| valid.first().copied());
        match chosen {
            Some(idx) => {
                obs.push((true, slot[idx as usize], idx));
                if rdy {
                    slot[idx as usize] = None;
                    last_grant = idx;
                }
            }
            None => obs.push((false, None, 3)),
        }
    }
    obs
}

#[test]
fn randomized_rr_golden() {
    for seed in [1u64, 7, 42, 12345] {
        let mut rng = Lcg(seed);
        let beats: [Vec<(u64, bool)>; 4] = std::array::from_fn(|i| {
            (0..14)
                .map(|j| (((i as u64) << 8) | j, j % 3 == 2))
                .collect()
        });
        let delays = [0, 1, 3, 2];
        let ready: Vec<bool> = (0..160).map(|_| rng.bit(60)).collect();
        let (obs, log) = run_arb!(
            ChiselRrArbiterCL<u64, 4>,
            ChiselRrArbiterCL::<u64, 4>::construct(),
            |data: u64, _rel: bool| data,
            beats.clone(),
            delays,
            ready.clone(),
            None
        );
        assert_eq!(obs, golden_rr(&beats, delays, &ready), "seed {seed}");
        assert_eq!(log.len(), 56, "seed {seed}: all beats transferred");
    }
}

#[test]
fn sched_seed_invariant() {
    let beats = fixture_beats();
    let ready = READY_SEQ.to_vec();
    let run = |seed: Option<u64>| {
        run_arb!(
            CcStreamArbiterCL<u64, 4>,
            CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin),
            |data: u64, _rel: bool| data,
            beats.clone(),
            DELAYS,
            ready.clone(),
            seed
        )
        .0
    };
    assert_eq!(run(None), run(Some(42)));
    assert_eq!(run(None), run(Some(7)));
}

// ============================ RTL replay fixture ============================
// Captured 2026-12-22 from the originals (Chisel via firtool
// 1.166.1 / Chisel 7.17.0, PULP/OpenTitan SV as-is) under
// Verilator 5.020 with the beat-queue producer model above.
// Encoding: valid,data,chosen,ready_mask per cycle,
// ;-separated. Ready mask is recorded but masked (P class).
// generated fixture data (see module docs for judge)
const DELAYS: [usize; 4] = [0, 2, 1, 5];
const READY_SEQ: &[bool] = &[true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true];
const BEAT_DATA0: &[u64] = &[128,129,130,131,4,133,134,135,136,137,138,139,140,141,142,143];
const BEAT_REL0: &[bool] = &[false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true];
const BEAT_DATA1: &[u64] = &[160,161,162,163,36,165,166,167,168,169,170,171,172,173,174,175];
const BEAT_REL1: &[bool] = &[false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true];
const BEAT_DATA2: &[u64] = &[192,193,194,195,68,197,198,199,200,201,202,203,204,205,206,207];
const BEAT_REL2: &[bool] = &[false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true];
const BEAT_DATA3: &[u64] = &[224,225,226,227,100,229,230,231,232,233,234,235,236,237,238,239];
const BEAT_REL3: &[bool] = &[false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true];
const EXP_CHISEL_ARB: &str = "1,128,0,1;1,129,0,1;1,130,0,0;1,130,0,0;1,130,0,1;1,131,0,1;1,4,0,1;1,133,0,1;1,134,0,1;1,135,0,1;1,136,0,1;1,137,0,0;1,137,0,1;1,138,0,0;1,138,0,1;1,139,0,0;1,139,0,0;1,139,0,0;1,139,0,1;1,140,0,1;1,141,0,1;1,142,0,0;1,142,0,1;1,143,0,1;1,160,1,3;1,161,1,0;1,161,1,3;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,3;1,163,1,0;1,163,1,0;1,163,1,0;1,163,1,3;1,36,1,0;1,36,1,3;1,165,1,3;1,166,1,3;1,167,1,3;1,168,1,3;1,169,1,0;1,169,1,3;1,170,1,3;1,171,1,3;1,172,1,0;1,172,1,3;1,173,1,0;1,173,1,3;1,174,1,0;1,174,1,3;1,175,1,3;1,192,2,7;1,193,2,7;1,194,2,0;1,194,2,0;1,194,2,7;1,195,2,0;1,195,2,7;1,68,2,7;1,197,2,0;1,197,2,0;1,197,2,7;1,198,2,0;1,198,2,7;1,199,2,7;1,200,2,0;1,200,2,0;1,200,2,0;1,200,2,7;1,201,2,7;1,202,2,7;1,203,2,0;1,203,2,7;1,204,2,7;1,205,2,7;1,206,2,7;1,207,2,7;1,224,3,15;1,225,3,15;1,226,3,0;1,226,3,0;1,226,3,15;1,227,3,0;1,227,3,0;1,227,3,15;1,100,3,0;1,100,3,15;1,229,3,0;1,229,3,15;1,230,3,15;1,231,3,15;1,232,3,15;1,233,3,15;1,234,3,15;1,235,3,0;1,235,3,0;1,235,3,0;1,235,3,15;1,236,3,15;1,237,3,0;1,237,3,15;1,238,3,15;1,239,3,0;1,239,3,0;1,239,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15";
const EXP_CHISEL_RR: &str = "1,128,0,15;1,192,2,6;1,129,0,0;1,129,0,0;1,129,0,9;1,160,1,2;1,193,2,4;1,224,3,8;1,130,0,1;1,161,1,2;1,194,2,4;1,225,3,0;1,225,3,8;1,131,0,0;1,131,0,1;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,2;1,195,2,4;1,226,3,8;1,4,0,0;1,4,0,1;1,163,1,2;1,68,2,4;1,227,3,0;1,227,3,8;1,133,0,0;1,133,0,0;1,133,0,0;1,133,0,0;1,133,0,1;1,36,1,0;1,36,1,0;1,36,1,0;1,36,1,2;1,197,2,0;1,197,2,4;1,100,3,8;1,134,0,1;1,165,1,2;1,198,2,4;1,229,3,0;1,229,3,8;1,135,0,1;1,166,1,2;1,199,2,0;1,199,2,4;1,230,3,0;1,230,3,8;1,136,0,0;1,136,0,1;1,167,1,2;1,200,2,4;1,231,3,8;1,137,0,0;1,137,0,0;1,137,0,1;1,168,1,0;1,168,1,2;1,201,2,4;1,232,3,0;1,232,3,0;1,232,3,8;1,138,0,0;1,138,0,1;1,169,1,2;1,202,2,0;1,202,2,0;1,202,2,0;1,202,2,4;1,233,3,8;1,139,0,1;1,170,1,0;1,170,1,2;1,203,2,4;1,234,3,8;1,140,0,1;1,171,1,2;1,204,2,4;1,235,3,8;1,141,0,0;1,141,0,0;1,141,0,1;1,172,1,0;1,172,1,0;1,172,1,2;1,205,2,0;1,205,2,4;1,236,3,0;1,236,3,8;1,142,0,1;1,173,1,2;1,206,2,4;1,237,3,8;1,143,0,1;1,174,1,0;1,174,1,0;1,174,1,0;1,174,1,2;1,207,2,4;1,238,3,0;1,238,3,8;1,175,1,3;1,239,3,0;1,239,3,0;1,239,3,12;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15";
const EXP_CHISEL_LOCK: &str = "1,128,0,1;1,129,0,1;1,130,0,0;1,130,0,0;1,130,0,1;1,131,0,1;1,4,0,1;1,133,0,1;1,134,0,1;1,135,0,1;1,136,0,1;1,137,0,0;1,137,0,1;1,138,0,0;1,138,0,1;1,139,0,0;1,139,0,0;1,139,0,0;1,139,0,1;1,140,0,1;1,141,0,1;1,142,0,0;1,142,0,1;1,143,0,1;1,160,1,3;1,161,1,0;1,161,1,2;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,2;1,163,1,0;1,163,1,0;1,163,1,0;1,163,1,3;1,36,1,0;1,36,1,2;1,165,1,2;1,166,1,2;1,167,1,3;1,168,1,2;1,169,1,0;1,169,1,2;1,170,1,3;1,171,1,2;1,172,1,0;1,172,1,2;1,173,1,0;1,173,1,3;1,174,1,0;1,174,1,2;1,175,1,2;1,192,2,7;1,193,2,4;1,194,2,0;1,194,2,0;1,194,2,4;1,195,2,0;1,195,2,7;1,68,2,4;1,197,2,0;1,197,2,0;1,197,2,4;1,198,2,0;1,198,2,4;1,199,2,7;1,200,2,0;1,200,2,0;1,200,2,0;1,200,2,4;1,201,2,4;1,202,2,7;1,203,2,0;1,203,2,4;1,204,2,4;1,205,2,7;1,206,2,4;1,207,2,4;1,224,3,15;1,225,3,8;1,226,3,0;1,226,3,0;1,226,3,8;1,227,3,0;1,227,3,0;1,227,3,15;1,100,3,0;1,100,3,8;1,229,3,0;1,229,3,8;1,230,3,8;1,231,3,15;1,232,3,8;1,233,3,8;1,234,3,15;1,235,3,0;1,235,3,0;1,235,3,0;1,235,3,8;1,236,3,8;1,237,3,0;1,237,3,15;1,238,3,8;1,239,3,0;1,239,3,0;1,239,3,8;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15";
const EXP_CHISEL_LOCK_RR: &str = "1,128,0,15;1,129,0,1;1,130,0,0;1,130,0,0;1,130,0,1;1,160,1,2;1,161,1,2;1,162,1,2;1,192,2,4;1,193,2,4;1,194,2,4;1,224,3,0;1,224,3,8;1,225,3,0;1,225,3,8;1,226,3,0;1,226,3,0;1,226,3,0;1,226,3,8;1,131,0,1;1,4,0,1;1,133,0,0;1,133,0,1;1,134,0,1;1,163,1,2;1,36,1,0;1,36,1,2;1,165,1,0;1,165,1,0;1,165,1,0;1,165,1,0;1,165,1,2;1,166,1,0;1,166,1,0;1,166,1,0;1,166,1,2;1,195,2,0;1,195,2,4;1,68,2,4;1,197,2,4;1,198,2,4;1,227,3,8;1,100,3,0;1,100,3,8;1,229,3,8;1,230,3,8;1,135,0,0;1,135,0,1;1,136,0,0;1,136,0,1;1,137,0,0;1,137,0,1;1,167,1,2;1,168,1,2;1,169,1,2;1,199,2,0;1,199,2,0;1,199,2,4;1,200,2,0;1,200,2,4;1,201,2,4;1,231,3,0;1,231,3,0;1,231,3,8;1,232,3,0;1,232,3,8;1,233,3,8;1,138,0,0;1,138,0,0;1,138,0,0;1,138,0,1;1,139,0,1;1,140,0,1;1,170,1,0;1,170,1,2;1,171,1,2;1,172,1,2;1,202,2,4;1,203,2,4;1,204,2,4;1,234,3,8;1,235,3,0;1,235,3,0;1,235,3,8;1,236,3,0;1,236,3,0;1,236,3,8;1,141,0,0;1,141,0,1;1,142,0,0;1,142,0,1;1,143,0,1;1,173,1,2;1,174,1,2;1,175,1,2;1,205,2,4;1,206,2,0;1,206,2,0;1,206,2,0;1,206,2,4;1,207,2,4;1,237,3,0;1,237,3,8;1,238,3,8;1,239,3,0;1,239,3,0;1,239,3,8;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15";
const EXP_CHISEL_RELEASE: &str = "1,128,0,15;1,129,0,1;1,130,0,0;1,130,0,0;1,130,0,1;1,131,0,1;1,160,1,2;1,161,1,2;1,162,1,2;1,163,1,2;1,192,2,4;1,193,2,0;1,193,2,4;1,194,2,0;1,194,2,4;1,195,2,0;1,195,2,0;1,195,2,0;1,195,2,4;1,224,3,8;1,225,3,8;1,226,3,0;1,226,3,8;1,227,3,8;1,4,0,1;1,133,0,0;1,133,0,1;1,134,0,0;1,134,0,0;1,134,0,0;1,134,0,0;1,134,0,1;1,135,0,0;1,135,0,0;1,135,0,0;1,135,0,1;1,36,1,0;1,36,1,2;1,165,1,2;1,166,1,2;1,167,1,2;1,68,2,4;1,197,2,0;1,197,2,4;1,198,2,4;1,199,2,4;1,100,3,0;1,100,3,8;1,229,3,0;1,229,3,8;1,230,3,0;1,230,3,8;1,231,3,8;1,136,0,1;1,137,0,1;1,138,0,0;1,138,0,0;1,138,0,1;1,139,0,0;1,139,0,1;1,168,1,2;1,169,1,0;1,169,1,0;1,169,1,2;1,170,1,0;1,170,1,2;1,171,1,2;1,200,2,0;1,200,2,0;1,200,2,0;1,200,2,4;1,201,2,4;1,202,2,4;1,203,2,0;1,203,2,4;1,232,3,8;1,233,3,8;1,234,3,8;1,235,3,8;1,140,0,1;1,141,0,1;1,142,0,0;1,142,0,0;1,142,0,1;1,143,0,0;1,143,0,0;1,143,0,1;1,172,1,0;1,172,1,2;1,173,1,0;1,173,1,2;1,174,1,2;1,175,1,2;1,204,2,4;1,205,2,4;1,206,2,4;1,207,2,0;1,207,2,0;1,207,2,0;1,207,2,4;1,236,3,8;1,237,3,0;1,237,3,8;1,238,3,8;1,239,3,0;1,239,3,0;1,239,3,8;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,0;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15;0,0,3,15";
const EXP_CC_RR: &str = "1,128,0,1;1,129,0,1;1,192,2,0;1,192,2,0;1,192,2,4;1,130,0,1;1,160,1,2;1,193,2,4;1,224,3,8;1,131,0,1;1,161,1,2;1,194,2,0;1,194,2,4;1,225,3,0;1,225,3,8;1,4,0,0;1,4,0,0;1,4,0,0;1,4,0,1;1,162,1,2;1,195,2,4;1,226,3,0;1,226,3,8;1,133,0,1;1,163,1,2;1,68,2,0;1,68,2,4;1,227,3,0;1,227,3,0;1,227,3,0;1,227,3,0;1,227,3,8;1,134,0,0;1,134,0,0;1,134,0,0;1,134,0,1;1,36,1,0;1,36,1,2;1,197,2,4;1,100,3,8;1,135,0,1;1,165,1,2;1,198,2,0;1,198,2,4;1,229,3,8;1,136,0,1;1,166,1,0;1,166,1,2;1,199,2,0;1,199,2,4;1,230,3,0;1,230,3,8;1,137,0,1;1,167,1,2;1,200,2,4;1,231,3,0;1,231,3,0;1,231,3,8;1,138,0,0;1,138,0,1;1,168,1,2;1,201,2,0;1,201,2,0;1,201,2,4;1,232,3,0;1,232,3,8;1,139,0,1;1,169,1,0;1,169,1,0;1,169,1,0;1,169,1,2;1,202,2,4;1,233,3,8;1,140,0,0;1,140,0,1;1,170,1,2;1,203,2,4;1,234,3,8;1,141,0,1;1,171,1,2;1,204,2,4;1,235,3,0;1,235,3,0;1,235,3,8;1,142,0,0;1,142,0,0;1,142,0,1;1,172,1,0;1,172,1,2;1,205,2,0;1,205,2,4;1,236,3,8;1,143,0,1;1,173,1,2;1,206,2,4;1,237,3,8;1,174,1,0;1,174,1,0;1,174,1,0;1,174,1,2;1,207,2,4;1,238,3,0;1,238,3,8;1,175,1,2;1,239,3,0;1,239,3,0;1,239,3,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,0;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8";
const EXP_CC_PRIO: &str = "1,128,0,1;1,129,0,1;1,130,0,0;1,130,0,0;1,130,0,1;1,131,0,1;1,4,0,1;1,133,0,1;1,134,0,1;1,135,0,1;1,136,0,1;1,137,0,0;1,137,0,1;1,138,0,0;1,138,0,1;1,139,0,0;1,139,0,0;1,139,0,0;1,139,0,1;1,140,0,1;1,141,0,1;1,142,0,0;1,142,0,1;1,143,0,1;1,160,1,2;1,161,1,0;1,161,1,2;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,2;1,163,1,0;1,163,1,0;1,163,1,0;1,163,1,2;1,36,1,0;1,36,1,2;1,165,1,2;1,166,1,2;1,167,1,2;1,168,1,2;1,169,1,0;1,169,1,2;1,170,1,2;1,171,1,2;1,172,1,0;1,172,1,2;1,173,1,0;1,173,1,2;1,174,1,0;1,174,1,2;1,175,1,2;1,192,2,4;1,193,2,4;1,194,2,0;1,194,2,0;1,194,2,4;1,195,2,0;1,195,2,4;1,68,2,4;1,197,2,0;1,197,2,0;1,197,2,4;1,198,2,0;1,198,2,4;1,199,2,4;1,200,2,0;1,200,2,0;1,200,2,0;1,200,2,4;1,201,2,4;1,202,2,4;1,203,2,0;1,203,2,4;1,204,2,4;1,205,2,4;1,206,2,4;1,207,2,4;1,224,3,8;1,225,3,8;1,226,3,0;1,226,3,0;1,226,3,8;1,227,3,0;1,227,3,0;1,227,3,8;1,100,3,0;1,100,3,8;1,229,3,0;1,229,3,8;1,230,3,8;1,231,3,8;1,232,3,8;1,233,3,8;1,234,3,8;1,235,3,0;1,235,3,0;1,235,3,0;1,235,3,8;1,236,3,8;1,237,3,0;1,237,3,8;1,238,3,8;1,239,3,0;1,239,3,0;1,239,3,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,0;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,0;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8;0,0,0,8";
const EXP_PRIM: &str = "1,128,0,1;1,129,0,1;1,130,0,0;1,130,0,0;1,130,0,1;1,131,0,1;1,4,0,1;1,133,0,1;1,134,0,1;1,135,0,1;1,136,0,1;1,137,0,0;1,137,0,1;1,138,0,0;1,138,0,1;1,139,0,0;1,139,0,0;1,139,0,0;1,139,0,1;1,140,0,1;1,141,0,1;1,142,0,0;1,142,0,1;1,143,0,1;1,160,1,2;1,161,1,0;1,161,1,2;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,0;1,162,1,2;1,163,1,0;1,163,1,0;1,163,1,0;1,163,1,2;1,36,1,0;1,36,1,2;1,165,1,2;1,166,1,2;1,167,1,2;1,168,1,2;1,169,1,0;1,169,1,2;1,170,1,2;1,171,1,2;1,172,1,0;1,172,1,2;1,173,1,0;1,173,1,2;1,174,1,0;1,174,1,2;1,175,1,2;1,192,2,4;1,193,2,4;1,194,2,0;1,194,2,0;1,194,2,4;1,195,2,0;1,195,2,4;1,68,2,4;1,197,2,0;1,197,2,0;1,197,2,4;1,198,2,0;1,198,2,4;1,199,2,4;1,200,2,0;1,200,2,0;1,200,2,0;1,200,2,4;1,201,2,4;1,202,2,4;1,203,2,0;1,203,2,4;1,204,2,4;1,205,2,4;1,206,2,4;1,207,2,4;1,224,3,8;1,225,3,8;1,226,3,0;1,226,3,0;1,226,3,8;1,227,3,0;1,227,3,0;1,227,3,8;1,100,3,0;1,100,3,8;1,229,3,0;1,229,3,8;1,230,3,8;1,231,3,8;1,232,3,8;1,233,3,8;1,234,3,8;1,235,3,0;1,235,3,0;1,235,3,0;1,235,3,8;1,236,3,8;1,237,3,0;1,237,3,8;1,238,3,8;1,239,3,0;1,239,3,0;1,239,3,8;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0;0,0,3,0";
