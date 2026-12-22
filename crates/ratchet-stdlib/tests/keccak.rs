//! Tests for `ratchet_stdlib::keccak` (Keccak-f[1600],
//! SHA3-256 / SHAKE128 sponge, `KeccakF1600CL`).
//!
//! Equivalence judge: known-answer tests. All digest
//! constants below were generated with Python `hashlib`
//! (OpenSSL) on the build host (2026-12-22) and embedded;
//! the messages are deterministic patterns reconstructed
//! in the test, so the vectors are reproducible with
//! `hashlib.sha3_256(msg).hexdigest()` /
//! `hashlib.shake_128(msg).hexdigest(n)`. The zero-state
//! permutation vector was produced by an independent
//! index-loop Python implementation of FIPS 202 whose
//! sponge output was cross-checked against `hashlib`
//! before the vector was taken. `KeccakF1600CL` is checked
//! against `pure::keccak_f1600` for exact 24-cycle latency,
//! single-cycle valid pulse, and back-to-back issue in the
//! valid cycle, on directed and deterministic
//! pseudo-random states.

use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::keccak::{
    pure, sha3_256, sha3_256_fixed, shake128, KeccakF1600CL, KeccakState,
};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn sha3_256_kat() {
    // FIPS 202 / hashlib vectors.
    assert_eq!(
        hex(&sha3_256(b"")),
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
    );
    assert_eq!(
        hex(&sha3_256(b"abc")),
        "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
    );
    assert_eq!(sha3_256_fixed(*b"abc"), sha3_256(b"abc"));
    assert_eq!(sha3_256_fixed([0u8; 0]), sha3_256(b""));
    // Padding edges at the 136-byte rate: 135 bytes (suffix
    // and top pad bit share the last byte), exactly one
    // full block, and one byte into the second block.
    let pat135: Vec<u8> = (0..135).map(|i| (i * 13 + 5) as u8).collect();
    assert_eq!(
        hex(&sha3_256(&pat135)),
        "c1c59baa2e4c2b65db8e7052e5a13da0193201fc02fe87a73d2b93171e0aa0b0"
    );
    let pat136: Vec<u8> = (0..136).map(|i| (i * 7 + 1) as u8).collect();
    assert_eq!(
        hex(&sha3_256(&pat136)),
        "f106d1024a855c6a20d300bb53ec5472a1bae126fa630fee78219b51add7d768"
    );
    let pat137: Vec<u8> = (0..137).map(|i| (i * 3 + 2) as u8).collect();
    assert_eq!(
        hex(&sha3_256(&pat137)),
        "ba064e26fb653531788bb43f957d4f64e8785a4070c81382721a396f02519fd8"
    );
    // Multi-block absorb.
    let pat200: Vec<u8> = (0..200).map(|i| i as u8).collect();
    assert_eq!(
        hex(&sha3_256(&pat200)),
        "5f728f63bf5ee48c77f453c0490398fa645b8d4c4e56be9a41cfec344d6ca899"
    );
    assert_eq!(
        hex(&sha3_256(&[0u8; 1000])),
        "b850b32190044125d409765a5dcfdb71af2b154e9ef740504d7f92428e577ef4"
    );
}

#[test]
fn shake128_kat() {
    let mut out32 = [0u8; 32];
    shake128(b"", &mut out32);
    assert_eq!(
        hex(&out32),
        "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
    );
    // 64-byte squeeze of "abc" (single squeeze block).
    let mut out64 = [0u8; 64];
    shake128(b"abc", &mut out64);
    assert_eq!(
        hex(&out64),
        "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8\
         44c50af32acd3f2cdd066568706f509bc1bdde58295dae3f891a9a0fca578378"
    );
    // Prefix property: a shorter squeeze is a prefix of a
    // longer one, including across the 168-byte squeeze
    // block boundary.
    let mut out200 = [0u8; 200];
    shake128(b"abc", &mut out200);
    assert_eq!(&out200[..64], &out64);
    let mut out201 = [0u8; 201];
    shake128(b"abc", &mut out201);
    assert_eq!(&out201[..200], &out200);
}

#[test]
fn permutation_kat() {
    // Round 0 of the zero state: theta/rho/pi/chi are all
    // zero, iota sets lane 0 to RC[0] = 1.
    let r0 = pure::keccak_round([0; 25], 0);
    assert_eq!(r0[0], 1);
    assert!(r0[1..].iter().all(|&v| v == 0));
    // Full permutation of the zero state (independent
    // Python FIPS 202 implementation, sponge cross-checked
    // against hashlib; see header).
    let z = pure::keccak_f1600([0; 25]);
    assert_eq!(
        z,
        [
            0xf1258f7940e1dde7,
            0x84d5ccf933c0478a,
            0xd598261ea65aa9ee,
            0xbd1547306f80494d,
            0x8b284e056253d057,
            0xff97a42d7f8e6fd4,
            0x90fee5a0a44647c4,
            0x8c5bda0cd6192e76,
            0xad30a6f71b19059c,
            0x30935ab7d08ffc64,
            0xeb5aa93f2317d635,
            0xa9a6e6260d712103,
            0x81a57c16dbcf555f,
            0x43b831cd0347c826,
            0x1f22f1a11a5569f,
            0x5e5635a21d9ae61,
            0x64befef28cc970f2,
            0x613670957bc46611,
            0xb87c5a554fd00ecb,
            0x8c3ee88a1ccf32c8,
            0x940c7922ae3a2614,
            0x1841f924a2c509e4,
            0x16f53526e70465c2,
            0x75f644e97f30a13b,
            0xeaf1ff7b5ceca249,
        ]
    );
    // keccak_f1600 is exactly rounds 0..24 in order, and
    // the absorb steps are XOR-then-permute.
    let mut s = [0u64; 25];
    for (i, lane) in s.iter_mut().enumerate() {
        *lane = 0x9e3779b97f4a7c15u64.wrapping_mul(i as u64 + 1);
    }
    let mut t = s;
    for round in 0..24 {
        t = pure::keccak_round(t, round);
    }
    assert_eq!(pure::keccak_f1600(s), t);
    let block17 = [0xa5a5a5a5a5a5a5a5u64; 17];
    let mut u = s;
    for i in 0..17 {
        u[i] ^= block17[i];
    }
    assert_eq!(pure::keccak_absorb17(s, block17), pure::keccak_f1600(u));
    let block21 = [0x0123456789abcdefu64; 21];
    let mut v = s;
    for i in 0..21 {
        v[i] ^= block21[i];
    }
    assert_eq!(pure::keccak_absorb21(s, block21), pure::keccak_f1600(v));
    // Round constants spot checks (FIPS 202 Table 1).
    assert_eq!(pure::keccak_rc(0), 0x0000000000000001);
    assert_eq!(pure::keccak_rc(1), 0x0000000000008082);
    assert_eq!(pure::keccak_rc(23), 0x8000000080008008);
}

// ---- KeccakF1600CL iterative component ----

struct KeccakH {
    sim: Sim,
    issue: Caller<KeccakState, ()>,
    ready: Caller<(), bool>,
    busy: Caller<(), bool>,
    valid: Caller<(), bool>,
    state_out: Caller<(), KeccakState>,
}

impl KeccakH {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(KeccakF1600CL::construct());
        let mut h = KeccakH {
            sim,
            issue: Caller::unbound(),
            ready: Caller::unbound(),
            busy: Caller::unbound(),
            valid: Caller::unbound(),
            state_out: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, KeccakF1600CL::issue_ref());
        bind(&mut h.ready, &dut, KeccakF1600CL::ready_ref());
        bind(&mut h.busy, &dut, KeccakF1600CL::busy_ref());
        bind(&mut h.valid, &dut, KeccakF1600CL::valid_ref());
        bind(&mut h.state_out, &dut, KeccakF1600CL::state_out_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.ready);
        h.sim.declare_external(&h.busy);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.state_out);
        h.sim.elaborate().expect("elaborate");
        h
    }

    /// One cycle: observe (ready, busy, valid, state_out),
    /// optionally issue `next` in the same cycle.
    fn step(&mut self, next: Option<[u64; 25]>) -> (bool, bool, bool, [u64; 25]) {
        let (issue, ready, busy, valid, state_out) = (
            &mut self.issue,
            &mut self.ready,
            &mut self.busy,
            &mut self.valid,
            &mut self.state_out,
        );
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some((
                ready.try_call(()).unwrap(),
                busy.try_call(()).unwrap(),
                valid.try_call(()).unwrap(),
                state_out.try_call(()).unwrap().lanes,
            ));
            if let Some(lanes) = next {
                assert!(
                    issue.try_call(KeccakState { lanes }).is_some(),
                    "issue not accepted"
                );
            }
        });
        obs.unwrap()
    }
}

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn state(&mut self) -> [u64; 25] {
        let mut s = [0u64; 25];
        for lane in s.iter_mut() {
            *lane = self.next();
        }
        s
    }
}

#[test]
fn keccak_cl_latency_and_back_to_back() {
    for seed in [None, Some(7), Some(99)] {
        let mut h = KeccakH::new(seed);
        let mut rng = XorShift(0x123456789abcdef);
        let mut states: Vec<[u64; 25]> = vec![[0; 25], [u64::MAX; 25]];
        for _ in 0..6 {
            states.push(rng.state());
        }
        // Issue state k in cycle 24*k (back-to-back: each
        // issue lands in the previous valid cycle); valid
        // must pulse exactly in cycle 24*(k+1) with
        // keccak_f1600(state k), and nowhere else.
        let total = 24 * states.len() + 2;
        for cycle in 0..total {
            let next = if cycle % 24 == 0 && cycle / 24 < states.len() {
                Some(states[cycle / 24])
            } else {
                None
            };
            let (ready, busy, valid, out) = h.step(next);
            if cycle > 0 && cycle % 24 == 0 && cycle / 24 <= states.len() {
                assert!(valid, "cycle {cycle}: valid low at expected pulse");
                assert_eq!(
                    out,
                    pure::keccak_f1600(states[cycle / 24 - 1]),
                    "cycle {cycle}: permuted state"
                );
                assert!(!busy, "cycle {cycle}: busy high in valid cycle");
                assert!(ready, "cycle {cycle}: not ready in valid cycle");
            } else {
                assert!(!valid, "cycle {cycle}: spurious valid");
            }
            if next.is_some() {
                assert!(ready, "cycle {cycle}: not ready at issue");
            }
            if cycle % 24 != 0 && cycle < 24 * states.len() {
                assert!(busy, "cycle {cycle}: busy low mid-permutation");
                assert!(!ready, "cycle {cycle}: ready high mid-permutation");
            }
        }
        // After the last valid pulse the result holds and
        // the component is idle.
        let (ready, busy, valid, out) = h.step(None);
        assert!(ready && !busy && !valid);
        assert_eq!(out, pure::keccak_f1600(*states.last().unwrap()));
    }
}
