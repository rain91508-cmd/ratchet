//! Golden and replay checks for the iterative AES and SHA-2 cores.
//!
//! FIPS-197 AES-128 and SP 800-38A AES-256 vectors, plus SHA-224/256
//! FIPS 180-4 vectors, are checked against embedded known answers. Additional
//! deterministic AES blocks are compared with an independent composition of
//! the existing RISC-V AES round helpers. Deterministic SHA blocks are
//! compared with a software compression model composed from the independent
//! `crypto_rounds` SHA round/schedule helpers and FIPS constants. These tests
//! exercise the block-level control interfaces; they do not replay upstream
//! secworks RTL.

use ratchet::{bind, Caller, ExternalId, Sim};
use ratchet_stdlib::crypto_cores::{
    pure as core_pure, AesBlockRequest, AesCoreCL, Sha256Block, Sha256CoreCL,
};
use ratchet_stdlib::crypto_rounds::pure as round_pure;

struct AesHarness {
    sim: Sim,
    init: Caller<([u32; 8], bool), ()>,
    start: Caller<AesBlockRequest, ()>,
    ready: Caller<(), bool>,
    result_valid: Caller<(), bool>,
    result: Caller<(), [u32; 4]>,
    init_external: ExternalId,
    start_external: ExternalId,
}

#[derive(Clone, Copy)]
enum AesCommand {
    Init([u32; 8], bool),
    Start(AesBlockRequest),
}

#[derive(Clone, Copy)]
struct AesObs {
    ready: bool,
    result_valid: bool,
    result: [u32; 4],
}

impl AesHarness {
    fn new() -> Self {
        let mut sim = Sim::new();
        let dut = sim.add(AesCoreCL::construct());
        let mut init = Caller::unbound();
        let mut start = Caller::unbound();
        let mut ready = Caller::unbound();
        let mut result_valid = Caller::unbound();
        let mut result = Caller::unbound();
        bind(&mut init, &dut, AesCoreCL::init_key_ref());
        bind(&mut start, &dut, AesCoreCL::start_ref());
        bind(&mut ready, &dut, AesCoreCL::ready_ref());
        bind(&mut result_valid, &dut, AesCoreCL::result_valid_ref());
        bind(&mut result, &dut, AesCoreCL::result_ref());
        let init_external = sim.declare_external(&init);
        let start_external = sim.declare_external(&start);
        sim.declare_external(&ready);
        sim.declare_external(&result_valid);
        sim.declare_external(&result);
        sim.elaborate().expect("elaborate AES core");
        Self {
            sim,
            init,
            start,
            ready,
            result_valid,
            result,
            init_external,
            start_external,
        }
    }

    fn step(&mut self, command: Option<AesCommand>) -> AesObs {
        let (init, start, ready, valid, result) = (
            &mut self.init,
            &mut self.start,
            &mut self.ready,
            &mut self.result_valid,
            &mut self.result,
        );
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some(AesObs {
                ready: ready.try_call(()).unwrap(),
                result_valid: valid.try_call(()).unwrap(),
                result: result.try_call(()).unwrap(),
            });
            if let Some(command) = command {
                match command {
                    AesCommand::Init(key, keylen_256) => {
                        assert!(init.try_call((key, keylen_256)).is_some(), "AES init not accepted");
                    }
                    AesCommand::Start(request) => {
                        assert!(start.try_call(request).is_some(), "AES block not accepted");
                    }
                }
            }
        });
        obs.unwrap()
    }

    fn wait_ready(&mut self) {
        for _ in 0..40 {
            if self.step(None).ready { return; }
        }
        panic!("AES key initialization did not become ready");
    }

    fn run_block(&mut self, block: [u32; 4], encrypt: bool) -> [u32; 4] {
        let launch = self.step(Some(AesCommand::Start(AesBlockRequest { block, encrypt })));
        assert!(launch.ready, "AES not ready at launch");
        for _ in 0..140 {
            let obs = self.step(None);
            if obs.result_valid {
                assert!(obs.ready, "AES result-valid must coincide with core-ready");
                return obs.result;
            }
        }
        panic!("AES block operation timed out");
    }
}

struct ShaHarness {
    sim: Sim,
    init: Caller<(bool, Sha256Block), ()>,
    next: Caller<Sha256Block, ()>,
    ready: Caller<(), bool>,
    valid: Caller<(), bool>,
    digest: Caller<(), [u32; 8]>,
}

#[derive(Clone, Copy)]
enum ShaCommand {
    Init(bool, Sha256Block),
    Next(Sha256Block),
}

#[derive(Clone, Copy)]
struct ShaObs {
    ready: bool,
    valid: bool,
    digest: [u32; 8],
}

impl ShaHarness {
    fn new() -> Self {
        let mut sim = Sim::new();
        let dut = sim.add(Sha256CoreCL::construct());
        let mut h = Self {
            sim,
            init: Caller::unbound(),
            next: Caller::unbound(),
            ready: Caller::unbound(),
            valid: Caller::unbound(),
            digest: Caller::unbound(),
        };
        bind(&mut h.init, &dut, Sha256CoreCL::init_ref());
        bind(&mut h.next, &dut, Sha256CoreCL::next_ref());
        bind(&mut h.ready, &dut, Sha256CoreCL::ready_ref());
        bind(&mut h.valid, &dut, Sha256CoreCL::digest_valid_ref());
        bind(&mut h.digest, &dut, Sha256CoreCL::digest_ref());
        h.sim.declare_external(&h.init);
        h.sim.declare_external(&h.next);
        h.sim.declare_external(&h.ready);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.digest);
        h.sim.elaborate().expect("elaborate SHA-2 core");
        h
    }

    fn step(&mut self, command: Option<ShaCommand>) -> ShaObs {
        let (init, next, ready, valid, digest) = (
            &mut self.init,
            &mut self.next,
            &mut self.ready,
            &mut self.valid,
            &mut self.digest,
        );
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some(ShaObs {
                ready: ready.try_call(()).unwrap(),
                valid: valid.try_call(()).unwrap(),
                digest: digest.try_call(()).unwrap(),
            });
            if let Some(command) = command {
                match command {
                    ShaCommand::Init(mode, block) => {
                        assert!(init.try_call((mode, block)).is_some(), "SHA init not accepted");
                    }
                    ShaCommand::Next(block) => {
                        assert!(next.try_call(block).is_some(), "SHA next block not accepted");
                    }
                }
            }
        });
        obs.unwrap()
    }

    fn run_block(&mut self, command: ShaCommand) -> [u32; 8] {
        let launch = self.step(Some(command));
        assert!(launch.ready, "SHA block not accepted while idle");
        for _ in 0..70 {
            let obs = self.step(None);
            if obs.valid {
                assert!(obs.ready, "SHA digest-valid must coincide with idle");
                return obs.digest;
            }
        }
        panic!("SHA block operation timed out");
    }
}

fn bytes_to_words<const N: usize, const W: usize>(bytes: [u8; N]) -> [u32; W] {
    assert_eq!(N, W * 4);
    core::array::from_fn(|i| u32::from_be_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap()))
}

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_be_bytes()).collect()
}

fn aes128_keys(key: [u8; 16]) -> [(u64, u64); 11] {
    let mut rk = [(0u64, 0u64); 11];
    rk[0] = (
        u64::from_le_bytes(key[0..8].try_into().unwrap()),
        u64::from_le_bytes(key[8..16].try_into().unwrap()),
    );
    for round in 0..10 {
        let (k0, k1) = rk[round];
        let step = round_pure::aes64ks1i(k1, round as u32);
        let nk0 = round_pure::aes64ks2(step, k0);
        let nk1 = round_pure::aes64ks2(nk0, k1);
        rk[round + 1] = (nk0, nk1);
    }
    rk
}

fn aes128_golden(block: [u8; 16], keys: &[(u64, u64); 11], encrypt: bool) -> [u8; 16] {
    let (mut s0, mut s1) = (
        u64::from_le_bytes(block[0..8].try_into().unwrap()),
        u64::from_le_bytes(block[8..16].try_into().unwrap()),
    );
    if encrypt {
        s0 ^= keys[0].0;
        s1 ^= keys[0].1;
        for round in 1..10 {
            (s0, s1) = (
                round_pure::aes64esm(s0, s1) ^ keys[round].0,
                round_pure::aes64esm(s1, s0) ^ keys[round].1,
            );
        }
        (s0, s1) = (
            round_pure::aes64es(s0, s1) ^ keys[10].0,
            round_pure::aes64es(s1, s0) ^ keys[10].1,
        );
    } else {
        s0 ^= keys[10].0;
        s1 ^= keys[10].1;
        for round in (1..10).rev() {
            (s0, s1) = (
                round_pure::aes64dsm(s0, s1) ^ round_pure::aes64im(keys[round].0),
                round_pure::aes64dsm(s1, s0) ^ round_pure::aes64im(keys[round].1),
            );
        }
        (s0, s1) = (
            round_pure::aes64ds(s0, s1) ^ keys[0].0,
            round_pure::aes64ds(s1, s0) ^ keys[0].1,
        );
    }
    let mut out = [0u8; 16];
    out[..8].copy_from_slice(&s0.to_le_bytes());
    out[8..].copy_from_slice(&s1.to_le_bytes());
    out
}

fn aes_words(bytes: [u8; 16]) -> [u32; 4] { bytes_to_words(bytes) }

fn aes_key_128_words() -> [u32; 8] {
    [0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f, 0, 0, 0, 0]
}

fn sha256_compress_golden(block: [u32; 16], iv: [u32; 8]) -> [u32; 8] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut schedule = [0u32; 64];
    schedule[..16].copy_from_slice(&block);
    for t in 16..64 {
        schedule[t] = round_pure::sha256_schedule_word(
            schedule[t - 16], schedule[t - 15], schedule[t - 7], schedule[t - 2],
        );
    }
    let mut state = iv;
    for t in 0..64 {
        state = round_pure::sha256_round(state, K[t], schedule[t]);
    }
    core::array::from_fn(|i| iv[i].wrapping_add(state[i]))
}

#[test]
fn aes128_fips_kat_decrypt_and_deterministic_random_blocks() {
    for x in 0..=255u8 {
        assert_eq!(core_pure::aes_inv_sbox_byte(core_pure::aes_sbox_byte(x)), x);
        assert_eq!(core_pure::aes_sbox_byte(core_pure::aes_inv_sbox_byte(x)), x);
    }
    let key_bytes = core::array::from_fn(|i| i as u8);
    let golden_keys = aes128_keys(key_bytes);
    let key_words = aes_key_128_words();
    let mut h = AesHarness::new();
    assert!(h.step(Some(AesCommand::Init(key_words, false))).ready);
    h.wait_ready();

    let plaintext = [
        0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
        0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
    ];
    let expected = [
        0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30,
        0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a,
    ];
    let ciphertext = h.run_block(aes_words(plaintext), true);
    assert_eq!(words_to_bytes(&ciphertext), expected);
    assert_eq!(
        words_to_bytes(&h.run_block(aes_words(expected), false)),
        plaintext,
        "AES-128 decrypt"
    );
    let schedule0 = core_pure::aes_keygen_round([0; 60], key_words, 0, false);
    let schedule1 = core_pure::aes_keygen_round(schedule0, key_words, 1, false);
    assert_eq!(
        schedule1[4..8],
        [0xd6aa74fd, 0xd2af72fa, 0xdaa678f1, 0xd6ab76fe]
    );

    let mut rng = XorShift(0x5641_4e54_4544_5041);
    for sample in 0..8 {
        let input = core::array::from_fn(|_| rng.next() as u8);
        let golden = aes128_golden(input, &golden_keys, true);
        let out = h.run_block(aes_words(input), true);
        assert_eq!(words_to_bytes(&out), golden, "AES-128 random encrypt {sample}");
        let back = h.run_block(aes_words(golden), false);
        assert_eq!(words_to_bytes(&back), input, "AES-128 random decrypt {sample}");
    }
}

#[test]
fn aes256_sp800_38a_encrypt_and_decrypt() {
    let key = [
        0x603deb10, 0x15ca71be, 0x2b73aef0, 0x857d7781,
        0x1f352c07, 0x3b6108d7, 0x2d9810a3, 0x0914dff4,
    ];
    let plaintext = [0x6bc1bee2, 0x2e409f96, 0xe93d7e11, 0x7393172a];
    let expected = [0xf3eed1bd, 0xb5d2a03c, 0x064b5a7e, 0x3db181f8];
    let mut h = AesHarness::new();
    assert!(h.step(Some(AesCommand::Init(key, true))).ready);
    h.wait_ready();
    assert_eq!(h.run_block(plaintext, true), expected);
    assert_eq!(h.run_block(expected, false), plaintext);
}

#[test]
fn aes_same_cycle_init_rejects_start_then_passes_known_answer() {
    let key = aes_key_128_words();
    let plaintext = [
        0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee,
        0xff,
    ];
    let ciphertext = [
        0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5,
        0x5a,
    ];
    let request = AesBlockRequest {
        block: aes_words(plaintext),
        encrypt: true,
    };
    let mut h = AesHarness::new();
    let (mut init_accepted, mut start_ready, mut start_accepted) = (false, true, false);
    let init_id = h.init_external;
    let start_id = h.start_external;
    let (sim, init, start) = (&mut h.sim, &mut h.init, &mut h.start);
    let mut init_call = || {
        init_accepted = init.try_call((key, false)).is_some();
    };
    let mut start_call = || {
        start_ready = start.rdy();
        start_accepted = start.try_call(request).is_some();
    };
    // Reverse the supplied part order: the derived schedule must still run
    // init_key before start, so the test is independent of caller-list order.
    let mut parts: [(ExternalId, &mut dyn FnMut()); 2] =
        [(start_id, &mut start_call), (init_id, &mut init_call)];
    sim.tick_parts(&mut parts);
    assert!(
        init_accepted,
        "same-cycle key initialization must be accepted"
    );
    assert!(
        !start_ready,
        "start must be backpressured by same-cycle init"
    );
    assert!(!start_accepted, "same-cycle start must not be accepted");

    h.wait_ready();
    assert_eq!(
        h.run_block(aes_words(plaintext), true),
        aes_words(ciphertext)
    );
}

#[test]
fn sha256_abc_two_block_chain_and_random_compression_goldens() {
    let mut h = ShaHarness::new();
    let mut abc = [0u8; 64];
    abc[..3].copy_from_slice(b"abc");
    abc[3] = 0x80;
    abc[63] = 24;
    let block = Sha256Block { words: bytes_to_words(abc) };
    let digest = h.run_block(ShaCommand::Init(true, block));
    assert_eq!(
        words_to_bytes(&digest),
        [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
            0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
            0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
            0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
        ]
    );

    // The 56-byte message 00..37 requires two padded blocks. The second
    // block contributes the 448-bit length and tests iterative chaining.
    let mut first = [0u8; 64];
    for (i, byte) in first[..56].iter_mut().enumerate() { *byte = i as u8; }
    first[56] = 0x80;
    let mut second = [0u8; 64];
    second[56..].copy_from_slice(&[0, 0, 0, 0, 0, 0, 1, 0xc0]);
    let first_out = h.run_block(ShaCommand::Init(
        true,
        Sha256Block { words: bytes_to_words(first) },
    ));
    assert!(h.step(None).ready, "SHA core should be idle after first block");
    let chained = h.run_block(ShaCommand::Next(Sha256Block { words: bytes_to_words(second) }));
    assert_ne!(first_out, chained);
    assert_eq!(
        words_to_bytes(&chained),
        [
            0xda, 0x2a, 0xe4, 0xd6, 0xb3, 0x67, 0x48, 0xf2,
            0xa3, 0x18, 0xf2, 0x3e, 0x7a, 0xb1, 0xdf, 0xdf,
            0x45, 0xac, 0xdc, 0x9d, 0x04, 0x9b, 0xd8, 0x0e,
            0x59, 0xde, 0x82, 0xa6, 0x08, 0x95, 0xf5, 0x62,
        ]
    );

    // SHA-224 mode exposes all eight state words; the standardized digest is
    // the first seven words (224 bits).
    let sha224 = h.run_block(ShaCommand::Init(
        false,
        Sha256Block { words: bytes_to_words(abc) },
    ));
    assert_eq!(
        words_to_bytes(&sha224[..7]),
        [
            0x23, 0x09, 0x7d, 0x22, 0x34, 0x05, 0xd8, 0x22,
            0x86, 0x42, 0xa4, 0x77, 0xbd, 0xa2, 0x55, 0xb3,
            0x2a, 0xad, 0xbc, 0xe4, 0xbd, 0xa0, 0xb3, 0xf7,
            0xe3, 0x6c, 0x9d, 0xa7,
        ]
    );

    const SHA256_IV: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut rng = XorShift(0x5348_4132_3536_4752);
    for sample in 0..6 {
        let words = core::array::from_fn(|_| rng.next() as u32);
        let expected = sha256_compress_golden(words, SHA256_IV);
        let got = h.run_block(ShaCommand::Init(true, Sha256Block { words }));
        assert_eq!(got, expected, "SHA-256 random compression block {sample}");
    }
}

#[test]
fn sha256_cycle_latency_and_sticky_valid() {
    let mut h = ShaHarness::new();
    let block = Sha256Block { words: [0; 16] };
    let launch = h.step(Some(ShaCommand::Init(true, block)));
    assert!(launch.ready);
    for cycle in 0..70 {
        let obs = h.step(None);
        if obs.valid {
            assert!(obs.ready);
            assert_eq!(cycle, 65, "one init cycle, 64 rounds, and digest update");
            assert!(h.step(None).valid, "digest_valid is held until next block");
            return;
        }
        assert!(!obs.ready, "SHA ready must stay low while rounds are active");
    }
    panic!("SHA valid was not asserted");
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
}
