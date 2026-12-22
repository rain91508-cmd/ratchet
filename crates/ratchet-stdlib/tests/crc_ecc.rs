//! Item 6 CRC/ECC tests: reveng check values, independent bit-serial
//! CRC golden on seeded-random data, processor component timing /
//! start / residue behavior, original-SV ECC vectors (see crc_ecc.rs
//! header for judges), exhaustive small-width error injection.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::crc_ecc::pure::{crc_next_raw, crc_output, ecc_decode, ecc_encode};
use ratchet_stdlib::crc_ecc::{
    ecc_codeword_width, ecc_parity_width, Algorithm, Crc16CcittFalseCL, Crc16X25CL, Crc16XmodemCL,
    Crc32Bzip2CL, Crc32IsoHdlcCL, CrcInputs, EccEncoded, CRC16_CCITT_FALSE, CRC16_X25,
    CRC16_XMODEM, CRC32_BZIP2, CRC32_ISO_HDLC,
};

const CATALOG: &[Algorithm] = &[
    CRC32_ISO_HDLC,
    CRC32_BZIP2,
    CRC16_X25,
    CRC16_XMODEM,
    CRC16_CCITT_FALSE,
];

fn reflect(word: u32, width: u32) -> u32 {
    let mut out = 0u32;
    for i in 0..width {
        if (word >> i) & 1 == 1 {
            out |= 1 << (width - 1 - i);
        }
    }
    out
}

/// Independent golden: classic byte-at-a-time MSB-first form
/// (xor byte into the top of the register, 8 shift steps), written
/// from the Williams parameter definitions — a different code path
/// from the helper's widened alignment transcription.
fn golden_crc(algo: &Algorithm, data: &[u8]) -> u32 {
    let w = algo.crc_width;
    let mask = if w == 32 { u32::MAX } else { (1u32 << w) - 1 };
    let mut crc = algo.initial_crc & mask;
    for &byte in data {
        let byte = if algo.reflect_input {
            reflect(byte as u32, 8)
        } else {
            byte as u32
        };
        crc ^= byte << (w - 8);
        for _ in 0..8 {
            crc = if crc & (1u32 << (w - 1)) != 0 {
                ((crc << 1) & mask) ^ algo.polynomial
            } else {
                (crc << 1) & mask
            };
        }
    }
    let oriented = if algo.reflect_output {
        reflect(crc, w)
    } else {
        crc
    };
    oriented ^ algo.xor_output
}

fn helper_crc(algo: &Algorithm, data: &[u8]) -> u32 {
    let mut raw = algo.initial_crc;
    for &byte in data {
        raw = crc_next_raw(
            raw,
            byte,
            algo.crc_width,
            algo.polynomial,
            algo.reflect_input,
        );
    }
    crc_output(raw, algo.crc_width, algo.reflect_output, algo.xor_output)
}

#[test]
fn crc_catalog_check_values() {
    for algo in CATALOG {
        assert_eq!(helper_crc(algo, b"123456789"), algo.check, "{algo:?}");
        assert_eq!(
            golden_crc(algo, b"123456789"),
            algo.check,
            "golden {algo:?}"
        );
        // Empty message: init reflected/xored per parameters.
        assert_eq!(helper_crc(algo, b""), golden_crc(algo, b""), "{algo:?}");
    }
}

#[test]
fn crc_randomized_vs_golden() {
    let mut s = 0x1234_5678_9abc_def1u64;
    let mut rnd = move || {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        s.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    for algo in CATALOG {
        for case in 0..60 {
            let len = (rnd() % 65) as usize;
            let data: Vec<u8> = (0..len).map(|_| rnd() as u8).collect();
            assert_eq!(
                helper_crc(algo, &data),
                golden_crc(algo, &data),
                "{algo:?} case {case} len {len}"
            );
        }
    }
}

/// Drive a processor component: start+valid on first byte (Amaranth
/// testbench form), then valid per byte; returns final crc output and
/// match_detected, sampled in a following hold cycle.
fn run_processor<const W: usize>(
    bytes: &[u8],
    make: impl Fn() -> (
        Sim,
        Caller<CrcInputs, ()>,
        Caller<(), Bits<W>>,
        Caller<(), bool>,
    ),
) -> (u32, bool) {
    let (mut sim, step, crc, matched) = make();
    for (i, &b) in bytes.iter().enumerate() {
        sim.tick_with(|| {
            assert!(step
                .try_call(CrcInputs {
                    start: i == 0,
                    valid: true,
                    data: b,
                })
                .is_some());
        });
    }
    let mut out = (0u32, false);
    sim.tick_with(|| {
        out = (
            crc.try_call(()).unwrap().to_u64() as u32,
            matched.try_call(()).unwrap(),
        );
    });
    out
}

macro_rules! processor_harness {
    ($ty:ty) => {{
        let mut sim = Sim::new();
        let c = sim.add(<$ty>::construct());
        let mut step = Caller::unbound();
        let mut crc = Caller::unbound();
        let mut matched = Caller::unbound();
        bind(&mut step, &c, <$ty>::step_ref());
        bind(&mut crc, &c, <$ty>::crc_ref());
        bind(&mut matched, &c, <$ty>::match_detected_ref());
        sim.declare_external(&step);
        sim.declare_external(&crc);
        sim.declare_external(&matched);
        sim.elaborate().expect("elaborate");
        (sim, step, crc, matched)
    }};
}

#[test]
fn crc_processor_components_check_and_residue() {
    // Check value over "123456789", then residue: appending the CRC
    // (little-endian for reflected algorithms, big-endian otherwise)
    // must assert match_detected.
    let (crc, _) = run_processor(b"123456789", || processor_harness!(Crc32IsoHdlcCL));
    assert_eq!(crc, CRC32_ISO_HDLC.check);
    let mut codeword = b"123456789".to_vec();
    codeword.extend_from_slice(&CRC32_ISO_HDLC.check.to_le_bytes());
    let (_, matched) = run_processor(&codeword, || processor_harness!(Crc32IsoHdlcCL));
    assert!(matched, "CRC32 residue");

    let (crc, _) = run_processor(b"123456789", || processor_harness!(Crc32Bzip2CL));
    assert_eq!(crc, CRC32_BZIP2.check);
    let mut codeword = b"123456789".to_vec();
    codeword.extend_from_slice(&CRC32_BZIP2.check.to_be_bytes());
    let (_, matched) = run_processor(&codeword, || processor_harness!(Crc32Bzip2CL));
    assert!(matched, "BZIP2 residue");

    let (crc, _) = run_processor(b"123456789", || processor_harness!(Crc16X25CL));
    assert_eq!(crc, CRC16_X25.check);
    let mut codeword = b"123456789".to_vec();
    codeword.extend_from_slice(&(CRC16_X25.check as u16).to_le_bytes());
    let (_, matched) = run_processor(&codeword, || processor_harness!(Crc16X25CL));
    assert!(matched, "X25 residue");

    let (crc, _) = run_processor(b"123456789", || processor_harness!(Crc16XmodemCL));
    assert_eq!(crc, CRC16_XMODEM.check);
    let mut codeword = b"123456789".to_vec();
    codeword.extend_from_slice(&(CRC16_XMODEM.check as u16).to_be_bytes());
    let (crc, matched) = run_processor(&codeword, || processor_harness!(Crc16XmodemCL));
    assert!(matched && crc == 0, "XMODEM residue is zero");

    let (crc, _) = run_processor(b"123456789", || processor_harness!(Crc16CcittFalseCL));
    assert_eq!(crc, CRC16_CCITT_FALSE.check);
}

#[test]
fn crc_processor_start_valid_timing() {
    // Registered output: crc query in the step cycle is the old
    // value; start alone re-initialises; valid low holds; start+valid
    // restarts with the current word (discarding prior state).
    let (mut sim, step, crc, _matched) = processor_harness!(Crc16XmodemCL);
    let mut seen = Vec::new();
    let script = [
        CrcInputs {
            start: false,
            valid: true,
            data: b'1',
        },
        CrcInputs {
            start: false,
            valid: true,
            data: b'2',
        },
        CrcInputs {
            start: false,
            valid: false,
            data: 0xaa,
        }, // hold
        CrcInputs {
            start: true,
            valid: false,
            data: 0x55,
        }, // re-init
        CrcInputs {
            start: false,
            valid: true,
            data: b'1',
        },
        CrcInputs {
            start: true,
            valid: true,
            data: b'1',
        }, // restart with '1'
    ];
    for inp in script {
        let mut before = 0;
        sim.tick_with(|| {
            before = crc.try_call(()).unwrap().to_u64() as u32;
            assert!(step.try_call(inp).is_some());
        });
        seen.push(before);
    }
    let mut last = 0;
    sim.tick_with(|| last = crc.try_call(()).unwrap().to_u64() as u32);
    let one = helper_crc(&CRC16_XMODEM, b"1");
    let two = helper_crc(&CRC16_XMODEM, b"12");
    assert_eq!(seen, vec![0, one, two, two, 0, one]);
    assert_eq!(last, one, "start+valid restarts from init with data");
}

#[test]
fn ecc_width_derivation() {
    // cc_pkg formula values, incl. parity-width transition points.
    for (dw, pw) in [
        (1, 2),
        (4, 3),
        (8, 4),
        (11, 4),
        (12, 5),
        (16, 5),
        (32, 6),
        (57, 6),
        (58, 7),
        (64, 7),
        (120, 7),
        (121, 8),
    ] {
        assert_eq!(ecc_parity_width(dw), pw, "dw {dw}");
        assert_eq!(ecc_codeword_width(dw), dw + pw);
    }
}

#[test]
fn ecc_sv_vectors_dw8() {
    for (data, &(parity, code_word)) in ECC_ENC8.iter().enumerate() {
        let enc = ecc_encode::<8, 4, 12>(Bits::<8>::from_u64(data as u64));
        assert_eq!(enc.parity, parity != 0, "enc data {data}");
        assert_eq!(enc.code_word.to_u64(), code_word as u64, "enc data {data}");
    }
    for case in ECC_DEC8 {
        let [data, i, j, out, syndrome, single, parity_err, double] = *case;
        let enc = ecc_encode::<8, 4, 12>(Bits::<8>::from_u64(data as u64));
        let mut flat = ((enc.parity as u32) << 12) | enc.code_word.to_u64() as u32;
        if !(i == 0 && j == 0) {
            flat ^= (1u32 << i) | (1u32 << j);
        }
        let dec = ecc_decode::<8, 4, 12>(EccEncoded {
            parity: flat >> 12 != 0,
            code_word: Bits::<12>::from_u64((flat & 0xfff) as u64),
        });
        assert_eq!(dec.data.to_u64(), out as u64, "dec {case:?}");
        assert_eq!(dec.syndrome.to_u64(), syndrome as u64, "dec {case:?}");
        assert_eq!(dec.single_error, single != 0, "dec {case:?}");
        assert_eq!(dec.parity_error, parity_err != 0, "dec {case:?}");
        assert_eq!(dec.double_error, double != 0, "dec {case:?}");
    }
}

#[test]
fn ecc_sv_vectors_dw64() {
    // Verilator vectors for data 0x0123456789ABCDEF (see header):
    // encode parity/codeword, single flips at flat bits 0, 1, 70 and
    // the parity bit 71; all-ones encode.
    let data = Bits::<64>::from_u64(0x0123_4567_89ab_cdef);
    let enc = ecc_encode::<64, 7, 71>(data);
    assert!(enc.parity);
    assert_eq!(enc.code_word.to_u128(), 5_247_073_868_957_998_844u128);
    for (flip, syndrome, single, parity_err) in [
        (0usize, 1u64, true, false),
        (1, 2, true, false),
        (70, 71, true, false),
        (71, 0, false, true),
    ] {
        let mut flat = (enc.parity as u128) << 71 | enc.code_word.to_u128();
        flat ^= 1u128 << flip;
        let dec = ecc_decode::<64, 7, 71>(EccEncoded {
            parity: flat >> 71 != 0,
            code_word: Bits::<71>::from_u128(flat & ((1u128 << 71) - 1)),
        });
        assert_eq!(dec.data, data, "flip {flip}");
        assert_eq!(dec.syndrome.to_u64(), syndrome, "flip {flip}");
        assert_eq!(dec.single_error, single, "flip {flip}");
        assert_eq!(dec.parity_error, parity_err, "flip {flip}");
        assert!(!dec.double_error, "flip {flip}");
    }
    let enc0 = ecc_encode::<64, 7, 71>(Bits::<64>::ZERO);
    assert!(!enc0.parity && enc0.code_word.is_zero());
    let encf = ecc_encode::<64, 7, 71>(Bits::<64>::ONES);
    assert!(encf.parity);
    assert_eq!(encf.code_word.to_u128(), 2_361_183_241_434_822_606_847u128);
}

#[test]
fn ecc_exhaustive_single_double_dw4() {
    // DW=4, PW=3, CW=7: every data word, every 1-bit and 2-bit flip
    // of the 8-bit encoded word. Single: corrected + right flag.
    // Double: double_error only (data may be miscorrected per SV).
    for data in 0..16u64 {
        let enc = ecc_encode::<4, 3, 7>(Bits::<4>::from_u64(data));
        let flat0 = ((enc.parity as u32) << 7) | enc.code_word.to_u64() as u32;
        let dec = |flat: u32| {
            ecc_decode::<4, 3, 7>(EccEncoded {
                parity: flat >> 7 != 0,
                code_word: Bits::<7>::from_u64((flat & 0x7f) as u64),
            })
        };
        let clean = dec(flat0);
        assert_eq!(clean.data.to_u64(), data);
        assert!(!clean.single_error && !clean.parity_error && !clean.double_error);
        for i in 0..8 {
            let d = dec(flat0 ^ (1 << i));
            assert_eq!(d.data.to_u64(), data, "data {data} flip {i}");
            assert!(!d.double_error, "data {data} flip {i}");
            if i == 7 {
                assert!(d.parity_error && !d.single_error);
            } else {
                assert!(d.single_error && !d.parity_error);
                assert_eq!(d.syndrome.to_u64(), (i + 1) as u64);
            }
            for j in (i + 1)..8 {
                let d = dec(flat0 ^ (1 << i) ^ (1 << j));
                assert!(d.double_error, "data {data} flips {i},{j}");
                assert!(!d.single_error && !d.parity_error);
            }
        }
    }
}

#[test]
fn ecc_randomized_roundtrip_and_correction() {
    let mut s = 0xdead_beef_cafe_f00du64;
    let mut rnd = move || {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        s.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    // DW=32 (PW=6, CW=38) and DW=64 (PW=7, CW=71) via u128 flats.
    for _ in 0..500 {
        let data = rnd() as u32;
        let enc = ecc_encode::<32, 6, 38>(Bits::<32>::from_u64(data as u64));
        let flat0 = ((enc.parity as u128) << 38) | enc.code_word.to_u128();
        let flip = (rnd() % 39) as usize;
        let flat = flat0 ^ (1u128 << flip);
        let dec = ecc_decode::<32, 6, 38>(EccEncoded {
            parity: flat >> 38 != 0,
            code_word: Bits::<38>::from_u128(flat & ((1u128 << 38) - 1)),
        });
        assert_eq!(dec.data.to_u64(), data as u64, "dw32 flip {flip}");
        assert!(!dec.double_error);
        let data = rnd();
        let enc = ecc_encode::<64, 7, 71>(Bits::<64>::from_u64(data));
        let flat0 = ((enc.parity as u128) << 71) | enc.code_word.to_u128();
        let flip = (rnd() % 72) as usize;
        let flat = flat0 ^ (1u128 << flip);
        let dec = ecc_decode::<64, 7, 71>(EccEncoded {
            parity: flat >> 71 != 0,
            code_word: Bits::<71>::from_u128(flat & ((1u128 << 71) - 1)),
        });
        assert_eq!(dec.data.to_u64(), data, "dw64 flip {flip}");
        assert!(!dec.double_error);
    }
}
// ENC8: (parity, code_word) for data 0..=255
const ECC_ENC8: &[(u8, u16)] = &[
    (0, 0),
    (1, 7),
    (1, 25),
    (0, 30),
    (1, 42),
    (0, 45),
    (0, 51),
    (1, 52),
    (0, 75),
    (1, 76),
    (1, 82),
    (0, 85),
    (1, 97),
    (0, 102),
    (0, 120),
    (1, 127),
    (1, 385),
    (0, 390),
    (0, 408),
    (1, 415),
    (0, 427),
    (1, 428),
    (1, 434),
    (0, 437),
    (1, 458),
    (0, 461),
    (0, 467),
    (1, 468),
    (0, 480),
    (1, 487),
    (1, 505),
    (0, 510),
    (1, 642),
    (0, 645),
    (0, 667),
    (1, 668),
    (0, 680),
    (1, 687),
    (1, 689),
    (0, 694),
    (1, 713),
    (0, 718),
    (0, 720),
    (1, 727),
    (0, 739),
    (1, 740),
    (1, 762),
    (0, 765),
    (0, 771),
    (1, 772),
    (1, 794),
    (0, 797),
    (1, 809),
    (0, 814),
    (0, 816),
    (1, 823),
    (0, 840),
    (1, 847),
    (1, 849),
    (0, 854),
    (1, 866),
    (0, 869),
    (0, 891),
    (1, 892),
    (0, 1155),
    (1, 1156),
    (1, 1178),
    (0, 1181),
    (1, 1193),
    (0, 1198),
    (0, 1200),
    (1, 1207),
    (0, 1224),
    (1, 1231),
    (1, 1233),
    (0, 1238),
    (1, 1250),
    (0, 1253),
    (0, 1275),
    (1, 1276),
    (1, 1282),
    (0, 1285),
    (0, 1307),
    (1, 1308),
    (0, 1320),
    (1, 1327),
    (1, 1329),
    (0, 1334),
    (1, 1353),
    (0, 1358),
    (0, 1360),
    (1, 1367),
    (0, 1379),
    (1, 1380),
    (1, 1402),
    (0, 1405),
    (1, 1537),
    (0, 1542),
    (0, 1560),
    (1, 1567),
    (0, 1579),
    (1, 1580),
    (1, 1586),
    (0, 1589),
    (1, 1610),
    (0, 1613),
    (0, 1619),
    (1, 1620),
    (0, 1632),
    (1, 1639),
    (1, 1657),
    (0, 1662),
    (0, 1920),
    (1, 1927),
    (1, 1945),
    (0, 1950),
    (1, 1962),
    (0, 1965),
    (0, 1971),
    (1, 1972),
    (0, 1995),
    (1, 1996),
    (1, 2002),
    (0, 2005),
    (1, 2017),
    (0, 2022),
    (0, 2040),
    (1, 2047),
    (1, 2184),
    (0, 2191),
    (0, 2193),
    (1, 2198),
    (0, 2210),
    (1, 2213),
    (1, 2235),
    (0, 2236),
    (1, 2243),
    (0, 2244),
    (0, 2266),
    (1, 2269),
    (0, 2281),
    (1, 2286),
    (1, 2288),
    (0, 2295),
    (0, 2313),
    (1, 2318),
    (1, 2320),
    (0, 2327),
    (1, 2339),
    (0, 2340),
    (0, 2362),
    (1, 2365),
    (0, 2370),
    (1, 2373),
    (1, 2395),
    (0, 2396),
    (1, 2408),
    (0, 2415),
    (0, 2417),
    (1, 2422),
    (0, 2570),
    (1, 2573),
    (1, 2579),
    (0, 2580),
    (1, 2592),
    (0, 2599),
    (0, 2617),
    (1, 2622),
    (0, 2625),
    (1, 2630),
    (1, 2648),
    (0, 2655),
    (1, 2667),
    (0, 2668),
    (0, 2674),
    (1, 2677),
    (1, 2955),
    (0, 2956),
    (0, 2962),
    (1, 2965),
    (0, 2977),
    (1, 2982),
    (1, 3000),
    (0, 3007),
    (1, 3008),
    (0, 3015),
    (0, 3033),
    (1, 3038),
    (0, 3050),
    (1, 3053),
    (1, 3059),
    (0, 3060),
    (1, 3083),
    (0, 3084),
    (0, 3090),
    (1, 3093),
    (0, 3105),
    (1, 3110),
    (1, 3128),
    (0, 3135),
    (1, 3136),
    (0, 3143),
    (0, 3161),
    (1, 3166),
    (0, 3178),
    (1, 3181),
    (1, 3187),
    (0, 3188),
    (0, 3466),
    (1, 3469),
    (1, 3475),
    (0, 3476),
    (1, 3488),
    (0, 3495),
    (0, 3513),
    (1, 3518),
    (0, 3521),
    (1, 3526),
    (1, 3544),
    (0, 3551),
    (1, 3563),
    (0, 3564),
    (0, 3570),
    (1, 3573),
    (0, 3721),
    (1, 3726),
    (1, 3728),
    (0, 3735),
    (1, 3747),
    (0, 3748),
    (0, 3770),
    (1, 3773),
    (0, 3778),
    (1, 3781),
    (1, 3803),
    (0, 3804),
    (1, 3816),
    (0, 3823),
    (0, 3825),
    (1, 3830),
    (1, 3848),
    (0, 3855),
    (0, 3857),
    (1, 3862),
    (0, 3874),
    (1, 3877),
    (1, 3899),
    (0, 3900),
    (1, 3907),
    (0, 3908),
    (0, 3930),
    (1, 3933),
    (0, 3945),
    (1, 3950),
    (1, 3952),
    (0, 3959),
];
// DEC8 273 cases: (data, flip_i, flip_j, out, syndrome, single, parity_err, double); flip of bits i,j of {parity,code_word} (bit12=parity); i=j=0 means no flip
const ECC_DEC8: &[[u16; 8]] = &[
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 3, 0, 0, 1],
    [0, 0, 2, 1, 2, 0, 0, 1],
    [0, 0, 3, 2, 5, 0, 0, 1],
    [0, 0, 4, 2, 4, 0, 0, 1],
    [0, 0, 5, 12, 7, 0, 0, 1],
    [0, 0, 6, 12, 6, 0, 0, 1],
    [0, 0, 7, 16, 9, 0, 0, 1],
    [0, 0, 8, 16, 8, 0, 0, 1],
    [0, 0, 9, 96, 11, 0, 0, 1],
    [0, 0, 10, 96, 10, 0, 0, 1],
    [0, 0, 11, 128, 13, 0, 0, 1],
    [0, 0, 12, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 2, 1, 0, 0],
    [0, 1, 2, 1, 1, 0, 0, 1],
    [0, 1, 3, 4, 6, 0, 0, 1],
    [0, 1, 4, 10, 7, 0, 0, 1],
    [0, 1, 5, 4, 4, 0, 0, 1],
    [0, 1, 6, 10, 5, 0, 0, 1],
    [0, 1, 7, 32, 10, 0, 0, 1],
    [0, 1, 8, 80, 11, 0, 0, 1],
    [0, 1, 9, 32, 8, 0, 0, 1],
    [0, 1, 10, 80, 9, 0, 0, 1],
    [0, 1, 11, 128, 14, 0, 0, 1],
    [0, 1, 12, 0, 2, 0, 0, 1],
    [0, 2, 2, 0, 3, 1, 0, 0],
    [0, 2, 3, 9, 7, 0, 0, 1],
    [0, 2, 4, 7, 6, 0, 0, 1],
    [0, 2, 5, 7, 5, 0, 0, 1],
    [0, 2, 6, 9, 4, 0, 0, 1],
    [0, 2, 7, 65, 11, 0, 0, 1],
    [0, 2, 8, 49, 10, 0, 0, 1],
    [0, 2, 9, 49, 9, 0, 0, 1],
    [0, 2, 10, 65, 8, 0, 0, 1],
    [0, 2, 11, 129, 15, 0, 0, 1],
    [0, 2, 12, 0, 3, 0, 0, 1],
    [0, 3, 3, 0, 4, 1, 0, 0],
    [0, 3, 4, 2, 1, 0, 0, 1],
    [0, 3, 5, 4, 2, 0, 0, 1],
    [0, 3, 6, 9, 3, 0, 0, 1],
    [0, 3, 7, 128, 12, 0, 0, 1],
    [0, 3, 8, 16, 13, 0, 0, 1],
    [0, 3, 9, 32, 14, 0, 0, 1],
    [0, 3, 10, 64, 15, 0, 0, 1],
    [0, 3, 11, 128, 8, 0, 0, 1],
    [0, 3, 12, 0, 4, 0, 0, 1],
    [0, 4, 4, 0, 5, 1, 0, 0],
    [0, 4, 5, 7, 3, 0, 0, 1],
    [0, 4, 6, 10, 2, 0, 0, 1],
    [0, 4, 7, 2, 13, 0, 0, 1],
    [0, 4, 8, 146, 12, 0, 0, 1],
    [0, 4, 9, 34, 15, 0, 0, 1],
    [0, 4, 10, 66, 14, 0, 0, 1],
    [0, 4, 11, 146, 9, 0, 0, 1],
    [0, 4, 12, 0, 5, 0, 0, 1],
    [0, 5, 5, 0, 6, 1, 0, 0],
    [0, 5, 6, 12, 1, 0, 0, 1],
    [0, 5, 7, 4, 14, 0, 0, 1],
    [0, 5, 8, 20, 15, 0, 0, 1],
    [0, 5, 9, 164, 12, 0, 0, 1],
    [0, 5, 10, 68, 13, 0, 0, 1],
    [0, 5, 11, 164, 10, 0, 0, 1],
    [0, 5, 12, 0, 6, 0, 0, 1],
    [0, 6, 6, 0, 7, 1, 0, 0],
    [0, 6, 7, 8, 15, 0, 0, 1],
    [0, 6, 8, 24, 14, 0, 0, 1],
    [0, 6, 9, 40, 13, 0, 0, 1],
    [0, 6, 10, 200, 12, 0, 0, 1],
    [0, 6, 11, 200, 11, 0, 0, 1],
    [0, 6, 12, 0, 7, 0, 0, 1],
    [0, 7, 7, 0, 8, 1, 0, 0],
    [0, 7, 8, 16, 1, 0, 0, 1],
    [0, 7, 9, 32, 2, 0, 0, 1],
    [0, 7, 10, 65, 3, 0, 0, 1],
    [0, 7, 11, 128, 4, 0, 0, 1],
    [0, 7, 12, 0, 8, 0, 0, 1],
    [0, 8, 8, 0, 9, 1, 0, 0],
    [0, 8, 9, 49, 3, 0, 0, 1],
    [0, 8, 10, 80, 2, 0, 0, 1],
    [0, 8, 11, 146, 5, 0, 0, 1],
    [0, 8, 12, 0, 9, 0, 0, 1],
    [0, 9, 9, 0, 10, 1, 0, 0],
    [0, 9, 10, 96, 1, 0, 0, 1],
    [0, 9, 11, 164, 6, 0, 0, 1],
    [0, 9, 12, 0, 10, 0, 0, 1],
    [0, 10, 10, 0, 11, 1, 0, 0],
    [0, 10, 11, 200, 7, 0, 0, 1],
    [0, 10, 12, 0, 11, 0, 0, 1],
    [0, 11, 11, 0, 12, 1, 0, 0],
    [0, 11, 12, 0, 12, 0, 0, 1],
    [0, 12, 12, 0, 0, 0, 1, 0],
    [165, 0, 0, 165, 0, 0, 0, 0],
    [165, 0, 1, 164, 3, 0, 0, 1],
    [165, 0, 2, 164, 2, 0, 0, 1],
    [165, 0, 3, 167, 5, 0, 0, 1],
    [165, 0, 4, 167, 4, 0, 0, 1],
    [165, 0, 5, 169, 7, 0, 0, 1],
    [165, 0, 6, 169, 6, 0, 0, 1],
    [165, 0, 7, 181, 9, 0, 0, 1],
    [165, 0, 8, 181, 8, 0, 0, 1],
    [165, 0, 9, 197, 11, 0, 0, 1],
    [165, 0, 10, 197, 10, 0, 0, 1],
    [165, 0, 11, 37, 13, 0, 0, 1],
    [165, 0, 12, 165, 1, 0, 0, 1],
    [165, 1, 1, 165, 2, 1, 0, 0],
    [165, 1, 2, 164, 1, 0, 0, 1],
    [165, 1, 3, 161, 6, 0, 0, 1],
    [165, 1, 4, 175, 7, 0, 0, 1],
    [165, 1, 5, 161, 4, 0, 0, 1],
    [165, 1, 6, 175, 5, 0, 0, 1],
    [165, 1, 7, 133, 10, 0, 0, 1],
    [165, 1, 8, 245, 11, 0, 0, 1],
    [165, 1, 9, 133, 8, 0, 0, 1],
    [165, 1, 10, 245, 9, 0, 0, 1],
    [165, 1, 11, 37, 14, 0, 0, 1],
    [165, 1, 12, 165, 2, 0, 0, 1],
    [165, 2, 2, 165, 3, 1, 0, 0],
    [165, 2, 3, 172, 7, 0, 0, 1],
    [165, 2, 4, 162, 6, 0, 0, 1],
    [165, 2, 5, 162, 5, 0, 0, 1],
    [165, 2, 6, 172, 4, 0, 0, 1],
    [165, 2, 7, 228, 11, 0, 0, 1],
    [165, 2, 8, 148, 10, 0, 0, 1],
    [165, 2, 9, 148, 9, 0, 0, 1],
    [165, 2, 10, 228, 8, 0, 0, 1],
    [165, 2, 11, 36, 15, 0, 0, 1],
    [165, 2, 12, 165, 3, 0, 0, 1],
    [165, 3, 3, 165, 4, 1, 0, 0],
    [165, 3, 4, 167, 1, 0, 0, 1],
    [165, 3, 5, 161, 2, 0, 0, 1],
    [165, 3, 6, 172, 3, 0, 0, 1],
    [165, 3, 7, 37, 12, 0, 0, 1],
    [165, 3, 8, 181, 13, 0, 0, 1],
    [165, 3, 9, 133, 14, 0, 0, 1],
    [165, 3, 10, 229, 15, 0, 0, 1],
    [165, 3, 11, 37, 8, 0, 0, 1],
    [165, 3, 12, 165, 4, 0, 0, 1],
    [165, 4, 4, 165, 5, 1, 0, 0],
    [165, 4, 5, 162, 3, 0, 0, 1],
    [165, 4, 6, 175, 2, 0, 0, 1],
    [165, 4, 7, 167, 13, 0, 0, 1],
    [165, 4, 8, 55, 12, 0, 0, 1],
    [165, 4, 9, 135, 15, 0, 0, 1],
    [165, 4, 10, 231, 14, 0, 0, 1],
    [165, 4, 11, 55, 9, 0, 0, 1],
    [165, 4, 12, 165, 5, 0, 0, 1],
    [165, 5, 5, 165, 6, 1, 0, 0],
    [165, 5, 6, 169, 1, 0, 0, 1],
    [165, 5, 7, 161, 14, 0, 0, 1],
    [165, 5, 8, 177, 15, 0, 0, 1],
    [165, 5, 9, 1, 12, 0, 0, 1],
    [165, 5, 10, 225, 13, 0, 0, 1],
    [165, 5, 11, 1, 10, 0, 0, 1],
    [165, 5, 12, 165, 6, 0, 0, 1],
    [165, 6, 6, 165, 7, 1, 0, 0],
    [165, 6, 7, 173, 15, 0, 0, 1],
    [165, 6, 8, 189, 14, 0, 0, 1],
    [165, 6, 9, 141, 13, 0, 0, 1],
    [165, 6, 10, 109, 12, 0, 0, 1],
    [165, 6, 11, 109, 11, 0, 0, 1],
    [165, 6, 12, 165, 7, 0, 0, 1],
    [165, 7, 7, 165, 8, 1, 0, 0],
    [165, 7, 8, 181, 1, 0, 0, 1],
    [165, 7, 9, 133, 2, 0, 0, 1],
    [165, 7, 10, 228, 3, 0, 0, 1],
    [165, 7, 11, 37, 4, 0, 0, 1],
    [165, 7, 12, 165, 8, 0, 0, 1],
    [165, 8, 8, 165, 9, 1, 0, 0],
    [165, 8, 9, 148, 3, 0, 0, 1],
    [165, 8, 10, 245, 2, 0, 0, 1],
    [165, 8, 11, 55, 5, 0, 0, 1],
    [165, 8, 12, 165, 9, 0, 0, 1],
    [165, 9, 9, 165, 10, 1, 0, 0],
    [165, 9, 10, 197, 1, 0, 0, 1],
    [165, 9, 11, 1, 6, 0, 0, 1],
    [165, 9, 12, 165, 10, 0, 0, 1],
    [165, 10, 10, 165, 11, 1, 0, 0],
    [165, 10, 11, 109, 7, 0, 0, 1],
    [165, 10, 12, 165, 11, 0, 0, 1],
    [165, 11, 11, 165, 12, 1, 0, 0],
    [165, 11, 12, 165, 12, 0, 0, 1],
    [165, 12, 12, 165, 0, 0, 1, 0],
    [255, 0, 0, 255, 0, 0, 0, 0],
    [255, 0, 1, 254, 3, 0, 0, 1],
    [255, 0, 2, 254, 2, 0, 0, 1],
    [255, 0, 3, 253, 5, 0, 0, 1],
    [255, 0, 4, 253, 4, 0, 0, 1],
    [255, 0, 5, 243, 7, 0, 0, 1],
    [255, 0, 6, 243, 6, 0, 0, 1],
    [255, 0, 7, 239, 9, 0, 0, 1],
    [255, 0, 8, 239, 8, 0, 0, 1],
    [255, 0, 9, 159, 11, 0, 0, 1],
    [255, 0, 10, 159, 10, 0, 0, 1],
    [255, 0, 11, 127, 13, 0, 0, 1],
    [255, 0, 12, 255, 1, 0, 0, 1],
    [255, 1, 1, 255, 2, 1, 0, 0],
    [255, 1, 2, 254, 1, 0, 0, 1],
    [255, 1, 3, 251, 6, 0, 0, 1],
    [255, 1, 4, 245, 7, 0, 0, 1],
    [255, 1, 5, 251, 4, 0, 0, 1],
    [255, 1, 6, 245, 5, 0, 0, 1],
    [255, 1, 7, 223, 10, 0, 0, 1],
    [255, 1, 8, 175, 11, 0, 0, 1],
    [255, 1, 9, 223, 8, 0, 0, 1],
    [255, 1, 10, 175, 9, 0, 0, 1],
    [255, 1, 11, 127, 14, 0, 0, 1],
    [255, 1, 12, 255, 2, 0, 0, 1],
    [255, 2, 2, 255, 3, 1, 0, 0],
    [255, 2, 3, 246, 7, 0, 0, 1],
    [255, 2, 4, 248, 6, 0, 0, 1],
    [255, 2, 5, 248, 5, 0, 0, 1],
    [255, 2, 6, 246, 4, 0, 0, 1],
    [255, 2, 7, 190, 11, 0, 0, 1],
    [255, 2, 8, 206, 10, 0, 0, 1],
    [255, 2, 9, 206, 9, 0, 0, 1],
    [255, 2, 10, 190, 8, 0, 0, 1],
    [255, 2, 11, 126, 15, 0, 0, 1],
    [255, 2, 12, 255, 3, 0, 0, 1],
    [255, 3, 3, 255, 4, 1, 0, 0],
    [255, 3, 4, 253, 1, 0, 0, 1],
    [255, 3, 5, 251, 2, 0, 0, 1],
    [255, 3, 6, 246, 3, 0, 0, 1],
    [255, 3, 7, 127, 12, 0, 0, 1],
    [255, 3, 8, 239, 13, 0, 0, 1],
    [255, 3, 9, 223, 14, 0, 0, 1],
    [255, 3, 10, 191, 15, 0, 0, 1],
    [255, 3, 11, 127, 8, 0, 0, 1],
    [255, 3, 12, 255, 4, 0, 0, 1],
    [255, 4, 4, 255, 5, 1, 0, 0],
    [255, 4, 5, 248, 3, 0, 0, 1],
    [255, 4, 6, 245, 2, 0, 0, 1],
    [255, 4, 7, 253, 13, 0, 0, 1],
    [255, 4, 8, 109, 12, 0, 0, 1],
    [255, 4, 9, 221, 15, 0, 0, 1],
    [255, 4, 10, 189, 14, 0, 0, 1],
    [255, 4, 11, 109, 9, 0, 0, 1],
    [255, 4, 12, 255, 5, 0, 0, 1],
    [255, 5, 5, 255, 6, 1, 0, 0],
    [255, 5, 6, 243, 1, 0, 0, 1],
    [255, 5, 7, 251, 14, 0, 0, 1],
    [255, 5, 8, 235, 15, 0, 0, 1],
    [255, 5, 9, 91, 12, 0, 0, 1],
    [255, 5, 10, 187, 13, 0, 0, 1],
    [255, 5, 11, 91, 10, 0, 0, 1],
    [255, 5, 12, 255, 6, 0, 0, 1],
    [255, 6, 6, 255, 7, 1, 0, 0],
    [255, 6, 7, 247, 15, 0, 0, 1],
    [255, 6, 8, 231, 14, 0, 0, 1],
    [255, 6, 9, 215, 13, 0, 0, 1],
    [255, 6, 10, 55, 12, 0, 0, 1],
    [255, 6, 11, 55, 11, 0, 0, 1],
    [255, 6, 12, 255, 7, 0, 0, 1],
    [255, 7, 7, 255, 8, 1, 0, 0],
    [255, 7, 8, 239, 1, 0, 0, 1],
    [255, 7, 9, 223, 2, 0, 0, 1],
    [255, 7, 10, 190, 3, 0, 0, 1],
    [255, 7, 11, 127, 4, 0, 0, 1],
    [255, 7, 12, 255, 8, 0, 0, 1],
    [255, 8, 8, 255, 9, 1, 0, 0],
    [255, 8, 9, 206, 3, 0, 0, 1],
    [255, 8, 10, 175, 2, 0, 0, 1],
    [255, 8, 11, 109, 5, 0, 0, 1],
    [255, 8, 12, 255, 9, 0, 0, 1],
    [255, 9, 9, 255, 10, 1, 0, 0],
    [255, 9, 10, 159, 1, 0, 0, 1],
    [255, 9, 11, 91, 6, 0, 0, 1],
    [255, 9, 12, 255, 10, 0, 0, 1],
    [255, 10, 10, 255, 11, 1, 0, 0],
    [255, 10, 11, 55, 7, 0, 0, 1],
    [255, 10, 12, 255, 11, 0, 0, 1],
    [255, 11, 11, 255, 12, 1, 0, 0],
    [255, 11, 12, 255, 12, 0, 0, 1],
    [255, 12, 12, 255, 0, 0, 1, 0],
];
