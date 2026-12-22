//! Tests for `ratchet_stdlib::rocket_alu` (rocket ALU / AMOALU /
//! StoreGen / LoadGen pure helpers).
//!
//! Equivalence judge: directed + deterministic randomized
//! RISC-V-semantics goldens per op — every `func` (0..32) and
//! AMO `cmd` (0..32), both `dw` forms, config switches on/off,
//! at xLen 64 and 32; AMO word/doubleword composed with the
//! steering helpers against ISA lane semantics; load/store
//! steering at every size/offset/sign. Circuit-defined corners
//! with no ISA meaning (unassigned `func`, branch-only `out`,
//! `adder_out`/`cmp_out` encoding-bit behaviour, unmasked AMO
//! spill, misaligned steering masks) are asserted against the
//! documented circuit behaviour in `src/rocket_alu.rs`.
//! Formal SAT miter vs firtool-elaborated original Scala:
//! `tests/rocket_alu_formal/`.

use ratchet::Bits;
use ratchet_stdlib::rocket_alu::pure;
use ratchet_stdlib::rocket_alu::*;

fn b64(v: u64) -> Bits<64> {
    Bits::<64>::from_u64(v)
}
fn b32(v: u32) -> Bits<32> {
    Bits::<32>::from_u64(v as u64)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

fn mask_w(w: u32) -> u64 {
    if w >= 64 {
        u64::MAX
    } else {
        (1u64 << w) - 1
    }
}
fn sext(v: u64, w: u32) -> u64 {
    let low = v & mask_w(w);
    if low >> (w - 1) & 1 != 0 {
        low | !mask_w(w)
    } else {
        low
    }
}
fn signed(v: u64, w: u32) -> i64 {
    sext(v, w) as i64
}

/// ISA-semantics golden for `alu` at width `w` (32/64).
/// Returns (out, adder_out, cmp_out) as w-bit values.
fn alu_golden(
    w: u32,
    dw64: bool,
    func: u32,
    in1: u64,
    in2: u64,
    use_zbb: bool,
    use_zbs: bool,
    use_czero: bool,
) -> (u64, u64, bool) {
    let m = mask_w(w);
    let in1 = in1 & m;
    let in2 = in2 & m;
    let dw32 = !dw64;
    // Operand width for shifts/rotates/counts.
    let ow = if dw32 { 32 } else { w };
    let is_sub = func >> 3 & 1 == 1;
    let adder = in1
        .wrapping_add(if is_sub { !in2 } else { in2 })
        .wrapping_add(is_sub as u64)
        & m;
    let slt_s = signed(in1, w) < signed(in2, w);
    let slt_u = in1 < in2;
    // cmp_out: ISA compare for the ops that define it; the
    // encoding-bit formula for the rest (documented circuit
    // behaviour).
    let cmp = match func {
        2 => in1 == in2,
        3 => in1 != in2,
        12 | 28 => slt_s,
        13 | 29 => !slt_s,
        14 | 30 => slt_u,
        15 | 31 => !slt_u,
        _ => {
            let slt = if func >> 1 & 1 == 1 { slt_u } else { slt_s };
            let base = if func >> 3 & 1 == 0 {
                (in1 ^ if is_sub { !in2 } else { in2 }) & m == 0
            } else {
                slt
            };
            (func & 1 == 1) ^ base
        }
    };
    let shamt = (in2 as u32) & (ow - 1);
    let a_ow = in1 & mask_w(ow);
    let out_raw: u64 = match func {
        0 | 10 => adder,
        1 => (a_ow << shamt) & mask_w(ow),
        5 => a_ow >> shamt,
        11 => (signed(a_ow, ow) >> shamt) as u64 & mask_w(ow),
        2 | 3 => 0,
        4 => in1 ^ in2,
        6 => in1 | in2,
        7 => in1 & in2,
        8 => {
            if use_czero && in2 != 0 {
                in1
            } else {
                0
            }
        }
        9 => {
            if use_czero && in2 == 0 {
                in1
            } else {
                0
            }
        }
        12 | 13 => slt_s as u64,
        14 | 15 => slt_u as u64,
        16 => {
            if use_zbb {
                unary_golden(w, dw32, in1, in2)
            } else {
                0
            }
        }
        17 => {
            if use_zbb {
                ((a_ow << shamt) | (a_ow >> ((ow - shamt) % ow))) & mask_w(ow)
            } else {
                0
            }
        }
        18 => {
            if use_zbb {
                ((a_ow >> shamt) | (a_ow << ((ow - shamt) % ow))) & mask_w(ow)
            } else {
                0
            }
        }
        19 => {
            if use_zbs {
                (a_ow >> shamt) & 1
            } else {
                a_ow >> shamt
            }
        }
        24 => in1 & !in2,
        25 => in1 | !in2,
        26 => !(in1 ^ in2),
        28 => {
            if use_zbb {
                if slt_s {
                    in2
                } else {
                    in1
                }
            } else {
                0
            }
        }
        29 => {
            if use_zbb {
                if slt_s {
                    in1
                } else {
                    in2
                }
            } else {
                0
            }
        }
        30 => {
            if use_zbb {
                if slt_u {
                    in2
                } else {
                    in1
                }
            } else {
                0
            }
        }
        31 => {
            if use_zbb {
                if slt_u {
                    in1
                } else {
                    in2
                }
            } else {
                0
            }
        }
        _ => 0, // 20-23, 27 unassigned
    };
    let out = if w == 64 && dw32 {
        sext(out_raw, 32)
    } else {
        out_raw & m
    };
    (out, adder, cmp)
}

fn unary_golden(w: u32, dw32: bool, in1: u64, in2: u64) -> u64 {
    let ow = if dw32 { 32 } else { w };
    let a = in1 & mask_w(ow);
    let imm = in2 & 0xfff;
    let rev8_imm = if w == 32 { 0x698 } else { 0x6b8 };
    if imm == 0x287 {
        // orc.b over the full width
        let mut r = 0u64;
        for b in 0..w / 8 {
            if in1 >> (b * 8) & 0xff != 0 {
                r |= 0xffu64 << (b * 8);
            }
        }
        r
    } else if imm == rev8_imm {
        let mut r = 0u64;
        for b in 0..w / 8 {
            r |= (in1 >> (b * 8) & 0xff) << ((w / 8 - 1 - b) * 8);
        }
        r
    } else if imm == 0x080 {
        in1 & 0xffff
    } else if imm == 0x604 {
        sext(in1, 8) & mask_w(w)
    } else if imm == 0x605 {
        sext(in1, 16) & mask_w(w)
    } else if in2 >> 1 & 1 == 1 {
        a.count_ones() as u64
    } else if in2 & 1 == 1 {
        // ctz at operand width, capped
        if a == 0 {
            ow as u64
        } else {
            a.trailing_zeros() as u64
        }
    } else {
        // clz at operand width, capped
        if a == 0 {
            ow as u64
        } else {
            (a << (64 - ow)).leading_zeros() as u64
        }
    }
}

const EDGE: &[u64] = &[
    0,
    1,
    2,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0xffff_ffff_ffff_ffff,
    0x1234_5678_9abc_def0,
    0x8000_0000_7fff_ffff,
    0x0000_ffff_ffff_0000,
    31,
    32,
    33,
    63,
    64,
    127,
];
const UNARY_IMMS: &[u64] = &[
    0x600, 0x601, 0x602, 0x287, 0x6b8, 0x698, 0x604, 0x605, 0x080, 0x603, 0x000, 0xfff, 0x001,
    0x002,
];
const CFGS: &[(bool, bool, bool)] = &[
    (true, true, true),
    (false, true, true),
    (true, false, true),
    (true, true, false),
    (false, false, false),
];

fn check_alu64(dw64: bool, func: u32, in1: u64, in2: u64, cfg: (bool, bool, bool)) {
    let (out, adder, cmp) = pure::alu::<64>(dw64, func, b64(in1), b64(in2), cfg.0, cfg.1, cfg.2);
    let (g_out, g_adder, g_cmp) = alu_golden(64, dw64, func, in1, in2, cfg.0, cfg.1, cfg.2);
    assert_eq!(
        (out.to_u64(), adder.to_u64(), cmp),
        (g_out, g_adder, g_cmp),
        "alu64 dw64={dw64} func={func} in1={in1:#x} in2={in2:#x} cfg={cfg:?}"
    );
}

#[test]
fn alu64_directed_all_funcs() {
    for func in 0..32u32 {
        for &dw64 in &[true, false] {
            for &cfg in CFGS {
                for &in1 in EDGE {
                    for &in2 in EDGE {
                        check_alu64(dw64, func, in1, in2, cfg);
                    }
                    if func == FN_UNARY {
                        for &imm in UNARY_IMMS {
                            check_alu64(dw64, func, in1, imm, cfg);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn alu64_randomized_all_funcs() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for func in 0..32u32 {
        for _ in 0..400 {
            let in1 = rng.next();
            let in2 = if func == FN_UNARY {
                UNARY_IMMS[(rng.next() % UNARY_IMMS.len() as u64) as usize]
            } else if rng.next() % 3 == 0 {
                rng.next() % 130
            } else {
                rng.next()
            };
            let dw64 = rng.next() % 2 == 0;
            let cfg = CFGS[(rng.next() % CFGS.len() as u64) as usize];
            check_alu64(dw64, func, in1, in2, cfg);
        }
    }
}

#[test]
fn alu32_directed_and_randomized() {
    let check = |dw64: bool, func: u32, in1: u64, in2: u64, cfg: (bool, bool, bool)| {
        let (out, adder, cmp) = pure::alu::<32>(
            dw64,
            func,
            b32(in1 as u32),
            b32(in2 as u32),
            cfg.0,
            cfg.1,
            cfg.2,
        );
        let (g_out, g_adder, g_cmp) = alu_golden(32, dw64, func, in1, in2, cfg.0, cfg.1, cfg.2);
        assert_eq!(
            (out.to_u64(), adder.to_u64(), cmp),
            (g_out, g_adder, g_cmp),
            "alu32 dw64={dw64} func={func} in1={in1:#x} in2={in2:#x} cfg={cfg:?}"
        );
    };
    for func in 0..32u32 {
        for &dw64 in &[true, false] {
            for &cfg in CFGS {
                for &in1 in EDGE {
                    for &in2 in EDGE {
                        check(dw64, func, in1, in2, cfg);
                    }
                    if func == FN_UNARY {
                        for &imm in UNARY_IMMS {
                            check(dw64, func, in1, imm, cfg);
                        }
                    }
                }
            }
        }
    }
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for func in 0..32u32 {
        for _ in 0..300 {
            let in1 = rng.next() & 0xffff_ffff;
            let in2 = if func == FN_UNARY {
                UNARY_IMMS[(rng.next() % UNARY_IMMS.len() as u64) as usize]
            } else {
                rng.next() & 0xffff_ffff
            };
            check(
                rng.next() % 2 == 0,
                func,
                in1,
                in2,
                CFGS[(rng.next() % CFGS.len() as u64) as usize],
            );
        }
    }
}

// ---------------- AMOALU ----------------

/// Documented-circuit golden for amoalu at 64 bits (u128 math):
/// returns (out, out_unmasked).
fn amo_golden64(mask: u32, cmd: u32, lhs: u64, rhs: u64) -> (u64, u64) {
    let is_max = cmd == M_XA_MAX || cmd == M_XA_MAXU;
    let is_min = cmd == M_XA_MIN || cmd == M_XA_MINU;
    let carry_mask = if mask >> 3 & 1 == 0 {
        !(1u64 << 31)
    } else {
        u64::MAX
    };
    let adder = (lhs & carry_mask).wrapping_add(rhs & carry_mask);
    let signed = cmd & 2 == 0;
    let less_w = |w: u32| -> bool {
        let l = lhs & mask_w(w);
        let r = rhs & mask_w(w);
        if (l >> (w - 1) & 1) == (r >> (w - 1) & 1) {
            l < r
        } else if signed {
            l >> (w - 1) & 1 == 1
        } else {
            r >> (w - 1) & 1 == 1
        }
    };
    let less = if mask >> 4 & 1 == 1 {
        less_w(64)
    } else {
        // mask[2] set or fall-through: both the 32-bit compare
        less_w(32)
    };
    let pick_lhs = if less { is_min } else { is_max };
    let minmax = if pick_lhs { lhs } else { rhs };
    let logic_and = cmd == M_XA_OR || cmd == M_XA_AND;
    let logic_xor = cmd == M_XA_XOR || cmd == M_XA_OR;
    let mut logic = 0u64;
    if logic_and {
        logic |= lhs & rhs;
    }
    if logic_xor {
        logic |= lhs ^ rhs;
    }
    let unmasked = if cmd == M_XA_ADD {
        adder
    } else if logic_and || logic_xor {
        logic
    } else {
        minmax
    };
    let mut wmask = 0u64;
    for b in 0..8 {
        if mask >> b & 1 == 1 {
            wmask |= 0xffu64 << (b * 8);
        }
    }
    ((wmask & unmasked) | (!wmask & lhs), unmasked)
}

#[test]
fn amoalu64_all_cmds_masks() {
    let masks = [
        0x00u32, 0xff, 0x0f, 0xf0, 0x01, 0x03, 0x0c, 0x30, 0xc0, 0x55, 0xaa, 0x10, 0x04, 0x08,
    ];
    let mut rng = Rng(0xdead_beef_cafe_f00d);
    for cmd in 0..32u32 {
        for &mask in &masks {
            for &lhs in EDGE {
                for &rhs in EDGE {
                    let (out, un) = pure::amoalu::<64>(mask, cmd, b64(lhs), b64(rhs));
                    assert_eq!(
                        (out.to_u64(), un.to_u64()),
                        amo_golden64(mask, cmd, lhs, rhs),
                        "amo64 mask={mask:#x} cmd={cmd} lhs={lhs:#x} rhs={rhs:#x}"
                    );
                }
            }
            for _ in 0..60 {
                let (lhs, rhs) = (rng.next(), rng.next());
                let (out, un) = pure::amoalu::<64>(mask, cmd, b64(lhs), b64(rhs));
                assert_eq!(
                    (out.to_u64(), un.to_u64()),
                    amo_golden64(mask, cmd, lhs, rhs),
                    "amo64 mask={mask:#x} cmd={cmd} lhs={lhs:#x} rhs={rhs:#x}"
                );
            }
        }
    }
}

/// ISA AMO lane semantics composed with steering: mem is the
/// 64-bit lane group, addr offset 0/4 (word) or 0 (double).
#[test]
fn amo_isa_composed_with_steering() {
    let cmds = [
        M_XA_SWAP, M_XA_ADD, M_XA_XOR, M_XA_OR, M_XA_AND, M_XA_MIN, M_XA_MAX, M_XA_MINU, M_XA_MAXU,
    ];
    let mut rng = Rng(0x0bad_5eed_0bad_5eed);
    for &cmd in &cmds {
        for &(typ, off) in &[(2u32, 0u64), (2, 4), (3, 0)] {
            let w = 8u32 << typ; // lane width bits
            for _ in 0..300 {
                let mem = rng.next();
                let src = rng.next();
                let (mask, rhs, mis) = pure::store_gen::<64>(typ, b64(off), b64(src));
                assert!(!mis);
                let (new_mem, _) = pure::amoalu::<64>(mask, cmd, b64(mem), rhs);
                let old_lane = (mem >> (off * 8)) & mask_w(w);
                let src_lane = src & mask_w(w);
                let new_lane = match cmd {
                    M_XA_SWAP => src_lane,
                    M_XA_ADD => old_lane.wrapping_add(src_lane) & mask_w(w),
                    M_XA_XOR => old_lane ^ src_lane,
                    M_XA_OR => old_lane | src_lane,
                    M_XA_AND => old_lane & src_lane,
                    M_XA_MIN => {
                        if signed(old_lane, w) < signed(src_lane, w) {
                            old_lane
                        } else {
                            src_lane
                        }
                    }
                    M_XA_MAX => {
                        if signed(old_lane, w) > signed(src_lane, w) {
                            old_lane
                        } else {
                            src_lane
                        }
                    }
                    M_XA_MINU => old_lane.min(src_lane),
                    _ => old_lane.max(src_lane),
                };
                let expect = (mem & !(mask_w(w) << (off * 8))) | (new_lane << (off * 8));
                assert_eq!(
                    new_mem.to_u64(),
                    expect,
                    "amo cmd={cmd} typ={typ} off={off} mem={mem:#x} src={src:#x}"
                );
                // AMO return value: old lane sign-extended.
                let ret = pure::load_gen::<64>(typ, true, b64(off), b64(mem), false);
                assert_eq!(ret.to_u64(), sext(old_lane, w), "amo ret cmd={cmd}");
            }
        }
        // Sub-word logic/swap are masked-correct at any offset;
        // add only at offset 0 (carry-in from replicated lower
        // lanes); min/max unsupported (see header).
        if cmd == M_XA_MIN || cmd == M_XA_MAX || cmd == M_XA_MINU || cmd == M_XA_MAXU {
            continue;
        }
        let subword: &[(u32, u64)] = if cmd == M_XA_ADD {
            &[(0, 0), (1, 0)]
        } else {
            &[(0, 0), (0, 3), (0, 7), (1, 0), (1, 2), (1, 6)]
        };
        for &(typ, off) in subword {
            let w = 8u32 << typ;
            for _ in 0..200 {
                let mem = rng.next();
                let src = rng.next();
                let (mask, rhs, _) = pure::store_gen::<64>(typ, b64(off), b64(src));
                let (new_mem, _) = pure::amoalu::<64>(mask, cmd, b64(mem), rhs);
                let old_lane = (mem >> (off * 8)) & mask_w(w);
                let src_lane = src & mask_w(w);
                let new_lane = match cmd {
                    M_XA_SWAP => src_lane,
                    M_XA_ADD => old_lane.wrapping_add(src_lane) & mask_w(w),
                    M_XA_XOR => old_lane ^ src_lane,
                    M_XA_OR => old_lane | src_lane,
                    _ => old_lane & src_lane,
                };
                let expect = (mem & !(mask_w(w) << (off * 8))) | (new_lane << (off * 8));
                assert_eq!(
                    new_mem.to_u64(),
                    expect,
                    "subword amo cmd={cmd} typ={typ} off={off}"
                );
            }
        }
    }
}

#[test]
fn amoalu32_spot() {
    let mut rng = Rng(0xfeed_face_1234_5678);
    for cmd in 0..32u32 {
        for &mask in &[0x0fu32, 0x03, 0x0c, 0x00, 0x05] {
            for _ in 0..80 {
                let (lhs, rhs) = (rng.next() as u32, rng.next() as u32);
                let (out, un) = pure::amoalu::<32>(mask, cmd, b32(lhs), b32(rhs));
                // 32-bit circuit: no carry partition, compare
                // always 32-bit.
                let (g_out, g_un) = amo_golden64(mask, cmd, lhs as u64, rhs as u64);
                // amo_golden64's compare is 32-bit when mask[4]
                // clear and its adder partition clears bit31
                // when mask[3] clear; at operandBits=32 neither
                // exists, so only compare where they coincide:
                // mask[3] set (full mask) for add, and unmasked
                // min/max pick may differ in high bits (none at
                // 32). Restrict to mask=0x0f for exactness and
                // check masked-out lanes otherwise.
                if mask == 0x0f {
                    assert_eq!(
                        (out.to_u64(), un.to_u64()),
                        (g_out & 0xffff_ffff, g_un & 0xffff_ffff),
                        "amo32 cmd={cmd} lhs={lhs:#x} rhs={rhs:#x}"
                    );
                } else {
                    let mut wmask = 0u64;
                    for b in 0..4 {
                        if mask >> b & 1 == 1 {
                            wmask |= 0xffu64 << (b * 8);
                        }
                    }
                    assert_eq!(
                        out.to_u64() & !wmask,
                        lhs as u64 & !wmask,
                        "amo32 unmasked lanes preserved cmd={cmd} mask={mask:#x}"
                    );
                }
            }
        }
    }
}

// ---------------- StoreGen / LoadGen ----------------

#[test]
fn store_load_steering_isa() {
    let mut rng = Rng(0x1357_9bdf_2468_ace0);
    for typ in 0..4u32 {
        let size = 1u64 << typ; // bytes
        for off in 0..8u64 {
            for _ in 0..60 {
                let dat = rng.next();
                let (mask, data, mis) = pure::store_gen::<64>(typ, b64(off), b64(dat));
                assert_eq!(mis, off & (size - 1) != 0, "mis typ={typ} off={off}");
                if !mis {
                    let expect_mask = (((1u64 << size) - 1) << off) as u32;
                    assert_eq!(mask, expect_mask, "mask typ={typ} off={off}");
                    // replicated data
                    let lane = dat & mask_w((size * 8) as u32);
                    let mut expect_data = 0u64;
                    let mut s = 0;
                    while s < 64 {
                        expect_data |= lane << s;
                        s += size * 8;
                    }
                    assert_eq!(data.to_u64(), expect_data, "data typ={typ} off={off}");
                    // load extract + extend
                    for &sgn in &[true, false] {
                        let got = pure::load_gen::<64>(typ, sgn, b64(off), b64(dat), false);
                        let lane = (dat >> (off * 8)) & mask_w((size * 8) as u32);
                        let expect = if sgn {
                            sext(lane, (size * 8) as u32)
                        } else {
                            lane
                        };
                        assert_eq!(got.to_u64(), expect, "load typ={typ} off={off} sgn={sgn}");
                    }
                    // zero flag: byte-granularity zeroing
                    let got = pure::load_gen::<64>(typ, true, b64(off), b64(dat), true);
                    if typ == 0 {
                        assert_eq!(got.to_u64(), 0, "load zero typ=0");
                    }
                }
            }
        }
    }
    // _word variants agree with the full forms at typ >= 2
    // with a word-aligned address.
    for typ in 2..4u32 {
        for off in [0u64, 4] {
            for _ in 0..40 {
                let dat = rng.next();
                assert_eq!(
                    pure::store_gen_word::<64>(typ, b64(off), b64(dat))
                        .1
                        .to_u64(),
                    pure::store_gen::<64>(typ, b64(off), b64(dat)).1.to_u64()
                );
                assert_eq!(
                    pure::load_gen_word::<64>(typ, true, b64(off), b64(dat), false).to_u64(),
                    pure::load_gen::<64>(typ, true, b64(off), b64(dat), false).to_u64()
                );
            }
        }
    }
    // typ truncation to the 2-bit size.
    let dat = 0x1122_3344_5566_7788u64;
    assert_eq!(
        pure::store_gen::<64>(7, b64(0), b64(dat)).0,
        pure::store_gen::<64>(3, b64(0), b64(dat)).0
    );
    // 32-bit lane group spot checks.
    for typ in 0..3u32 {
        let size = 1u64 << typ;
        for off in 0..4u64 {
            if off & (size - 1) != 0 {
                continue;
            }
            let dat = rng.next() as u32;
            let (mask, _, mis) = pure::store_gen::<32>(typ, b32(off as u32), b32(dat));
            assert!(!mis);
            assert_eq!(mask, (((1u64 << size) - 1) << off) as u32);
            let got = pure::load_gen::<32>(typ, true, b32(off as u32), b32(dat), false);
            let lane = (dat as u64 >> (off * 8)) & mask_w((size * 8) as u32);
            assert_eq!(got.to_u64(), sext(lane, (size * 8) as u32) & 0xffff_ffff);
        }
    }
}

// ---------------- CL model use ----------------

use ratchet::{bind, Caller, Next, Pending, Sim};

#[ratchet::cl_component(synth)]
pub struct RocketAluProbe {
    #[ratchet::state(default = 0)]
    pub result: u64,
    #[ratchet::next]
    pub result_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl RocketAluProbe {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl RocketAluProbe {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_work(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let x = Bits::<64>::from_u64(v);
            let (out, adder, cmp) =
                pure::alu::<64>(true, FN_MAX, x, Bits::<64>::from_u64(7), true, true, true);
            let (amo_out, _) = pure::amoalu::<64>(0x0f, M_XA_ADD, x, Bits::<64>::from_u64(1));
            let (_, sdata, _) = pure::store_gen::<64>(2, Bits::<64>::from_u64(4), x);
            let ld = pure::load_gen::<64>(1, true, Bits::<64>::from_u64(2), x, false);
            let r = out.to_u64()
                ^ adder.to_u64()
                ^ amo_out.to_u64()
                ^ sdata.to_u64()
                ^ ld.to_u64()
                ^ (cmp as u64);
            self.result_next.set(r);
        }
    }
}

#[test]
fn rocket_alu_in_cl_model() {
    let mut sim = Sim::new();
    let stage = sim.add(RocketAluProbe::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, RocketAluProbe::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let v = 0x8000_0000_0000_0005u64;
    sim.tick_with(|| assert!(prod.try_call(v).is_some()));
    sim.tick();
    let (out, adder, cmp) = pure::alu::<64>(true, FN_MAX, b64(v), b64(7), true, true, true);
    let (amo_out, _) = pure::amoalu::<64>(0x0f, M_XA_ADD, b64(v), b64(1));
    let (_, sdata, _) = pure::store_gen::<64>(2, b64(4), b64(v));
    let ld = pure::load_gen::<64>(1, true, b64(2), b64(v), false);
    let expect = out.to_u64()
        ^ adder.to_u64()
        ^ amo_out.to_u64()
        ^ sdata.to_u64()
        ^ ld.to_u64()
        ^ (cmp as u64);
    assert_eq!(stage.borrow().result, expect);
}
