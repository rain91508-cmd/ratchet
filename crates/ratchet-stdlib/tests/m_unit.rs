//! Tests for `ratchet_stdlib::m_unit` (tranche 13 stream B:
//! CVA6 multiplier + serdiv + CLMUL).
//!
//! Equivalence judges (see module docs in `src/m_unit.rs`):
//! formal BMC/k-induction of the unmodified original SV against
//! independent golden semantics (multiplier XLEN=32, serdiv
//! WIDTH=8), Verilator stimulus replay of the unmodified
//! original SV (mult wrapper at 64, serdiv at 64/32, multiplier
//! at 32; vectors at the bottom of this file, idle wait cycles
//! run-length compressed with a `repeat` count), and the
//! directed + randomized golden-model tests below (independent
//! i128/u128 RISC-V M/Zbc semantics, exact cycle counting).

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::m_unit::{
    pure, serdiv_latency, DivOp, DivReq, MulOp, MulReq, MultiplierCL, SerDivCL,
};

const MUL_OPS: [MulOp; 8] = [
    MulOp::Mul,
    MulOp::Mulh,
    MulOp::Mulhsu,
    MulOp::Mulhu,
    MulOp::Mulw,
    MulOp::Clmul,
    MulOp::Clmulh,
    MulOp::Clmulr,
];
const DIV_OPS: [DivOp; 8] = [
    DivOp::Div,
    DivOp::Divu,
    DivOp::Rem,
    DivOp::Remu,
    DivOp::Divw,
    DivOp::Divuw,
    DivOp::Remw,
    DivOp::Remuw,
];

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// ---------------- independent golden models ----------------

fn mask(w: u32) -> u64 {
    if w >= 64 {
        u64::MAX
    } else {
        (1u64 << w) - 1
    }
}

fn sext(v: u64, w: u32) -> i128 {
    let v = v & mask(w);
    if v >> (w - 1) & 1 == 1 {
        v as i128 - (1i128 << w)
    } else {
        v as i128
    }
}

fn clmul_golden(a: u64, b: u64, w: u32) -> u128 {
    let mut acc: u128 = 0;
    for i in 0..w {
        if b >> i & 1 == 1 {
            acc ^= (a as u128) << i;
        }
    }
    acc
}

fn mul_golden(op: MulOp, a: u64, b: u64, w: u32) -> u64 {
    let (a, b) = (a & mask(w), b & mask(w));
    match op {
        MulOp::Mul => a.wrapping_mul(b) & mask(w),
        MulOp::Mulh => ((sext(a, w) * sext(b, w)) >> w) as u64 & mask(w),
        MulOp::Mulhsu => ((sext(a, w) * b as i128) >> w) as u64 & mask(w),
        MulOp::Mulhu => (((a as u128 * b as u128) >> w) as u64) & mask(w),
        MulOp::Mulw => (sext(a.wrapping_mul(b) & 0xffff_ffff, 32) as u64) & mask(w),
        MulOp::Clmul => clmul_golden(a, b, w) as u64 & mask(w),
        MulOp::Clmulh => (clmul_golden(a, b, w) >> w) as u64 & mask(w),
        MulOp::Clmulr => (clmul_golden(a, b, w) >> (w - 1)) as u64 & mask(w),
    }
}

fn div_golden(op: DivOp, a: u64, b: u64, w: u32) -> u64 {
    let (signed, rem, word) = match op {
        DivOp::Div => (true, false, false),
        DivOp::Divu => (false, false, false),
        DivOp::Rem => (true, true, false),
        DivOp::Remu => (false, true, false),
        DivOp::Divw => (true, false, true),
        DivOp::Divuw => (false, false, true),
        DivOp::Remw => (true, true, true),
        DivOp::Remuw => (false, true, true),
    };
    let (a, b) = (a & mask(w), b & mask(w));
    let (aw, bw) = if word { (32, 32) } else { (w, w) };
    let res: u64 = if b & mask(bw) == 0 {
        if rem {
            a & mask(aw)
        } else {
            mask(aw)
        }
    } else if signed {
        let (sa, sb) = (sext(a, aw), sext(b, bw));
        if rem {
            (sa % sb) as u64 & mask(aw)
        } else {
            (sa / sb) as u64 & mask(aw)
        }
    } else {
        let (ua, ub) = (a & mask(aw), b & mask(bw));
        if rem {
            ua % ub
        } else {
            ua / ub
        }
    };
    if word {
        sext(res, 32) as u64 & mask(w)
    } else {
        res & mask(w)
    }
}

// ---------------- harnesses ----------------

struct MulH<const XLEN: usize> {
    sim: Sim,
    issue: Caller<MulReq<XLEN, 4>, ()>,
    valid: Caller<(), bool>,
    result: Caller<(), Bits<XLEN>>,
    trans_id: Caller<(), Bits<4>>,
}

impl<const XLEN: usize> MulH<XLEN> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(MultiplierCL::<XLEN, 4>::construct());
        let mut h = MulH {
            sim,
            issue: Caller::unbound(),
            valid: Caller::unbound(),
            result: Caller::unbound(),
            trans_id: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, MultiplierCL::issue_ref());
        bind(&mut h.valid, &dut, MultiplierCL::valid_ref());
        bind(&mut h.result, &dut, MultiplierCL::result_ref());
        bind(&mut h.trans_id, &dut, MultiplierCL::trans_id_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.result);
        h.sim.declare_external(&h.trans_id);
        h.sim.elaborate().expect("elaborate");
        h
    }
    fn req(op: MulOp, a: u64, b: u64, id: u8) -> MulReq<XLEN, 4> {
        MulReq {
            op,
            a: Bits::<XLEN>::from_u64(a),
            b: Bits::<XLEN>::from_u64(b),
            id: Bits::<4>::from_u64(id as u64),
        }
    }
}

struct DivH<const WIDTH: usize> {
    sim: Sim,
    issue: Caller<DivReq<WIDTH, 4>, ()>,
    flush: Caller<(), ()>,
    take: Caller<(), ()>,
    in_ready: Caller<(), bool>,
    out_valid: Caller<(), bool>,
    result: Caller<(), Bits<WIDTH>>,
    id_out: Caller<(), Bits<4>>,
}

impl<const WIDTH: usize> DivH<WIDTH> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(SerDivCL::<WIDTH, 4>::construct());
        let mut h = DivH {
            sim,
            issue: Caller::unbound(),
            flush: Caller::unbound(),
            take: Caller::unbound(),
            in_ready: Caller::unbound(),
            out_valid: Caller::unbound(),
            result: Caller::unbound(),
            id_out: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, SerDivCL::issue_ref());
        bind(&mut h.flush, &dut, SerDivCL::flush_ref());
        bind(&mut h.take, &dut, SerDivCL::take_result_ref());
        bind(&mut h.in_ready, &dut, SerDivCL::in_ready_ref());
        bind(&mut h.out_valid, &dut, SerDivCL::out_valid_ref());
        bind(&mut h.result, &dut, SerDivCL::result_ref());
        bind(&mut h.id_out, &dut, SerDivCL::id_out_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.flush);
        h.sim.declare_external(&h.take);
        h.sim.declare_external(&h.in_ready);
        h.sim.declare_external(&h.out_valid);
        h.sim.declare_external(&h.result);
        h.sim.declare_external(&h.id_out);
        h.sim.elaborate().expect("elaborate");
        h
    }
    fn req(op: DivOp, a: u64, b: u64, id: u8) -> DivReq<WIDTH, 4> {
        DivReq {
            op,
            a: Bits::<WIDTH>::from_u64(a),
            b: Bits::<WIDTH>::from_u64(b),
            id: Bits::<4>::from_u64(id as u64),
        }
    }
    /// Issue one division, count cycles to out_valid, check exact
    /// latency + golden result + id, take it. Returns latency.
    fn run_one(&mut self, op: DivOp, a: u64, b: u64, id: u8) -> u32 {
        let w = WIDTH as u32;
        let exp_lat = serdiv_latency::<WIDTH>(
            op,
            Bits::<WIDTH>::from_u64(a),
            Bits::<WIDTH>::from_u64(b),
        );
        let mut accepted = false;
        let mut ready_before = false;
        let issue = &mut self.issue;
        let in_ready = &mut self.in_ready;
        self.sim.tick_with(|| {
            ready_before = in_ready.try_call(()).unwrap();
            accepted = issue.try_call(Self::req(op, a, b, id)).is_some();
        });
        assert!(ready_before && accepted, "issue not accepted {op:?} {a:#x} {b:#x}");
        let mut lat = 1u32;
        loop {
            let mut obs = None;
            let out_valid = &mut self.out_valid;
            let result = &mut self.result;
            let id_out = &mut self.id_out;
            let take = &mut self.take;
            let mut took = false;
            self.sim.tick_with(|| {
                if out_valid.try_call(()).unwrap() {
                    obs = Some((
                        result.try_call(()).unwrap().to_u64(),
                        id_out.try_call(()).unwrap().to_u64(),
                    ));
                    took = take.try_call(()).is_some();
                }
            });
            if let Some((res, rid)) = obs {
                assert!(took);
                assert_eq!(lat, exp_lat, "latency {op:?} a={a:#x} b={b:#x} w={w}");
                assert_eq!(
                    res,
                    div_golden(op, a, b, w),
                    "result {op:?} a={a:#x} b={b:#x} w={w}"
                );
                assert_eq!(rid, id as u64, "id {op:?}");
                return lat;
            }
            lat += 1;
            assert!(lat <= 70, "no out_valid {op:?} a={a:#x} b={b:#x}");
        }
    }
}

// ---------------- pure helpers ----------------

#[test]
fn pure_clmul_golden() {
    let corners = [
        0u64,
        1,
        2,
        3,
        u64::MAX,
        1 << 63,
        0xaaaa_aaaa_aaaa_aaaa,
        0x1234_5678_9abc_def0,
        0xffff_ffff,
        0x8000_0000,
    ];
    let mut rng = Lcg(7);
    for _ in 0..2000 {
        let (a, b) = if rng.below(2) == 0 {
            (
                corners[rng.below(corners.len() as u64) as usize],
                corners[rng.below(corners.len() as u64) as usize],
            )
        } else {
            (rng.next(), rng.next())
        };
        for w in [32u32, 64] {
            let (a, b) = (a & mask(w), b & mask(w));
            let g = clmul_golden(a, b, w);
            if w == 64 {
                let (ba, bb) = (Bits::<64>::from_u64(a), Bits::<64>::from_u64(b));
                assert_eq!(pure::clmul(ba, bb).to_u64(), g as u64);
                assert_eq!(pure::clmulh(ba, bb).to_u64(), (g >> 64) as u64);
                assert_eq!(pure::clmulr(ba, bb).to_u64(), (g >> 63) as u64);
                let (hi, lo) = pure::clmul_full(ba, bb);
                assert_eq!((hi.to_u64(), lo.to_u64()), ((g >> 64) as u64, g as u64));
                assert_eq!(pure::clmulh(ba, bb), pure::clmulr(ba, bb) >> 1usize);
            } else {
                let (ba, bb) = (Bits::<32>::from_u64(a), Bits::<32>::from_u64(b));
                assert_eq!(pure::clmul(ba, bb).to_u64(), g as u64 & mask(32));
                assert_eq!(pure::clmulh(ba, bb).to_u64(), (g >> 32) as u64);
                assert_eq!(pure::clmulr(ba, bb).to_u64(), (g >> 31) as u64 & mask(32));
            }
        }
    }
    // Directed Zbc examples: clmul(0b1011, 0b0110) etc.
    assert_eq!(
        pure::clmul(Bits::<64>::from_u64(0b1011), Bits::<64>::from_u64(0b0110)).to_u64(),
        0b0011_1010
    );
    assert_eq!(
        pure::clmul(Bits::<64>::from_u64(u64::MAX), Bits::<64>::from_u64(u64::MAX)).to_u64(),
        0x5555_5555_5555_5555
    );
    assert_eq!(
        pure::clmulh(Bits::<64>::from_u64(u64::MAX), Bits::<64>::from_u64(u64::MAX)).to_u64(),
        0x5555_5555_5555_5555
    );
}

#[test]
fn pure_mul_product_golden() {
    let mut rng = Lcg(11);
    for _ in 0..2000 {
        let (a, b) = (rng.next(), rng.next());
        for (sa, sb) in [(false, false), (true, true), (true, false)] {
            let (hi, lo) = pure::mul_product::<64>(
                sa,
                sb,
                Bits::<64>::from_u64(a),
                Bits::<64>::from_u64(b),
            );
            let va = if sa { sext(a, 64) } else { a as i128 };
            let vb = if sb { sext(b, 64) } else { b as i128 };
            let p = va * vb;
            assert_eq!(lo.to_u64(), p as u64);
            assert_eq!(hi.to_u64(), (p >> 64) as u64);
            let (a32, b32) = (a & mask(32), b & mask(32));
            let (hi, lo) = pure::mul_product::<32>(
                sa,
                sb,
                Bits::<32>::from_u64(a32),
                Bits::<32>::from_u64(b32),
            );
            let va = if sa { sext(a32, 32) } else { a32 as i128 };
            let vb = if sb { sext(b32, 32) } else { b32 as i128 };
            let p = va * vb;
            assert_eq!(lo.to_u64(), p as u64 & mask(32));
            assert_eq!(hi.to_u64(), (p >> 32) as u64 & mask(32));
        }
    }
}

// ---------------- multiplier ----------------

#[test]
fn multiplier_golden_64() {
    let corners = [
        0u64,
        1,
        2,
        u64::MAX,
        u64::MAX - 1,
        1 << 63,
        (1 << 63) - 1,
        0x8000_0000,
        0xffff_ffff,
        0x7fff_ffff,
        0x1234_5678_9abc_def0,
        0xaaaa_aaaa_aaaa_aaaa,
        1 << 32,
        1_000_000,
    ];
    let mut h = MulH::<64>::new(None);
    let mut id = 0u8;
    // Back-to-back directed: result of issue k checked in cycle k+1
    // while issue k+1 is presented (throughput 1, latency 1).
    let mut pending: Option<(MulOp, u64, u64, u8)> = None;
    let check_and_issue = |h: &mut MulH<64>,
                           pending: &mut Option<(MulOp, u64, u64, u8)>,
                           next: Option<(MulOp, u64, u64, u8)>| {
        let (valid, result, trans_id, issue) =
            (&mut h.valid, &mut h.result, &mut h.trans_id, &mut h.issue);
        let mut obs = None;
        h.sim.tick_with(|| {
            obs = Some((
                valid.try_call(()).unwrap(),
                result.try_call(()).unwrap().to_u64(),
                trans_id.try_call(()).unwrap().to_u64(),
            ));
            if let Some((op, a, b, i)) = next {
                assert!(
                    issue.try_call(MulH::<64>::req(op, a, b, i)).is_some(),
                    "issue not ready"
                );
            }
        });
        let (v, r, i) = obs.unwrap();
        match *pending {
            Some((op, a, b, pi)) => {
                assert!(v, "valid low after issue {op:?}");
                assert_eq!(r, mul_golden(op, a, b, 64), "{op:?} {a:#x} {b:#x}");
                assert_eq!(i, pi as u64);
            }
            None => assert!(!v, "valid high with no issue"),
        }
        *pending = next;
    };
    for op in MUL_OPS {
        for (i, &a) in corners.iter().enumerate() {
            let b = corners[(i * 5 + 3) % corners.len()];
            check_and_issue(&mut h, &mut pending, Some((op, a, b, id & 15)));
            id = id.wrapping_add(1);
        }
    }
    let mut rng = Lcg(0x5eed);
    for _ in 0..600 {
        let op = MUL_OPS[rng.below(8) as usize];
        let (a, b) = (rng.next(), rng.next());
        if rng.below(9) == 0 {
            check_and_issue(&mut h, &mut pending, None);
        }
        check_and_issue(&mut h, &mut pending, Some((op, a, b, id & 15)));
        id = id.wrapping_add(1);
    }
    check_and_issue(&mut h, &mut pending, None);
    check_and_issue(&mut h, &mut pending, None);
}

#[test]
fn multiplier_golden_32_and_double_issue() {
    let mut h = MulH::<32>::new(None);
    let mut rng = Lcg(0x32);
    let mut pending: Option<(MulOp, u64, u64)> = None;
    for _ in 0..400 {
        let op = MUL_OPS[rng.below(8) as usize];
        let (a, b) = (rng.next() & mask(32), rng.next() & mask(32));
        let (valid, result, issue) = (&mut h.valid, &mut h.result, &mut h.issue);
        let mut obs = None;
        let mut second_ready = true;
        h.sim.tick_with(|| {
            obs = Some((
                valid.try_call(()).unwrap(),
                result.try_call(()).unwrap().to_u64(),
            ));
            assert!(issue.try_call(MulH::<32>::req(op, a, b, 3)).is_some());
            // Second issue in the same cycle: not ready.
            second_ready = issue.try_call(MulH::<32>::req(op, a, b, 4)).is_some();
        });
        assert!(!second_ready);
        let (v, r) = obs.unwrap();
        match pending {
            Some((pop, pa, pb)) => {
                assert!(v);
                assert_eq!(r, mul_golden(pop, pa, pb, 32), "{pop:?} {pa:#x} {pb:#x}");
            }
            None => assert!(!v),
        }
        pending = Some((op, a, b));
    }
}

// ---------------- serdiv ----------------

#[test]
fn serdiv_golden_directed_64() {
    let pairs: [(u64, u64); 22] = [
        (0, 0),
        (5, 0),
        (u64::MAX - 4, 0),
        (1 << 63, u64::MAX), // INT_MIN / -1 overflow (signed)
        (1 << 63, 1),
        (1 << 63, 3),
        (100, 7),
        (u64::MAX - 99, 7),
        (100, u64::MAX - 6),
        (u64::MAX - 99, u64::MAX - 6),
        (7, 100),
        (0, 5),
        (u64::MAX, u64::MAX),
        (u64::MAX, 1),
        (1, u64::MAX),
        (0x8000_0000, 0xffff_ffff), // word overflow operands
        (0xffff_ffff, 0xffff_ffff),
        (0x7fff_ffff, u64::MAX),
        (123_456_789, 1000),
        (1 << 62, 1 << 31),
        (0xdead_beef_cafe_f00d, 0x1234_5678),
        (0xffff_ffff_8000_0000, 0xffff_ffff_ffff_ffff),
    ];
    let mut h = DivH::<64>::new(None);
    let mut id = 0u8;
    for op in DIV_OPS {
        for &(a, b) in &pairs {
            h.run_one(op, a, b, id & 15);
            id = id.wrapping_add(1);
        }
    }
    // Explicit RISC-V edge semantics.
    assert_eq!(div_golden(DivOp::Div, 5, 0, 64), u64::MAX);
    assert_eq!(div_golden(DivOp::Div, u64::MAX - 4, 0, 64), u64::MAX);
    assert_eq!(div_golden(DivOp::Rem, u64::MAX - 4, 0, 64), u64::MAX - 4);
    assert_eq!(div_golden(DivOp::Divw, 5, 0, 64), u64::MAX);
    assert_eq!(
        div_golden(DivOp::Remw, 0xffff_ffff, 0, 64),
        0xffff_ffff_ffff_ffff
    );
    assert_eq!(div_golden(DivOp::Div, 1 << 63, u64::MAX, 64), 1 << 63);
    assert_eq!(div_golden(DivOp::Rem, 1 << 63, u64::MAX, 64), 0);
    assert_eq!(
        div_golden(DivOp::Divw, 0x8000_0000, 0xffff_ffff, 64),
        0xffff_ffff_8000_0000
    );
    // Latency extremes.
    assert_eq!(
        serdiv_latency::<64>(DivOp::Div, Bits::from_u64(1 << 63), Bits::from_u64(1)),
        65
    );
    assert_eq!(
        serdiv_latency::<64>(DivOp::Divu, Bits::from_u64(u64::MAX), Bits::from_u64(1)),
        65
    );
    assert_eq!(
        serdiv_latency::<64>(DivOp::Div, Bits::from_u64(5), Bits::from_u64(0)),
        1
    );
    assert_eq!(
        serdiv_latency::<64>(DivOp::Divw, Bits::from_u64(0x8000_0000), Bits::from_u64(1)),
        33
    );
    assert_eq!(h.run_one(DivOp::Div, 1 << 63, 1, 1), 65);
    assert_eq!(h.run_one(DivOp::Divw, 0x8000_0000, 1, 2), 33);
}

#[test]
fn serdiv_golden_random_64_32() {
    let mut h = DivH::<64>::new(None);
    let mut rng = Lcg(0xd17);
    for i in 0..220 {
        let op = DIV_OPS[rng.below(8) as usize];
        let (a, b) = match rng.below(4) {
            0 => (rng.next(), rng.next() % 1000),
            1 => (rng.next() % (1 << 20), rng.next() % (1 << 10) + 1),
            2 => (rng.next(), rng.next()),
            _ => (rng.next() % (1 << 33), rng.next() % (1 << 32)),
        };
        h.run_one(op, a, b, (i & 15) as u8);
    }
    let mut h32 = DivH::<32>::new(None);
    for i in 0..160 {
        let op = DIV_OPS[rng.below(8) as usize];
        let (a, b) = match rng.below(3) {
            0 => (rng.next() & mask(32), rng.next() % 100),
            1 => (rng.next() % (1 << 16), rng.next() % (1 << 8) + 1),
            _ => (rng.next() & mask(32), rng.next() & mask(32)),
        };
        h32.run_one(op, a, b, (i & 15) as u8);
    }
}

#[test]
fn serdiv_stall_hold_and_ready() {
    let mut h = DivH::<64>::new(None);
    // take_result not ready before any issue.
    let mut took = true;
    let take = &mut h.take;
    h.sim.tick_with(|| took = take.try_call(()).is_some());
    assert!(!took);
    // Issue a division; while busy issue/in_ready/take not ready.
    let (op, a, b) = (DivOp::Divu, 1_000_000u64, 7u64);
    let lat = serdiv_latency::<64>(op, Bits::from_u64(a), Bits::from_u64(b));
    let issue = &mut h.issue;
    h.sim.tick_with(|| {
        assert!(issue.try_call(DivH::<64>::req(op, a, b, 5)).is_some());
    });
    for k in 1..lat {
        let (issue, in_ready, out_valid, take) =
            (&mut h.issue, &mut h.in_ready, &mut h.out_valid, &mut h.take);
        h.sim.tick_with(|| {
            assert!(!in_ready.try_call(()).unwrap(), "ready while busy k={k}");
            assert!(
                issue.try_call(DivH::<64>::req(op, 1, 1, 0)).is_none(),
                "issue accepted while busy k={k}"
            );
            assert!(!out_valid.try_call(()).unwrap(), "early out_valid k={k}");
            assert!(take.try_call(()).is_none(), "take ready early k={k}");
        });
    }
    // Result cycle: stall 3 cycles, result held stable, then take.
    let exp = div_golden(op, a, b, 64);
    for _ in 0..3 {
        let (out_valid, result, id_out, in_ready) =
            (&mut h.out_valid, &mut h.result, &mut h.id_out, &mut h.in_ready);
        h.sim.tick_with(|| {
            assert!(out_valid.try_call(()).unwrap());
            assert_eq!(result.try_call(()).unwrap().to_u64(), exp);
            assert_eq!(id_out.try_call(()).unwrap().to_u64(), 5);
            assert!(!in_ready.try_call(()).unwrap());
        });
    }
    let (out_valid, take) = (&mut h.out_valid, &mut h.take);
    h.sim.tick_with(|| {
        assert!(out_valid.try_call(()).unwrap());
        assert!(take.try_call(()).is_some());
    });
    // Idle next cycle: ready, no out_valid; next issue accepted.
    let (in_ready, out_valid) = (&mut h.in_ready, &mut h.out_valid);
    h.sim.tick_with(|| {
        assert!(in_ready.try_call(()).unwrap());
        assert!(!out_valid.try_call(()).unwrap());
    });
    h.run_one(DivOp::Remu, 100, 7, 6);
}

#[test]
fn serdiv_flush() {
    let mut h = DivH::<64>::new(None);
    // Flush mid-divide: abandoned, idle next cycle, no result.
    let issue = &mut h.issue;
    h.sim.tick_with(|| {
        assert!(issue
            .try_call(DivH::<64>::req(DivOp::Divu, u64::MAX, 3, 1))
            .is_some());
    });
    h.sim.tick();
    h.sim.tick();
    let flush = &mut h.flush;
    h.sim.tick_with(|| assert!(flush.try_call(()).is_some()));
    for _ in 0..4 {
        let (in_ready, out_valid) = (&mut h.in_ready, &mut h.out_valid);
        h.sim.tick_with(|| {
            assert!(in_ready.try_call(()).unwrap());
            assert!(!out_valid.try_call(()).unwrap());
        });
    }
    // Flush presented before issue in the same cycle: issue not ready.
    let (flush, issue) = (&mut h.flush, &mut h.issue);
    h.sim.tick_with(|| {
        assert!(flush.try_call(()).is_some());
        assert!(issue
            .try_call(DivH::<64>::req(DivOp::Divu, 100, 7, 2))
            .is_none());
    });
    h.sim.tick();
    h.run_one(DivOp::Divu, 100, 7, 2);
    // Issue then flush in the same cycle: accepted-then-dropped.
    let (issue, flush) = (&mut h.issue, &mut h.flush);
    h.sim.tick_with(|| {
        assert!(issue
            .try_call(DivH::<64>::req(DivOp::Divu, 100, 7, 3))
            .is_some());
        assert!(flush.try_call(()).is_some());
    });
    for _ in 0..3 {
        let (in_ready, out_valid) = (&mut h.in_ready, &mut h.out_valid);
        h.sim.tick_with(|| {
            assert!(in_ready.try_call(()).unwrap());
            assert!(!out_valid.try_call(()).unwrap());
        });
    }
    // Flush in the result cycle: result still presented that cycle.
    let issue = &mut h.issue;
    h.sim.tick_with(|| {
        assert!(issue
            .try_call(DivH::<64>::req(DivOp::Divu, 5, 0, 4))
            .is_some());
    });
    let (out_valid, result, flush) = (&mut h.out_valid, &mut h.result, &mut h.flush);
    h.sim.tick_with(|| {
        assert!(out_valid.try_call(()).unwrap());
        assert_eq!(result.try_call(()).unwrap().to_u64(), u64::MAX);
        assert!(flush.try_call(()).is_some());
    });
    let (in_ready, out_valid) = (&mut h.in_ready, &mut h.out_valid);
    h.sim.tick_with(|| {
        assert!(in_ready.try_call(()).unwrap());
        assert!(!out_valid.try_call(()).unwrap());
    });
    // Flush while idle is a no-op.
    let flush = &mut h.flush;
    h.sim.tick_with(|| assert!(flush.try_call(()).is_some()));
    h.run_one(DivOp::Div, u64::MAX - 99, 7, 5);
}

// ---------------- replay vs original SV ----------------

fn mul_op_of(op: u8) -> MulOp {
    MUL_OPS[op as usize]
}
fn div_op_of(op: u8) -> DivOp {
    // ariane_pkg fu_op order: DIV, DIVU, DIVW, DIVUW, REM, REMU, REMW, REMUW
    match op {
        8 => DivOp::Div,
        9 => DivOp::Divu,
        10 => DivOp::Divw,
        11 => DivOp::Divuw,
        12 => DivOp::Rem,
        13 => DivOp::Remu,
        14 => DivOp::Remw,
        _ => DivOp::Remuw,
    }
}

#[test]
fn replay_mult64() {
    // Compose MultiplierCL + SerDivCL with the mult.sv wrapper
    // arbitration: multiplier result takes precedence, divider
    // result held (take presented only when no multiplier
    // result), flush gates both issue paths.
    let mut sim = Sim::new();
    let mul = sim.add(MultiplierCL::<64, 4>::construct());
    let div = sim.add(SerDivCL::<64, 4>::construct());
    let mut mul_issue: Caller<MulReq<64, 4>, ()> = Caller::unbound();
    let mut mul_valid: Caller<(), bool> = Caller::unbound();
    let mut mul_result: Caller<(), Bits<64>> = Caller::unbound();
    let mut mul_id: Caller<(), Bits<4>> = Caller::unbound();
    let mut div_issue: Caller<DivReq<64, 4>, ()> = Caller::unbound();
    let mut div_flush: Caller<(), ()> = Caller::unbound();
    let mut div_take: Caller<(), ()> = Caller::unbound();
    let mut div_ready: Caller<(), bool> = Caller::unbound();
    let mut div_valid: Caller<(), bool> = Caller::unbound();
    let mut div_result: Caller<(), Bits<64>> = Caller::unbound();
    let mut div_id: Caller<(), Bits<4>> = Caller::unbound();
    bind(&mut mul_issue, &mul, MultiplierCL::issue_ref());
    bind(&mut mul_valid, &mul, MultiplierCL::valid_ref());
    bind(&mut mul_result, &mul, MultiplierCL::result_ref());
    bind(&mut mul_id, &mul, MultiplierCL::trans_id_ref());
    bind(&mut div_issue, &div, SerDivCL::issue_ref());
    bind(&mut div_flush, &div, SerDivCL::flush_ref());
    bind(&mut div_take, &div, SerDivCL::take_result_ref());
    bind(&mut div_ready, &div, SerDivCL::in_ready_ref());
    bind(&mut div_valid, &div, SerDivCL::out_valid_ref());
    bind(&mut div_result, &div, SerDivCL::result_ref());
    bind(&mut div_id, &div, SerDivCL::id_out_ref());
    sim.declare_external(&mul_issue);
    sim.declare_external(&mul_valid);
    sim.declare_external(&mul_result);
    sim.declare_external(&mul_id);
    sim.declare_external(&div_issue);
    sim.declare_external(&div_flush);
    sim.declare_external(&div_take);
    sim.declare_external(&div_ready);
    sim.declare_external(&div_valid);
    sim.declare_external(&div_result);
    sim.declare_external(&div_id);
    sim.elaborate().expect("elaborate");

    let mut cycle = 0u64;
    for &(valid, flush, op, a, b, id, exp_valid, exp_ready, exp_result, exp_id, repeat) in
        MULT64_REPLAY
    {
        for _ in 0..repeat {
            let mut obs = None;
            sim.tick_with(|| {
                let mv = mul_valid.try_call(()).unwrap();
                let dv = div_valid.try_call(()).unwrap();
                let idle = div_ready.try_call(()).unwrap();
                let (res, rid) = if mv {
                    (
                        mul_result.try_call(()).unwrap().to_u64(),
                        mul_id.try_call(()).unwrap().to_u64(),
                    )
                } else {
                    (
                        div_result.try_call(()).unwrap().to_u64(),
                        div_id.try_call(()).unwrap().to_u64(),
                    )
                };
                obs = Some((mv || dv, res, rid, idle));
                // Present this cycle's wires.
                if flush {
                    assert!(div_flush.try_call(()).is_some());
                }
                if valid && !flush {
                    if op < 8 {
                        assert!(
                            mul_issue
                                .try_call(MulH::<64>::req(mul_op_of(op), a, b, id))
                                .is_some(),
                            "cycle {cycle} mul issue"
                        );
                    } else {
                        assert!(
                            div_issue
                                .try_call(DivH::<64>::req(div_op_of(op), a, b, id))
                                .is_some(),
                            "cycle {cycle} div issue"
                        );
                    }
                }
                if dv && !mv {
                    assert!(div_take.try_call(()).is_some(), "cycle {cycle} take");
                }
            });
            let (v, res, rid, idle) = obs.unwrap();
            assert_eq!(v, exp_valid, "cycle {cycle} valid");
            if exp_valid {
                assert_eq!(res, exp_result, "cycle {cycle} result");
                assert_eq!(rid, exp_id as u64, "cycle {cycle} id");
            }
            // mult_ready_o = serdiv in_rdy_o (STABLE_HANDSHAKE=0):
            // idle and no division presented this cycle.
            let exp_idle = exp_ready || (valid && !flush && op >= 8);
            assert_eq!(idle, exp_idle, "cycle {cycle} ready");
            cycle += 1;
        }
    }
}

fn replay_serdiv<const WIDTH: usize>(
    rows: &[(bool, bool, bool, u8, u64, u64, u8, bool, bool, u64, u8, u16)],
) {
    let mut h = DivH::<WIDTH>::new(None);
    let mut cycle = 0u64;
    for &(valid, flush, out_rdy, opcode, a, b, id, exp_in_rdy, exp_out_vld, exp_res, exp_id, repeat) in
        rows
    {
        for _ in 0..repeat {
            let op = match opcode {
                0 => DivOp::Divu,
                1 => DivOp::Div,
                2 => DivOp::Remu,
                _ => DivOp::Rem,
            };
            let mut obs = None;
            let mut issue_accepted = None;
            let (issue, flush_c, take, in_ready, out_valid, result, id_out) = (
                &mut h.issue,
                &mut h.flush,
                &mut h.take,
                &mut h.in_ready,
                &mut h.out_valid,
                &mut h.result,
                &mut h.id_out,
            );
            h.sim.tick_with(|| {
                obs = Some((
                    in_ready.try_call(()).unwrap(),
                    out_valid.try_call(()).unwrap(),
                    result.try_call(()).unwrap().to_u64(),
                    id_out.try_call(()).unwrap().to_u64(),
                ));
                if flush {
                    assert!(flush_c.try_call(()).is_some());
                }
                if valid {
                    issue_accepted =
                        Some(issue.try_call(DivH::<WIDTH>::req(op, a, b, id)).is_some());
                }
                if out_rdy && obs.unwrap().1 {
                    assert!(take.try_call(()).is_some(), "cycle {cycle} take");
                }
            });
            let (idle, ov, res, rid) = obs.unwrap();
            // in_rdy_o (STABLE_HANDSHAKE=0) = idle && !in_vld_i.
            assert_eq!(idle && !valid, exp_in_rdy, "cycle {cycle} in_rdy");
            assert_eq!(ov, exp_out_vld, "cycle {cycle} out_vld");
            if exp_out_vld {
                assert_eq!(res, exp_res & mask(WIDTH as u32), "cycle {cycle} res");
                assert_eq!(rid, exp_id as u64, "cycle {cycle} id");
            }
            if let Some(acc) = issue_accepted {
                assert_eq!(acc, idle && !flush, "cycle {cycle} accept");
            }
            cycle += 1;
        }
    }
}

#[test]
fn replay_serdiv64() {
    replay_serdiv::<64>(SERDIV64_REPLAY);
}

#[test]
fn replay_serdiv32() {
    replay_serdiv::<32>(SERDIV32_REPLAY);
}

#[test]
fn replay_mul32() {
    let mut h = MulH::<32>::new(None);
    let mut cycle = 0u64;
    for &(valid, op, a, b, id, exp_valid, exp_result, exp_id, repeat) in MUL32_REPLAY {
        for _ in 0..repeat {
            let mut obs = None;
            let (issue, valid_c, result, trans_id) =
                (&mut h.issue, &mut h.valid, &mut h.result, &mut h.trans_id);
            h.sim.tick_with(|| {
                obs = Some((
                    valid_c.try_call(()).unwrap(),
                    result.try_call(()).unwrap().to_u64(),
                    trans_id.try_call(()).unwrap().to_u64(),
                ));
                if valid {
                    assert!(issue
                        .try_call(MulH::<32>::req(mul_op_of(op), a as u64, b as u64, id))
                        .is_some());
                }
            });
            let (v, res, rid) = obs.unwrap();
            assert_eq!(v, exp_valid, "cycle {cycle} valid");
            if exp_valid {
                assert_eq!(res, exp_result as u64, "cycle {cycle} result");
                assert_eq!(rid, exp_id as u64, "cycle {cycle} id");
            }
            cycle += 1;
        }
    }
}

// ---------------- sched-seed invariance ----------------

#[test]
fn sched_seed_invariant() {
    let run = |seed: Option<u64>| -> Vec<(bool, u64, bool, u64)> {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let mul = sim.add(MultiplierCL::<64, 4>::construct());
        let div = sim.add(SerDivCL::<64, 4>::construct());
        let mut mul_issue: Caller<MulReq<64, 4>, ()> = Caller::unbound();
        let mut mul_valid: Caller<(), bool> = Caller::unbound();
        let mut mul_result: Caller<(), Bits<64>> = Caller::unbound();
        let mut div_issue: Caller<DivReq<64, 4>, ()> = Caller::unbound();
        let mut div_take: Caller<(), ()> = Caller::unbound();
        let mut div_valid: Caller<(), bool> = Caller::unbound();
        let mut div_result: Caller<(), Bits<64>> = Caller::unbound();
        bind(&mut mul_issue, &mul, MultiplierCL::issue_ref());
        bind(&mut mul_valid, &mul, MultiplierCL::valid_ref());
        bind(&mut mul_result, &mul, MultiplierCL::result_ref());
        bind(&mut div_issue, &div, SerDivCL::issue_ref());
        bind(&mut div_take, &div, SerDivCL::take_result_ref());
        bind(&mut div_valid, &div, SerDivCL::out_valid_ref());
        bind(&mut div_result, &div, SerDivCL::result_ref());
        sim.declare_external(&mul_issue);
        sim.declare_external(&mul_valid);
        sim.declare_external(&mul_result);
        sim.declare_external(&div_issue);
        sim.declare_external(&div_take);
        sim.declare_external(&div_valid);
        sim.declare_external(&div_result);
        sim.elaborate().expect("elaborate");
        let mut log = Vec::new();
        let mut rng = Lcg(99);
        for cycle in 0..160u64 {
            let mut obs = None;
            sim.tick_with(|| {
                let mv = mul_valid.try_call(()).unwrap();
                let mr = mul_result.try_call(()).unwrap().to_u64();
                let dv = div_valid.try_call(()).unwrap();
                let dr = div_result.try_call(()).unwrap().to_u64();
                obs = Some((mv, mr, dv, dr));
                if cycle % 3 == 0 {
                    let _ = mul_issue.try_call(MulH::<64>::req(
                        MUL_OPS[(cycle % 8) as usize],
                        rng.next(),
                        rng.next(),
                        1,
                    ));
                }
                if cycle == 0 {
                    let _ = div_issue.try_call(DivH::<64>::req(DivOp::Div, 1 << 62, 12345, 2));
                }
                if dv {
                    let _ = div_take.try_call(());
                }
            });
            log.push(obs.unwrap());
        }
        log
    };
    let base = run(None);
    for seed in [Some(42), Some(7), Some(12345)] {
        assert_eq!(run(seed), base, "seed {seed:?}");
    }
}

// ---------------- replay vectors (original SV, Verilator) ----------------
// Generated from the unmodified CVA6 mult.sv / multiplier.sv /
// serdiv.sv (harness stubs only for config_pkg/ariane_pkg types
// and the lzc leaf), directed corners + seeded random stimulus,
// per-cycle expected outputs; idle wait cycles run-length
// compressed (repeat). Op encoding is the ariane_pkg fu_op
// order MUL..REMUW; serdiv opcode is {rem, signed}.
// (valid, flush, op, a, b, id, exp_valid, exp_ready, exp_result, exp_id, repeat)
const MULT64_REPLAY: &[(bool, bool, u8, u64, u64, u8, bool, bool, u64, u8, u16)] = &[
    (true, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 0, 1),
    (true, false, 0, 0x0000000000000001, 0xfffffffffffffffe, 1, true, true, 0x0000000000000000, 0, 1),
    (true, false, 0, 0x0000000000000002, 0x123456789abcdef0, 2, true, true, 0xfffffffffffffffe, 1, 1),
    (true, false, 0, 0x0000000000000003, 0x000000003b9ac9c1, 3, true, true, 0x2468acf13579bde0, 2, 1),
    (true, false, 0, 0x0000000000000007, 0xffffffffffffffff, 4, true, true, 0x00000000b2d05d43, 3, 1),
    (true, false, 0, 0x000000000000000a, 0x00000000fffffffe, 5, true, true, 0xfffffffffffffff9, 4, 1),
    (true, false, 0, 0xffffffffffffffff, 0x00000000000f4240, 6, true, true, 0x00000009ffffffec, 5, 1),
    (true, false, 0, 0xfffffffffffffffe, 0x000000000000000a, 7, true, true, 0xfffffffffff0bdc0, 6, 1),
    (true, false, 0, 0x8000000000000000, 0x000000007fffffff, 8, true, true, 0xffffffffffffffec, 7, 1),
    (true, false, 0, 0x7fffffffffffffff, 0xffffffffffff0000, 9, true, true, 0x8000000000000000, 8, 1),
    (true, false, 0, 0x0000000080000000, 0x0000000000000007, 10, true, true, 0x0000000000010000, 9, 1),
    (true, false, 0, 0x00000000ffffffff, 0x00000000ffffffff, 11, true, true, 0x0000000380000000, 10, 1),
    (true, false, 0, 0x000000007fffffff, 0x00000000ffffffff, 12, true, true, 0xfffffffe00000001, 11, 1),
    (true, false, 0, 0x00000000fffffffe, 0x0000000000000003, 13, true, true, 0x7ffffffe80000001, 12, 1),
    (true, false, 0, 0x123456789abcdef0, 0x0000000080000000, 14, true, true, 0x00000002fffffffa, 13, 1),
    (true, false, 0, 0xaaaaaaaaaaaaaaaa, 0x0000000100000000, 15, true, true, 0x4d5e6f7800000000, 14, 1),
    (true, false, 0, 0x5555555555555555, 0x0000000000000002, 0, true, true, 0xaaaaaaaa00000000, 15, 1),
    (true, false, 0, 0x0000000100000000, 0x7fffffffffffffff, 1, true, true, 0xaaaaaaaaaaaaaaaa, 0, 1),
    (true, false, 0, 0x00000000ffffffff, 0x5555555555555555, 2, true, true, 0xffffffff00000000, 1, 1),
    (true, false, 0, 0xffffffffffff0000, 0x0000000000000001, 3, true, true, 0xffffffffaaaaaaab, 2, 1),
    (true, false, 0, 0x00000000000f4240, 0x8000000000000000, 4, true, true, 0xffffffffffff0000, 3, 1),
    (true, false, 0, 0x000000003b9ac9c1, 0xaaaaaaaaaaaaaaaa, 5, true, true, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, true, 0xaaaaaaaa82ee242a, 5, 1),
    (true, false, 1, 0x0000000000000000, 0x0000000000000001, 7, false, true, 0x0000000000000000, 0, 1),
    (true, false, 1, 0x0000000000000001, 0x8000000000000000, 8, true, true, 0x0000000000000000, 7, 1),
    (true, false, 1, 0x0000000000000002, 0xaaaaaaaaaaaaaaaa, 9, true, true, 0xffffffffffffffff, 8, 1),
    (true, false, 1, 0x0000000000000003, 0x0000000000000000, 10, true, true, 0xffffffffffffffff, 9, 1),
    (true, false, 1, 0x0000000000000007, 0xfffffffffffffffe, 11, true, true, 0x0000000000000000, 10, 1),
    (true, false, 1, 0x000000000000000a, 0x123456789abcdef0, 12, true, true, 0xffffffffffffffff, 11, 1),
    (true, false, 1, 0xffffffffffffffff, 0x000000003b9ac9c1, 13, true, true, 0x0000000000000000, 12, 1),
    (true, false, 1, 0xfffffffffffffffe, 0xffffffffffffffff, 14, true, true, 0xffffffffffffffff, 13, 1),
    (true, false, 1, 0x8000000000000000, 0x00000000fffffffe, 15, true, true, 0x0000000000000000, 14, 1),
    (true, false, 1, 0x7fffffffffffffff, 0x00000000000f4240, 0, true, true, 0xffffffff80000001, 15, 1),
    (true, false, 1, 0x0000000080000000, 0x000000000000000a, 1, true, true, 0x000000000007a11f, 0, 1),
    (true, false, 1, 0x00000000ffffffff, 0x000000007fffffff, 2, true, true, 0x0000000000000000, 1, 1),
    (true, false, 1, 0x000000007fffffff, 0xffffffffffff0000, 3, true, true, 0x0000000000000000, 2, 1),
    (true, false, 1, 0x00000000fffffffe, 0x0000000000000007, 4, true, true, 0xffffffffffffffff, 3, 1),
    (true, false, 1, 0x123456789abcdef0, 0x00000000ffffffff, 5, true, true, 0x0000000000000000, 4, 1),
    (true, false, 1, 0xaaaaaaaaaaaaaaaa, 0x00000000ffffffff, 6, true, true, 0x0000000012345678, 5, 1),
    (true, false, 1, 0x5555555555555555, 0x0000000000000003, 7, true, true, 0xffffffffaaaaaaaa, 6, 1),
    (true, false, 1, 0x0000000100000000, 0x0000000080000000, 8, true, true, 0x0000000000000000, 7, 1),
    (true, false, 1, 0x00000000ffffffff, 0x0000000100000000, 9, true, true, 0x0000000000000000, 8, 1),
    (true, false, 1, 0xffffffffffff0000, 0x0000000000000002, 10, true, true, 0x0000000000000000, 9, 1),
    (true, false, 1, 0x00000000000f4240, 0x7fffffffffffffff, 11, true, true, 0xffffffffffffffff, 10, 1),
    (true, false, 1, 0x000000003b9ac9c1, 0x5555555555555555, 12, true, true, 0x000000000007a11f, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, true, 0x0000000013de4340, 12, 1),
    (true, false, 2, 0x0000000000000000, 0x0000000000000002, 14, false, true, 0x0000000000000000, 0, 1),
    (true, false, 2, 0x0000000000000001, 0x7fffffffffffffff, 15, true, true, 0x0000000000000000, 14, 1),
    (true, false, 2, 0x0000000000000002, 0x5555555555555555, 0, true, true, 0x0000000000000000, 15, 1),
    (true, false, 2, 0x0000000000000003, 0x0000000000000001, 1, true, true, 0x0000000000000000, 0, 1),
    (true, false, 2, 0x0000000000000007, 0x8000000000000000, 2, true, true, 0x0000000000000000, 1, 1),
    (true, false, 2, 0x000000000000000a, 0xaaaaaaaaaaaaaaaa, 3, true, true, 0x0000000000000003, 2, 1),
    (true, false, 2, 0xffffffffffffffff, 0x0000000000000000, 4, true, true, 0x0000000000000006, 3, 1),
    (true, false, 2, 0xfffffffffffffffe, 0xfffffffffffffffe, 5, true, true, 0x0000000000000000, 4, 1),
    (true, false, 2, 0x8000000000000000, 0x123456789abcdef0, 6, true, true, 0xfffffffffffffffe, 5, 1),
    (true, false, 2, 0x7fffffffffffffff, 0x000000003b9ac9c1, 7, true, true, 0xf6e5d4c3b2a19088, 6, 1),
    (true, false, 2, 0x0000000080000000, 0xffffffffffffffff, 8, true, true, 0x000000001dcd64e0, 7, 1),
    (true, false, 2, 0x00000000ffffffff, 0x00000000fffffffe, 9, true, true, 0x000000007fffffff, 8, 1),
    (true, false, 2, 0x000000007fffffff, 0x00000000000f4240, 10, true, true, 0x0000000000000000, 9, 1),
    (true, false, 2, 0x00000000fffffffe, 0x000000000000000a, 11, true, true, 0x0000000000000000, 10, 1),
    (true, false, 2, 0x123456789abcdef0, 0x000000007fffffff, 12, true, true, 0x0000000000000000, 11, 1),
    (true, false, 2, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000, 13, true, true, 0x00000000091a2b3c, 12, 1),
    (true, false, 2, 0x5555555555555555, 0x0000000000000007, 14, true, true, 0xaaaaaaaaaaaaffff, 13, 1),
    (true, false, 2, 0x0000000100000000, 0x00000000ffffffff, 15, true, true, 0x0000000000000002, 14, 1),
    (true, false, 2, 0x00000000ffffffff, 0x00000000ffffffff, 0, true, true, 0x0000000000000000, 15, 1),
    (true, false, 2, 0xffffffffffff0000, 0x0000000000000003, 1, true, true, 0x0000000000000000, 0, 1),
    (true, false, 2, 0x00000000000f4240, 0x0000000080000000, 2, true, true, 0xffffffffffffffff, 1, 1),
    (true, false, 2, 0x000000003b9ac9c1, 0x0000000100000000, 3, true, true, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, true, 0x0000000000000000, 3, 1),
    (true, false, 3, 0x0000000000000000, 0x0000000000000003, 5, false, true, 0x0000000000000000, 0, 1),
    (true, false, 3, 0x0000000000000001, 0x0000000080000000, 6, true, true, 0x0000000000000000, 5, 1),
    (true, false, 3, 0x0000000000000002, 0x0000000100000000, 7, true, true, 0x0000000000000000, 6, 1),
    (true, false, 3, 0x0000000000000003, 0x0000000000000002, 8, true, true, 0x0000000000000000, 7, 1),
    (true, false, 3, 0x0000000000000007, 0x7fffffffffffffff, 9, true, true, 0x0000000000000000, 8, 1),
    (true, false, 3, 0x000000000000000a, 0x5555555555555555, 10, true, true, 0x0000000000000003, 9, 1),
    (true, false, 3, 0xffffffffffffffff, 0x0000000000000001, 11, true, true, 0x0000000000000003, 10, 1),
    (true, false, 3, 0xfffffffffffffffe, 0x8000000000000000, 12, true, true, 0x0000000000000000, 11, 1),
    (true, false, 3, 0x8000000000000000, 0xaaaaaaaaaaaaaaaa, 13, true, true, 0x7fffffffffffffff, 12, 1),
    (true, false, 3, 0x7fffffffffffffff, 0x0000000000000000, 14, true, true, 0x5555555555555555, 13, 1),
    (true, false, 3, 0x0000000080000000, 0xfffffffffffffffe, 15, true, true, 0x0000000000000000, 14, 1),
    (true, false, 3, 0x00000000ffffffff, 0x123456789abcdef0, 0, true, true, 0x000000007fffffff, 15, 1),
    (true, false, 3, 0x000000007fffffff, 0x000000003b9ac9c1, 1, true, true, 0x0000000012345678, 0, 1),
    (true, false, 3, 0x00000000fffffffe, 0xffffffffffffffff, 2, true, true, 0x0000000000000000, 1, 1),
    (true, false, 3, 0x123456789abcdef0, 0x00000000fffffffe, 3, true, true, 0x00000000fffffffd, 2, 1),
    (true, false, 3, 0xaaaaaaaaaaaaaaaa, 0x00000000000f4240, 4, true, true, 0x0000000012345678, 3, 1),
    (true, false, 3, 0x5555555555555555, 0x000000000000000a, 5, true, true, 0x00000000000a2c2a, 4, 1),
    (true, false, 3, 0x0000000100000000, 0x000000007fffffff, 6, true, true, 0x0000000000000003, 5, 1),
    (true, false, 3, 0x00000000ffffffff, 0xffffffffffff0000, 7, true, true, 0x0000000000000000, 6, 1),
    (true, false, 3, 0xffffffffffff0000, 0x0000000000000007, 8, true, true, 0x00000000fffffffe, 7, 1),
    (true, false, 3, 0x00000000000f4240, 0x00000000ffffffff, 9, true, true, 0x0000000000000006, 8, 1),
    (true, false, 3, 0x000000003b9ac9c1, 0x00000000ffffffff, 10, true, true, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, true, 0x0000000000000000, 10, 1),
    (true, false, 4, 0x0000000000000000, 0x0000000000000007, 12, false, true, 0x0000000000000000, 0, 1),
    (true, false, 4, 0x0000000000000001, 0x00000000ffffffff, 13, true, true, 0x0000000000000000, 12, 1),
    (true, false, 4, 0x0000000000000002, 0x00000000ffffffff, 14, true, true, 0xffffffffffffffff, 13, 1),
    (true, false, 4, 0x0000000000000003, 0x0000000000000003, 15, true, true, 0xfffffffffffffffe, 14, 1),
    (true, false, 4, 0x0000000000000007, 0x0000000080000000, 0, true, true, 0x0000000000000009, 15, 1),
    (true, false, 4, 0x000000000000000a, 0x0000000100000000, 1, true, true, 0xffffffff80000000, 0, 1),
    (true, false, 4, 0xffffffffffffffff, 0x0000000000000002, 2, true, true, 0x0000000000000000, 1, 1),
    (true, false, 4, 0xfffffffffffffffe, 0x7fffffffffffffff, 3, true, true, 0xfffffffffffffffe, 2, 1),
    (true, false, 4, 0x8000000000000000, 0x5555555555555555, 4, true, true, 0x0000000000000002, 3, 1),
    (true, false, 4, 0x7fffffffffffffff, 0x0000000000000001, 5, true, true, 0x0000000000000000, 4, 1),
    (true, false, 4, 0x0000000080000000, 0x8000000000000000, 6, true, true, 0xffffffffffffffff, 5, 1),
    (true, false, 4, 0x00000000ffffffff, 0xaaaaaaaaaaaaaaaa, 7, true, true, 0x0000000000000000, 6, 1),
    (true, false, 4, 0x000000007fffffff, 0x0000000000000000, 8, true, true, 0x0000000055555556, 7, 1),
    (true, false, 4, 0x00000000fffffffe, 0xfffffffffffffffe, 9, true, true, 0x0000000000000000, 8, 1),
    (true, false, 4, 0x123456789abcdef0, 0x123456789abcdef0, 10, true, true, 0x0000000000000004, 9, 1),
    (true, false, 4, 0xaaaaaaaaaaaaaaaa, 0x000000003b9ac9c1, 11, true, true, 0xfffffffff2a52100, 10, 1),
    (true, false, 4, 0x5555555555555555, 0xffffffffffffffff, 12, true, true, 0xffffffff82ee242a, 11, 1),
    (true, false, 4, 0x0000000100000000, 0x00000000fffffffe, 13, true, true, 0xffffffffaaaaaaab, 12, 1),
    (true, false, 4, 0x00000000ffffffff, 0x00000000000f4240, 14, true, true, 0x0000000000000000, 13, 1),
    (true, false, 4, 0xffffffffffff0000, 0x000000000000000a, 15, true, true, 0xfffffffffff0bdc0, 14, 1),
    (true, false, 4, 0x00000000000f4240, 0x000000007fffffff, 0, true, true, 0xfffffffffff60000, 15, 1),
    (true, false, 4, 0x000000003b9ac9c1, 0xffffffffffff0000, 1, true, true, 0xfffffffffff0bdc0, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, true, 0x00000000363f0000, 1, 1),
    (true, false, 5, 0x0000000000000000, 0x000000000000000a, 3, false, true, 0x0000000000000000, 0, 1),
    (true, false, 5, 0x0000000000000001, 0x000000007fffffff, 4, true, true, 0x0000000000000000, 3, 1),
    (true, false, 5, 0x0000000000000002, 0xffffffffffff0000, 5, true, true, 0x000000007fffffff, 4, 1),
    (true, false, 5, 0x0000000000000003, 0x0000000000000007, 6, true, true, 0xfffffffffffe0000, 5, 1),
    (true, false, 5, 0x0000000000000007, 0x00000000ffffffff, 7, true, true, 0x0000000000000009, 6, 1),
    (true, false, 5, 0x000000000000000a, 0x00000000ffffffff, 8, true, true, 0x00000002fffffffd, 7, 1),
    (true, false, 5, 0xffffffffffffffff, 0x0000000000000003, 9, true, true, 0x0000000600000006, 8, 1),
    (true, false, 5, 0xfffffffffffffffe, 0x0000000080000000, 10, true, true, 0x0000000000000001, 9, 1),
    (true, false, 5, 0x8000000000000000, 0x0000000100000000, 11, true, true, 0xffffffff00000000, 10, 1),
    (true, false, 5, 0x7fffffffffffffff, 0x0000000000000002, 12, true, true, 0x0000000000000000, 11, 1),
    (true, false, 5, 0x0000000080000000, 0x7fffffffffffffff, 13, true, true, 0xfffffffffffffffe, 12, 1),
    (true, false, 5, 0x00000000ffffffff, 0x5555555555555555, 14, true, true, 0xffffffff80000000, 13, 1),
    (true, false, 5, 0x000000007fffffff, 0x0000000000000001, 15, true, true, 0x0000000033333333, 14, 1),
    (true, false, 5, 0x00000000fffffffe, 0x8000000000000000, 0, true, true, 0x000000007fffffff, 15, 1),
    (true, false, 5, 0x123456789abcdef0, 0xaaaaaaaaaaaaaaaa, 1, true, true, 0x0000000000000000, 0, 1),
    (true, false, 5, 0xaaaaaaaaaaaaaaaa, 0x0000000000000000, 2, true, true, 0x0be289650ee78c60, 1, 1),
    (true, false, 5, 0x5555555555555555, 0xfffffffffffffffe, 3, true, true, 0x0000000000000000, 2, 1),
    (true, false, 5, 0x0000000100000000, 0x123456789abcdef0, 4, true, true, 0x6666666666666666, 3, 1),
    (true, false, 5, 0x00000000ffffffff, 0x000000003b9ac9c1, 5, true, true, 0x9abcdef000000000, 4, 1),
    (true, false, 5, 0xffffffffffff0000, 0xffffffffffffffff, 6, true, true, 0x1689b8bf1689b8bf, 5, 1),
    (true, false, 5, 0x00000000000f4240, 0x00000000fffffffe, 7, true, true, 0x5555555555550000, 6, 1),
    (true, false, 5, 0x000000003b9ac9c1, 0x00000000000f4240, 8, true, true, 0x00053e3ffff58380, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, true, 0x0001708d521eb240, 8, 1),
    (true, false, 6, 0x0000000000000000, 0xffffffffffffffff, 10, false, true, 0x0000000000000000, 0, 1),
    (true, false, 6, 0x0000000000000001, 0x00000000fffffffe, 11, true, true, 0x0000000000000000, 10, 1),
    (true, false, 6, 0x0000000000000002, 0x00000000000f4240, 12, true, true, 0x0000000000000000, 11, 1),
    (true, false, 6, 0x0000000000000003, 0x000000000000000a, 13, true, true, 0x0000000000000000, 12, 1),
    (true, false, 6, 0x0000000000000007, 0x000000007fffffff, 14, true, true, 0x0000000000000000, 13, 1),
    (true, false, 6, 0x000000000000000a, 0xffffffffffff0000, 15, true, true, 0x0000000000000000, 14, 1),
    (true, false, 6, 0xffffffffffffffff, 0x0000000000000007, 0, true, true, 0x0000000000000006, 15, 1),
    (true, false, 6, 0xfffffffffffffffe, 0x00000000ffffffff, 1, true, true, 0x0000000000000002, 0, 1),
    (true, false, 6, 0x8000000000000000, 0x00000000ffffffff, 2, true, true, 0x0000000055555555, 1, 1),
    (true, false, 6, 0x7fffffffffffffff, 0x0000000000000003, 3, true, true, 0x000000007fffffff, 2, 1),
    (true, false, 6, 0x0000000080000000, 0x0000000080000000, 4, true, true, 0x0000000000000000, 3, 1),
    (true, false, 6, 0x00000000ffffffff, 0x0000000100000000, 5, true, true, 0x0000000000000000, 4, 1),
    (true, false, 6, 0x000000007fffffff, 0x0000000000000002, 6, true, true, 0x0000000000000000, 5, 1),
    (true, false, 6, 0x00000000fffffffe, 0x7fffffffffffffff, 7, true, true, 0x0000000000000000, 6, 1),
    (true, false, 6, 0x123456789abcdef0, 0x5555555555555555, 8, true, true, 0x000000002aaaaaaa, 7, 1),
    (true, false, 6, 0xaaaaaaaaaaaaaaaa, 0x0000000000000001, 9, true, true, 0x05f144b28773c630, 8, 1),
    (true, false, 6, 0x5555555555555555, 0x8000000000000000, 10, true, true, 0x0000000000000000, 9, 1),
    (true, false, 6, 0x0000000100000000, 0xaaaaaaaaaaaaaaaa, 11, true, true, 0x2aaaaaaaaaaaaaaa, 10, 1),
    (true, false, 6, 0x00000000ffffffff, 0x0000000000000000, 12, true, true, 0x00000000aaaaaaaa, 11, 1),
    (true, false, 6, 0xffffffffffff0000, 0xfffffffffffffffe, 13, true, true, 0x0000000000000000, 12, 1),
    (true, false, 6, 0x00000000000f4240, 0x123456789abcdef0, 14, true, true, 0x5555555555550000, 13, 1),
    (true, false, 6, 0x000000003b9ac9c1, 0x000000003b9ac9c1, 15, true, true, 0x000000000000eb82, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, true, 0x0000000000000000, 15, 1),
    (true, false, 7, 0x0000000000000000, 0xfffffffffffffffe, 1, false, true, 0x0000000000000000, 0, 1),
    (true, false, 7, 0x0000000000000001, 0x123456789abcdef0, 2, true, true, 0x0000000000000000, 1, 1),
    (true, false, 7, 0x0000000000000002, 0x000000003b9ac9c1, 3, true, true, 0x0000000000000000, 2, 1),
    (true, false, 7, 0x0000000000000003, 0xffffffffffffffff, 4, true, true, 0x0000000000000000, 3, 1),
    (true, false, 7, 0x0000000000000007, 0x00000000fffffffe, 5, true, true, 0x0000000000000002, 4, 1),
    (true, false, 7, 0x000000000000000a, 0x00000000000f4240, 6, true, true, 0x0000000000000000, 5, 1),
    (true, false, 7, 0xffffffffffffffff, 0x000000000000000a, 7, true, true, 0x0000000000000000, 6, 1),
    (true, false, 7, 0xfffffffffffffffe, 0x000000007fffffff, 8, true, true, 0x000000000000000c, 7, 1),
    (true, false, 7, 0x8000000000000000, 0xffffffffffff0000, 9, true, true, 0x0000000055555555, 8, 1),
    (true, false, 7, 0x7fffffffffffffff, 0x0000000000000007, 10, true, true, 0xffffffffffff0000, 9, 1),
    (true, false, 7, 0x0000000080000000, 0x00000000ffffffff, 11, true, true, 0x0000000000000002, 10, 1),
    (true, false, 7, 0x00000000ffffffff, 0x00000000ffffffff, 12, true, true, 0x0000000000000000, 11, 1),
    (true, false, 7, 0x000000007fffffff, 0x0000000000000003, 13, true, true, 0x0000000000000000, 12, 1),
    (true, false, 7, 0x00000000fffffffe, 0x0000000080000000, 14, true, true, 0x0000000000000000, 13, 1),
    (true, false, 7, 0x123456789abcdef0, 0x0000000100000000, 15, true, true, 0x0000000000000000, 14, 1),
    (true, false, 7, 0xaaaaaaaaaaaaaaaa, 0x0000000000000002, 0, true, true, 0x000000002468acf1, 15, 1),
    (true, false, 7, 0x5555555555555555, 0x7fffffffffffffff, 1, true, true, 0x0000000000000002, 0, 1),
    (true, false, 7, 0x0000000100000000, 0x5555555555555555, 2, true, true, 0x3333333333333333, 1, 1),
    (true, false, 7, 0x00000000ffffffff, 0x0000000000000001, 3, true, true, 0x00000000aaaaaaaa, 2, 1),
    (true, false, 7, 0xffffffffffff0000, 0x8000000000000000, 4, true, true, 0x0000000000000000, 3, 1),
    (true, false, 7, 0x00000000000f4240, 0xaaaaaaaaaaaaaaaa, 5, true, true, 0xffffffffffff0000, 4, 1),
    (true, false, 7, 0x000000003b9ac9c1, 0x0000000000000000, 6, true, true, 0x00000000000c57aa, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, true, 0x0000000000000000, 6, 1),
    (true, false, 6, 0x000aea7379211153, 0x00041b2bed4fbc07, 8, false, true, 0x0000000000000000, 0, 1),
    (true, false, 3, 0x001fafd9a7ea4957, 0x0006fa30c16bba23, 9, true, true, 0x0000002b4e141813, 8, 1),
    (true, false, 0, 0x001fe9256db7c384, 0x0012fda9f6163b65, 10, true, true, 0x000000dd16dd6730, 9, 1),
    (true, false, 4, 0x0018d034cfcd13f0, 0x001aa820c494f2e9, 11, true, true, 0x31ca25dd48e78f14, 10, 1),
    (true, false, 6, 0x00005a6771af46f8, 0x001a0fe214437070, 12, true, true, 0x0000000045400570, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, true, 0x00000007c2e62d94, 12, 1),
    (true, false, 7, 0x00100cf9a8859ae5, 0x000fdd964b17a7ae, 14, false, true, 0x0000000000000000, 0, 1),
    (true, false, 3, 0x001d1251b1ccd2db, 0x000d20db4cccfdaa, 15, true, true, 0x000001fb3b2d84f8, 14, 1),
    (true, false, 7, 0x00171fe39b8a3d0c, 0x001b26e23a82c8e4, 0, true, true, 0x0000017da957a23b, 15, 1),
    (true, false, 1, 0x000604b1b990b4db, 0x001dcfd4d973f72d, 1, true, true, 0x000003e578766f6d, 0, 1),
    (true, false, 4, 0x001728757a90e6d2, 0x00040b9b4ee4125c, 2, true, true, 0x000000b36aeeba52, 1, 1),
    (true, false, 6, 0x0006fb89ab021324, 0x0017f8f29006f0d4, 3, true, true, 0xffffffffcb55b778, 2, 1),
    (true, false, 3, 0x0001453543f1f82b, 0x0002164d5e626dfb, 4, true, true, 0x0000007d1c68b68d, 3, 1),
    (true, false, 7, 0x000277f4e3de64e9, 0x001a3452ba3aaac2, 5, true, true, 0x00000002a6bf64a6, 4, 1),
    (true, false, 6, 0x001e9ffd8ce2f38a, 0x000c4bad8ca15623, 6, true, true, 0x000000609fc39b57, 5, 1),
    (true, false, 6, 0x0018674b432d6bdf, 0x000b8bb593487d9d, 7, true, true, 0x00000089fcb90e3c, 6, 1),
    (true, false, 3, 0x00107bb4d0d34de3, 0x001ad2f7594165b9, 8, true, true, 0x000000e7457ca3eb, 7, 1),
    (true, false, 1, 0x0005cf28f0cb0439, 0x000230cec957ea88, 9, true, true, 0x000001ba25c4a370, 8, 1),
    (true, false, 4, 0x000f4ae899f33eac, 0x001e1484b0c2e822, 10, true, true, 0x0000000cb9dad353, 9, 1),
    (true, false, 2, 0x001bd478bcbaf4ad, 0x001fcceae36a2b27, 11, true, true, 0xffffffffa17232d8, 10, 1),
    (true, false, 7, 0x00198a30aa248fd7, 0x00053074a60a6940, 12, true, true, 0x0000037501780056, 11, 1),
    (true, false, 7, 0x001bd6493186be6c, 0x000706da1607c19e, 13, true, true, 0x000000fa1f6bfa7f, 12, 1),
    (true, false, 7, 0x0006ca5d73956dd8, 0x00148e8682c74579, 14, true, true, 0x00000086e28216e2, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, true, 0x000000e9942726ed, 14, 1),
    (true, false, 5, 0x0019227498f00892, 0x00154ea029b5231b, 0, false, true, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, true, 0xd28518ec4a212206, 0, 1),
    (true, false, 0, 0x001f64bb653a05be, 0x000970ca4e60c9da, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 5, 0x00192b6e68b8850f, 0x000f928627dbbe2e, 3, true, true, 0x15ea357ccd2b11cc, 2, 1),
    (true, false, 1, 0x000dd7e8a1d4ce1c, 0x000be9d856b02838, 4, true, true, 0xa3aa0d5352de5dba, 3, 1),
    (true, false, 5, 0x0001575a075ba1dc, 0x0010bf68ce0ebccd, 5, true, true, 0x000000a4ec348bc6, 4, 1),
    (true, false, 0, 0x000823ebf6e1c3ad, 0x00109d1c120a350a, 6, true, true, 0x0758734314b9614c, 5, 1),
    (true, false, 5, 0x000cb748755d4fd6, 0x0010dc52fcf502d2, 7, true, true, 0x5ed745d4311675c2, 6, 1),
    (true, false, 2, 0x000f72a4cc877a06, 0x0009cecdc7914d52, 8, true, true, 0xfb8ad26f5dabd04c, 7, 1),
    (true, false, 0, 0x000da7f05ebd33d2, 0x0008deb2a2a7b57f, 9, true, true, 0x000000978276a632, 8, 1),
    (true, false, 1, 0x000713b0997d3b3a, 0x001733b050e16296, 10, true, true, 0xe952ef76777e2f2e, 9, 1),
    (true, false, 4, 0x0019ee7d138a1124, 0x000f4c34c489d69a, 11, true, true, 0x000000a432a9bea0, 10, 1),
    (true, false, 3, 0x000591cf871e57de, 0x0011ec2516250ad8, 12, true, true, 0xffffffffe7a667a8, 11, 1),
    (true, false, 4, 0x0011da3d628a199f, 0x001430b1fe8e5466, 13, true, true, 0x00000063d201d7e8, 12, 1),
    (true, false, 2, 0x001e025d81f77706, 0x001431a9a19c909e, 14, true, true, 0xffffffff8ba0615a, 13, 1),
    (true, false, 5, 0x00024c8433fd3d98, 0x0018c048ad1019a6, 15, true, true, 0x0000025e01a48ec7, 14, 1),
    (true, false, 4, 0x000fea40580de645, 0x001490f9e2d702eb, 0, true, true, 0x536ff35f0fbf2a50, 15, 1),
    (true, false, 1, 0x0005be5319b97be3, 0x00154c10dd7c1da0, 1, true, true, 0x000000003e81eb57, 0, 1),
    (true, false, 4, 0x000c776bee20e9b0, 0x00170f7c81dd4543, 2, true, true, 0x0000007a51b2a522, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, true, 0xffffffff9e899910, 2, 1),
    (true, false, 3, 0x001dec54ea0d7418, 0x000a12c938fb4b34, 4, false, true, 0x0000000000000000, 0, 1),
    (true, false, 3, 0x001b4779ea8f1faa, 0x0006e6e832c1f603, 5, true, true, 0x0000012d6d7454b9, 4, 1),
    (true, false, 5, 0x00068d396cdb5d50, 0x001528c53bea0756, 6, true, true, 0x000000bc47d13734, 5, 1),
    (true, false, 1, 0x0006570b00724ea5, 0x000444a5a4bc8b32, 7, true, true, 0xe51c5f40e70bfee0, 6, 1),
    (true, false, 5, 0x00144f5ffe79560d, 0x001bfd523f1a28c0, 8, true, true, 0x0000001b0f651c6d, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, true, 0xed3d25a8052d4dc0, 8, 1),
    (true, false, 6, 0x000d3ef5e4ec84d2, 0x001a9b81fa53657c, 10, false, true, 0x0000000000000000, 0, 1),
    (true, false, 4, 0x001127d769c8cc63, 0x00140616284e1a61, 11, true, true, 0x000000a651ad2db5, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, true, 0x0000000038017f83, 11, 1),
    (true, false, 6, 0x00155d6aaa026689, 0x00156d99843c6c1d, 13, false, true, 0x0000000000000000, 0, 1),
    (true, false, 6, 0x000a67605e7daf0b, 0x00058e32ad05bf11, 14, true, true, 0x00000112e310e5b9, 13, 1),
    (true, false, 3, 0x0017d6ca8494d98a, 0x00152e483f17bbb5, 15, true, true, 0x00000026a6c310f7, 14, 1),
    (true, false, 2, 0x00023467955144ac, 0x0000cd8dc5201d26, 0, true, true, 0x000001f8edef8d0f, 15, 1),
    (true, false, 5, 0x001ccd444e9c48a3, 0x001d52fc9e1df36b, 1, true, true, 0x00000001c52f8239, 0, 1),
    (true, false, 6, 0x00158a62eb01bfa7, 0x00161d21becb21f2, 2, true, true, 0x692a6516cbe4555d, 1, 1),
    (true, false, 7, 0x001c2e31ffea1678, 0x000843732a80c613, 3, true, true, 0x000001242e9b2e0c, 2, 1),
    (true, false, 4, 0x00015724b0b464e0, 0x001158612375058a, 4, true, true, 0x000001ccb634b6a4, 3, 1),
    (true, false, 6, 0x000efed35aa10e2e, 0x0014e5133318c500, 5, true, true, 0xffffffff8196c0c0, 4, 1),
    (true, false, 1, 0x0004da439b8569bb, 0x0014ec7b8ac3c682, 6, true, true, 0x000000d13c8783e0, 5, 1),
    (true, false, 6, 0x00110f4423c8f367, 0x000642eac2c5b007, 7, true, true, 0x0000006588d5f9a5, 6, 1),
    (true, false, 0, 0x00134f482b34841c, 0x001e9578125a79ed, 8, true, true, 0x000000624c145dc4, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, true, 0x718c9d1c3be789ec, 8, 1),
    (true, false, 1, 0x001b8ed2a5e8c57b, 0x0005841a51cd4391, 10, false, true, 0x0000000000000000, 0, 1),
    (true, false, 7, 0x00174fc222589b60, 0x000a8447e63087e2, 11, true, true, 0x0000009802972ac6, 10, 1),
    (true, false, 7, 0x0009b1ef94391232, 0x0018623545f8a4f0, 12, true, true, 0x0000013e3de17b92, 11, 1),
    (true, false, 1, 0x000873f467d35cee, 0x0000860d867052f8, 13, true, true, 0x000001abb24077fd, 12, 1),
    (true, false, 5, 0x001174b87c31c17d, 0x00007f78923bb4fd, 14, true, true, 0x000000046d244229, 13, 1),
    (true, false, 4, 0x000c7bff5688f72d, 0x001a23d0793f754c, 15, true, true, 0x03038295e55012d1, 14, 1),
    (true, false, 7, 0x000d2041d55a6d33, 0x000bc9a4f720a9fb, 0, true, true, 0x0000000062b3f25c, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, true, 0x000000f7b3b44021, 0, 1),
    (true, false, 6, 0x000b4d0f0e5a0164, 0x0000b0498b307952, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 6, 0x000ffea6dcaab6ad, 0x0002c10bfc93e6a1, 3, true, true, 0x0000000479711051, 2, 1),
    (true, false, 0, 0x001da3daf0ebce43, 0x001f01197dc25b11, 4, true, true, 0x0000001bf22377f5, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, true, 0x0bb6d321d7c08373, 4, 1),
    (true, false, 1, 0x00102d5a7f11555c, 0x000bd3002829af44, 6, false, true, 0x0000000000000000, 0, 1),
    (true, false, 5, 0x00023d563649aae5, 0x0000eb81b7201d3e, 7, true, true, 0x000000bf48479632, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, true, 0x81e1365d850f5286, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 0, 1),
    (true, false, 8, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xffffffffffffffff, 10, 1),
    (true, false, 8, 0x0000000000000005, 0x0000000000000000, 13, false, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0xffffffffffffffff, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0xffffffffffffffff, 13, 1),
    (true, false, 8, 0xfffffffffffffffb, 0x0000000000000000, 0, false, false, 0xffffffffffffffff, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0xffffffffffffffff, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0xffffffffffffffff, 0, 1),
    (true, false, 8, 0x8000000000000000, 0xffffffffffffffff, 3, false, false, 0xffffffffffffffff, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x8000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x8000000000000000, 3, 1),
    (true, false, 8, 0x8000000000000000, 0x0000000000000001, 6, false, false, 0x8000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x0000000000000000, 6, 2),
    (true, false, 5, 0x000633d97ce630c3, 0x00077f6af6fda236, 9, false, false, 0xfffffffffffffffe, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0xe0b3d6dee02ed0da, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0xfffffffffffffff8, 6, 60),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x8000000000000000, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x8000000000000000, 6, 1),
    (true, false, 8, 0x0000000000000064, 0x0000000000000007, 9, false, false, 0x8000000000000000, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x000000000000000e, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x000000000000000e, 9, 1),
    (true, false, 8, 0xffffffffffffff9c, 0x0000000000000007, 1, false, false, 0x000000000000000e, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000000000000, 1, 2),
    (true, false, 0, 0x00048f9bbde5a611, 0x001749b14a47bce6, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0xea4f1cd43afeaf46, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0xfffffffffffffffd, 1, 2),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0xfffffffffffffff2, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0xfffffffffffffff2, 1, 1),
    (true, false, 8, 0x0000000000000064, 0xfffffffffffffff9, 10, false, false, 0xfffffffffffffff2, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0xfffffffffffffff2, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0xfffffffffffffff2, 10, 1),
    (true, false, 8, 0x0000000000000007, 0x0000000000000064, 2, false, false, 0xfffffffffffffff2, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 2, 1),
    (true, false, 8, 0x0000000000000000, 0x0000000000000005, 5, false, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000000, 5, 1),
    (true, false, 8, 0xffffffffffffffff, 0xffffffffffffffff, 8, false, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000000000000001, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000001, 8, 1),
    (true, false, 8, 0x8000000000000000, 0x0000000000000003, 11, false, false, 0x0000000000000001, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x0000000000000000, 11, 2),
    (true, false, 2, 0x000601b171a30da9, 0x0018c796f6819839, 14, false, false, 0xffffffffffffffff, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x00000094d77e5d42, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0xfffffffffffffffb, 11, 59),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0xd555555555555556, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xd555555555555556, 11, 1),
    (true, false, 8, 0x0000000080000000, 0x00000000ffffffff, 13, false, false, 0xd555555555555556, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 13, 1),
    (true, false, 8, 0x00000000ffffffff, 0x00000000ffffffff, 1, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000001, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000001, 1, 1),
    (true, false, 8, 0x000000007fffffff, 0xffffffffffffffff, 5, false, false, 0x0000000000000001, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0xffffffff80000001, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xffffffff80000001, 5, 1),
    (true, false, 8, 0x00000000075bcd15, 0x00000000000003e8, 8, false, false, 0xffffffff80000001, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 2),
    (true, false, 5, 0x0006da51f5e87d22, 0x000a509dfa4ec5e2, 11, false, false, 0x0000000000000001, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0x794083bdabf2ad84, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000007, 8, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x000000000001e240, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000000000001e240, 8, 1),
    (true, false, 8, 0xffffffffffffffff, 0x0000000000000001, 13, false, false, 0x000000000001e240, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0xffffffffffffffff, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0xffffffffffffffff, 13, 1),
    (true, false, 8, 0x0000000000000001, 0xffffffffffffffff, 1, false, false, 0xffffffffffffffff, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0xffffffffffffffff, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0xffffffffffffffff, 1, 1),
    (true, false, 8, 0x4000000000000000, 0x0000000080000000, 4, false, false, 0xffffffffffffffff, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 4, 2),
    (true, false, 1, 0x0016d12c5475f333, 0x0005a460fb72421b, 7, false, false, 0x0000000000000002, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x00000080bc82e64e, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000008, 4, 28),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000080000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000080000000, 4, 1),
    (true, false, 9, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x0000000080000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0xffffffffffffffff, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0xffffffffffffffff, 7, 1),
    (true, false, 9, 0x0000000000000005, 0x0000000000000000, 10, false, false, 0xffffffffffffffff, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xffffffffffffffff, 10, 1),
    (true, false, 9, 0xfffffffffffffffb, 0x0000000000000000, 13, false, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0xffffffffffffffff, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0xffffffffffffffff, 13, 1),
    (true, false, 9, 0x8000000000000000, 0xffffffffffffffff, 0, false, false, 0xffffffffffffffff, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 0, 1),
    (true, false, 9, 0x8000000000000000, 0x0000000000000001, 4, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 4, 2),
    (true, false, 3, 0x00176a5740d130ea, 0x00008f01c33bd35c, 7, false, false, 0x0000000000000002, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000d14900305, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000008, 4, 60),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x8000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x8000000000000000, 4, 1),
    (true, false, 9, 0x0000000000000064, 0x0000000000000007, 7, false, false, 0x8000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x000000000000000e, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000000000e, 7, 1),
    (true, false, 9, 0xffffffffffffff9c, 0x0000000000000007, 15, false, false, 0x000000000000000e, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 2),
    (true, false, 5, 0x00025f7ab7b9dd8e, 0x0011b47cd69aae69, 2, false, false, 0x0000000000000002, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x9dc03fe490e077be, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000009, 15, 58),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x2492492492492484, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x2492492492492484, 15, 1),
    (true, false, 9, 0x0000000000000064, 0xfffffffffffffff9, 0, false, false, 0x2492492492492484, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 9, 0x0000000000000007, 0x0000000000000064, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000000, 3, 1),
    (true, false, 9, 0x0000000000000000, 0x0000000000000005, 6, false, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x0000000000000000, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000000, 6, 1),
    (true, false, 9, 0xffffffffffffffff, 0xffffffffffffffff, 9, false, false, 0x0000000000000000, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000001, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000001, 9, 1),
    (true, false, 9, 0x8000000000000000, 0x0000000000000003, 13, false, false, 0x0000000000000001, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 2),
    (true, false, 6, 0x001baf70ed8b6265, 0x000d49b66a5f3d7a, 0, false, false, 0x0000000000000001, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x000000ae4b78ca82, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000000000005, 13, 59),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x2aaaaaaaaaaaaaaa, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x2aaaaaaaaaaaaaaa, 13, 1),
    (true, false, 9, 0x0000000080000000, 0x00000000ffffffff, 15, false, false, 0x2aaaaaaaaaaaaaaa, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 15, 1),
    (true, false, 9, 0x00000000ffffffff, 0x00000000ffffffff, 3, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000001, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000001, 3, 1),
    (true, false, 9, 0x000000007fffffff, 0xffffffffffffffff, 7, false, false, 0x0000000000000001, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 7, 1),
    (true, false, 9, 0x00000000075bcd15, 0x00000000000003e8, 10, false, false, 0x0000000000000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 2),
    (true, false, 5, 0x001702f0bdea3595, 0x0000add3bac91983, 13, false, false, 0x0000000000000001, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0xfbb94726ef19f93f, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000007, 10, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x000000000001e240, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000001e240, 10, 1),
    (true, false, 9, 0xffffffffffffffff, 0x0000000000000001, 15, false, false, 0x000000000001e240, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 2),
    (true, false, 0, 0x00068a6010f427a5, 0x0004f44a9da99ad5, 2, false, false, 0x0000000000000003, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x7370935157eb3e49, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x000000000000000f, 15, 60),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0xffffffffffffffff, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0xffffffffffffffff, 15, 1),
    (true, false, 9, 0x0000000000000001, 0xffffffffffffffff, 2, false, false, 0xffffffffffffffff, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 2, 1),
    (true, false, 9, 0x4000000000000000, 0x0000000080000000, 5, false, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000000, 5, 2),
    (true, false, 3, 0x00159938e52376a9, 0x001dea30adc03946, 8, false, false, 0x0000000000000002, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x000002861d9b59e5, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000008, 5, 28),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x0000000080000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000080000000, 5, 1),
    (true, false, 10, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000080000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0xffffffffffffffff, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0xffffffffffffffff, 8, 1),
    (true, false, 10, 0x0000000000000005, 0x0000000000000000, 11, false, false, 0xffffffffffffffff, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0xffffffffffffffff, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0xffffffffffffffff, 11, 1),
    (true, false, 10, 0xfffffffffffffffb, 0x0000000000000000, 14, false, false, 0xffffffffffffffff, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0xffffffffffffffff, 14, 1),
    (true, false, 10, 0x8000000000000000, 0xffffffffffffffff, 1, false, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, 10, 0x8000000000000000, 0x0000000000000001, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, 10, 0x0000000000000064, 0x0000000000000007, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x000000000000000e, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000000000e, 7, 1),
    (true, false, 10, 0xffffffffffffff9c, 0x0000000000000007, 15, false, false, 0x000000000000000e, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 2),
    (true, false, 2, 0x001fe91452af275f, 0x00149d6046480c15, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x00000291d38816ba, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0xfffffffffffffffd, 15, 2),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0xfffffffffffffff2, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xfffffffffffffff2, 15, 1),
    (true, false, 10, 0x0000000000000064, 0xfffffffffffffff9, 8, false, false, 0xfffffffffffffff2, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0xfffffffffffffff2, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0xfffffffffffffff2, 8, 1),
    (true, false, 10, 0x0000000000000007, 0x0000000000000064, 0, false, false, 0xfffffffffffffff2, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 10, 0x0000000000000000, 0x0000000000000005, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000000, 3, 1),
    (true, false, 10, 0xffffffffffffffff, 0xffffffffffffffff, 6, false, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x0000000000000001, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000001, 6, 1),
    (true, false, 10, 0x8000000000000000, 0x0000000000000003, 9, false, false, 0x0000000000000001, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 9, 1),
    (true, false, 10, 0x0000000080000000, 0x00000000ffffffff, 12, false, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0xffffffff80000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0xffffffff80000000, 12, 1),
    (true, false, 10, 0x00000000ffffffff, 0x00000000ffffffff, 15, false, false, 0xffffffff80000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000001, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000001, 15, 1),
    (true, false, 10, 0x000000007fffffff, 0xffffffffffffffff, 2, false, false, 0x0000000000000001, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0xffffffff80000001, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0xffffffff80000001, 2, 1),
    (true, false, 10, 0x00000000075bcd15, 0x00000000000003e8, 5, false, false, 0xffffffff80000001, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000000, 5, 2),
    (true, false, 0, 0x00122152aea06bb2, 0x000d60666927f95a, 8, false, false, 0x0000000000000001, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0xda593273d743fe94, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000007, 5, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x000000000001e240, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000001e240, 5, 1),
    (true, false, 10, 0xffffffffffffffff, 0x0000000000000001, 10, false, false, 0x000000000001e240, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0xffffffffffffffff, 10, 1),
    (true, false, 10, 0x0000000000000001, 0xffffffffffffffff, 14, false, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0xffffffffffffffff, 14, 1),
    (true, false, 10, 0x4000000000000000, 0x0000000080000000, 1, false, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, 11, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0xffffffffffffffff, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0xffffffffffffffff, 4, 1),
    (true, false, 11, 0x0000000000000005, 0x0000000000000000, 7, false, false, 0xffffffffffffffff, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0xffffffffffffffff, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0xffffffffffffffff, 7, 1),
    (true, false, 11, 0xfffffffffffffffb, 0x0000000000000000, 10, false, false, 0xffffffffffffffff, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xffffffffffffffff, 10, 1),
    (true, false, 11, 0x8000000000000000, 0xffffffffffffffff, 13, false, false, 0xffffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 13, 1),
    (true, false, 11, 0x8000000000000000, 0x0000000000000001, 0, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 11, 0x0000000000000064, 0x0000000000000007, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x000000000000000e, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x000000000000000e, 3, 1),
    (true, false, 11, 0xffffffffffffff9c, 0x0000000000000007, 11, false, false, 0x000000000000000e, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x0000000000000000, 11, 2),
    (true, false, 4, 0x00180275d1f55618, 0x000d56e57b7050b1, 14, false, false, 0x0000000000000002, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x0000000008080698, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000009, 11, 26),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000024924916, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000024924916, 11, 1),
    (true, false, 11, 0x0000000000000064, 0xfffffffffffffff9, 12, false, false, 0x0000000024924916, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, 11, 0x0000000000000007, 0x0000000000000064, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, 11, 0x0000000000000000, 0x0000000000000005, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 2, 1),
    (true, false, 11, 0xffffffffffffffff, 0xffffffffffffffff, 5, false, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x0000000000000001, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000001, 5, 1),
    (true, false, 11, 0x8000000000000000, 0x0000000000000003, 9, false, false, 0x0000000000000001, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 9, 1),
    (true, false, 11, 0x0000000080000000, 0x00000000ffffffff, 12, false, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 12, 1),
    (true, false, 11, 0x00000000ffffffff, 0x00000000ffffffff, 0, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000001, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000001, 0, 1),
    (true, false, 11, 0x000000007fffffff, 0xffffffffffffffff, 4, false, false, 0x0000000000000001, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, 11, 0x00000000075bcd15, 0x00000000000003e8, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 2),
    (true, false, 6, 0x001f3e87d5801a38, 0x0001f6805246b31e, 10, false, false, 0x0000000000000001, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000001537431b6b, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x0000000000000007, 7, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x000000000001e240, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x000000000001e240, 7, 1),
    (true, false, 11, 0xffffffffffffffff, 0x0000000000000001, 12, false, false, 0x000000000001e240, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 2),
    (true, false, 3, 0x0012d964f0c757ee, 0x0018fd10b47c2bc7, 15, false, false, 0x0000000000000003, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x000001d7038a34f3, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x000000000000000f, 12, 28),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0xffffffffffffffff, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0xffffffffffffffff, 12, 1),
    (true, false, 11, 0x0000000000000001, 0xffffffffffffffff, 15, false, false, 0xffffffffffffffff, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, 11, 0x4000000000000000, 0x0000000080000000, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 2, 1),
    (true, false, 12, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000000, 5, 1),
    (true, false, 12, 0x0000000000000005, 0x0000000000000000, 8, false, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000000000000005, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000005, 8, 1),
    (true, false, 12, 0xfffffffffffffffb, 0x0000000000000000, 11, false, false, 0x0000000000000005, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0xfffffffffffffffb, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0xfffffffffffffffb, 11, 1),
    (true, false, 12, 0x8000000000000000, 0xffffffffffffffff, 14, false, false, 0xfffffffffffffffb, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x0000000000000000, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 14, 1),
    (true, false, 12, 0x8000000000000000, 0x0000000000000001, 1, false, false, 0x0000000000000000, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x8000000000000000, 1, 2),
    (true, false, 0, 0x001e4dbc9fc13a9d, 0x001735a841c71434, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0xd276bde9f8df2be4, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000000, 1, 60),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, 12, 0x0000000000000064, 0x0000000000000007, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000064, 4, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000000000002, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000002, 4, 1),
    (true, false, 12, 0xffffffffffffff9c, 0x0000000000000007, 12, false, false, 0x0000000000000002, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0xffffffffffffff9c, 12, 2),
    (true, false, 4, 0x0014a2e8380cf205, 0x0015ec928f90e81b, 15, false, false, 0xffffffffffffff9c, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0xffffffff92820e87, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0xfffffffffffffff0, 12, 2),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0xfffffffffffffffe, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0xfffffffffffffffe, 12, 1),
    (true, false, 12, 0x0000000000000064, 0xfffffffffffffff9, 5, false, false, 0xfffffffffffffffe, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000064, 5, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000002, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000002, 5, 1),
    (true, false, 12, 0x0000000000000007, 0x0000000000000064, 13, false, false, 0x0000000000000002, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000007, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000007, 13, 1),
    (true, false, 12, 0x0000000000000000, 0x0000000000000005, 0, false, false, 0x0000000000000007, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 12, 0xffffffffffffffff, 0xffffffffffffffff, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000000, 3, 1),
    (true, false, 12, 0x8000000000000000, 0x0000000000000003, 6, false, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x8000000000000000, 6, 2),
    (true, false, 2, 0x000fa08b96aea47f, 0x0013b1f61a14ceaa, 9, false, false, 0xe000000000000000, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x00000133c7628fdb, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0xf800000000000000, 6, 59),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0xfffffffffffffffe, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xfffffffffffffffe, 6, 1),
    (true, false, 12, 0x0000000080000000, 0x00000000ffffffff, 8, false, false, 0xfffffffffffffffe, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000080000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000080000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000080000000, 8, 1),
    (true, false, 12, 0x00000000ffffffff, 0x00000000ffffffff, 12, false, false, 0x0000000080000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x00000000ffffffff, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 12, 1),
    (true, false, 12, 0x000000007fffffff, 0xffffffffffffffff, 0, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 12, 0x00000000075bcd15, 0x00000000000003e8, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x00000000075bcd15, 3, 2),
    (true, false, 2, 0x001a810769931e94, 0x000c65f64236d22f, 6, false, false, 0x000000000373cd15, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x000001489abfb79c, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x000000000085cd15, 3, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x0000000000000315, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000315, 3, 1),
    (true, false, 12, 0xffffffffffffffff, 0x0000000000000001, 8, false, false, 0x0000000000000315, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0xffffffffffffffff, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000000000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 8, 1),
    (true, false, 12, 0x0000000000000001, 0xffffffffffffffff, 12, false, false, 0x0000000000000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, 12, 0x4000000000000000, 0x0000000080000000, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x4000000000000000, 15, 2),
    (true, false, 7, 0x00017df1afe65e2e, 0x001f738e5174d5cb, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x000000344ad59458, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 15, 28),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, 13, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 2, 1),
    (true, false, 13, 0x0000000000000005, 0x0000000000000000, 5, false, false, 0x0000000000000000, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x0000000000000005, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000005, 5, 1),
    (true, false, 13, 0xfffffffffffffffb, 0x0000000000000000, 8, false, false, 0x0000000000000005, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0xfffffffffffffffb, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0xfffffffffffffffb, 8, 1),
    (true, false, 13, 0x8000000000000000, 0xffffffffffffffff, 11, false, false, 0xfffffffffffffffb, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x8000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x8000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x8000000000000000, 11, 1),
    (true, false, 13, 0x8000000000000000, 0x0000000000000001, 15, false, false, 0x8000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x8000000000000000, 15, 2),
    (true, false, 6, 0x0006a7c853253e91, 0x000e7e712d874784, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x00000023da7b35f4, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 15, 60),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, 13, 0x0000000000000064, 0x0000000000000007, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000064, 2, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000002, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000002, 2, 1),
    (true, false, 13, 0xffffffffffffff9c, 0x0000000000000007, 10, false, false, 0x0000000000000002, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0xffffffffffffff9c, 10, 2),
    (true, false, 3, 0x001bce210a15064c, 0x00147328e0275288, 13, false, false, 0x1fffffffffffff9c, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x000002389c9e2ef7, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x03ffffffffffff9c, 10, 58),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000000, 10, 1),
    (true, false, 13, 0x0000000000000064, 0xfffffffffffffff9, 11, false, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0x0000000000000064, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000064, 11, 1),
    (true, false, 13, 0x0000000000000007, 0x0000000000000064, 14, false, false, 0x0000000000000064, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x0000000000000007, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000007, 14, 1),
    (true, false, 13, 0x0000000000000000, 0x0000000000000005, 1, false, false, 0x0000000000000007, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, 13, 0xffffffffffffffff, 0xffffffffffffffff, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0xffffffffffffffff, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000000, 4, 1),
    (true, false, 13, 0x8000000000000000, 0x0000000000000003, 8, false, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x8000000000000000, 8, 2),
    (true, false, 0, 0x0006d62e71f58bfd, 0x0007dbf87e7881f2, 11, false, false, 0x2000000000000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0x02cc316c9a40d22a, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0800000000000000, 8, 59),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000002, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000002, 8, 1),
    (true, false, 13, 0x0000000080000000, 0x00000000ffffffff, 10, false, false, 0x0000000000000002, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000080000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0x0000000080000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000080000000, 10, 1),
    (true, false, 13, 0x00000000ffffffff, 0x00000000ffffffff, 14, false, false, 0x0000000080000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x00000000ffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 14, 1),
    (true, false, 13, 0x000000007fffffff, 0xffffffffffffffff, 2, false, false, 0x0000000000000000, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x000000007fffffff, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x000000007fffffff, 2, 1),
    (true, false, 13, 0x00000000075bcd15, 0x00000000000003e8, 5, false, false, 0x000000007fffffff, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x00000000075bcd15, 5, 2),
    (true, false, 2, 0x001b0ddcfec31687, 0x00014568dd03a284, 8, false, false, 0x000000000373cd15, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000002263ae8c8f, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x000000000085cd15, 5, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000315, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000315, 5, 1),
    (true, false, 13, 0xffffffffffffffff, 0x0000000000000001, 10, false, false, 0x0000000000000315, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0xffffffffffffffff, 10, 2),
    (true, false, 0, 0x00141a886ba757ce, 0x0019f5bfa3be8e26, 13, false, false, 0x3fffffffffffffff, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0xc37fb7c4226f4c94, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0fffffffffffffff, 10, 60),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 10, 1),
    (true, false, 13, 0x0000000000000001, 0xffffffffffffffff, 13, false, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000001, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000001, 13, 1),
    (true, false, 13, 0x4000000000000000, 0x0000000080000000, 0, false, false, 0x0000000000000001, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x4000000000000000, 0, 2),
    (true, false, 3, 0x000fcb549deb0676, 0x0016c1fb4c339cc1, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x0000016771116cc3, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 0, 28),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (true, false, 14, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000000, 3, 1),
    (true, false, 14, 0x0000000000000005, 0x0000000000000000, 6, false, false, 0x0000000000000000, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x0000000000000005, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000005, 6, 1),
    (true, false, 14, 0xfffffffffffffffb, 0x0000000000000000, 9, false, false, 0x0000000000000005, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0xfffffffffffffffb, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0xfffffffffffffffb, 9, 1),
    (true, false, 14, 0x8000000000000000, 0xffffffffffffffff, 12, false, false, 0xfffffffffffffffb, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, 14, 0x8000000000000000, 0x0000000000000001, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, 14, 0x0000000000000064, 0x0000000000000007, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000064, 2, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000002, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000002, 2, 1),
    (true, false, 14, 0xffffffffffffff9c, 0x0000000000000007, 10, false, false, 0x0000000000000002, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0xffffffffffffff9c, 10, 2),
    (true, false, 0, 0x000f89e6cc3cc67c, 0x0016f044ee9ae43d, 13, false, false, 0xffffffffffffff9c, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0xaa1dbfeb79d9bb8c, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0xfffffffffffffff0, 10, 2),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0xfffffffffffffffe, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0xfffffffffffffffe, 10, 1),
    (true, false, 14, 0x0000000000000064, 0xfffffffffffffff9, 3, false, false, 0xfffffffffffffffe, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000064, 3, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000000000000002, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000002, 3, 1),
    (true, false, 14, 0x0000000000000007, 0x0000000000000064, 11, false, false, 0x0000000000000002, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0x0000000000000007, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000007, 11, 1),
    (true, false, 14, 0x0000000000000000, 0x0000000000000005, 14, false, false, 0x0000000000000007, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x0000000000000000, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 14, 1),
    (true, false, 14, 0xffffffffffffffff, 0xffffffffffffffff, 1, false, false, 0x0000000000000000, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, 14, 0x8000000000000000, 0x0000000000000003, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, 14, 0x0000000080000000, 0x00000000ffffffff, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 7, 1),
    (true, false, 14, 0x00000000ffffffff, 0x00000000ffffffff, 10, false, false, 0x0000000000000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 10, 1),
    (true, false, 14, 0x000000007fffffff, 0xffffffffffffffff, 13, false, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 13, 1),
    (true, false, 14, 0x00000000075bcd15, 0x00000000000003e8, 0, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x00000000075bcd15, 0, 2),
    (true, false, 2, 0x00134c9430309d92, 0x000e64f9fc44feea, 3, false, false, 0x000000000373cd15, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x00000115ccdd0633, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x000000000085cd15, 0, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000315, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000315, 0, 1),
    (true, false, 14, 0xffffffffffffffff, 0x0000000000000001, 5, false, false, 0x0000000000000315, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0xffffffffffffffff, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000000, 5, 1),
    (true, false, 14, 0x0000000000000001, 0xffffffffffffffff, 9, false, false, 0x0000000000000000, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 9, 1),
    (true, false, 14, 0x4000000000000000, 0x0000000080000000, 12, false, false, 0x0000000000000000, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, 15, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, 15, 0x0000000000000005, 0x0000000000000000, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000005, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000005, 2, 1),
    (true, false, 15, 0xfffffffffffffffb, 0x0000000000000000, 5, false, false, 0x0000000000000005, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0xfffffffffffffffb, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xfffffffffffffffb, 5, 1),
    (true, false, 15, 0x8000000000000000, 0xffffffffffffffff, 8, false, false, 0xfffffffffffffffb, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000000000000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000000, 8, 1),
    (true, false, 15, 0x8000000000000000, 0x0000000000000001, 11, false, false, 0x0000000000000000, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, true, false, 0x0000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000000, 11, 1),
    (true, false, 15, 0x0000000000000064, 0x0000000000000007, 14, false, false, 0x0000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000064, 14, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0x0000000000000002, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000002, 14, 1),
    (true, false, 15, 0xffffffffffffff9c, 0x0000000000000007, 6, false, false, 0x0000000000000002, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0xffffffffffffff9c, 6, 2),
    (true, false, 5, 0x00178abd5b43a631, 0x00053d588199e181, 9, false, false, 0x000000001fffff9c, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x6ebaae83aa4d6fb1, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000003ffff9c, 6, 26),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000002, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000002, 6, 1),
    (true, false, 15, 0x0000000000000064, 0xfffffffffffffff9, 7, false, false, 0x0000000000000002, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000064, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000064, 7, 1),
    (true, false, 15, 0x0000000000000007, 0x0000000000000064, 10, false, false, 0x0000000000000064, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000007, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000007, 10, 1),
    (true, false, 15, 0x0000000000000000, 0x0000000000000005, 13, false, false, 0x0000000000000007, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 13, 1),
    (true, false, 15, 0xffffffffffffffff, 0xffffffffffffffff, 0, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0xffffffffffffffff, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 0, 1),
    (true, false, 15, 0x8000000000000000, 0x0000000000000003, 4, false, false, 0x0000000000000000, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, 15, 0x0000000080000000, 0x00000000ffffffff, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0xffffffff80000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0xffffffff80000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0xffffffff80000000, 7, 1),
    (true, false, 15, 0x00000000ffffffff, 0x00000000ffffffff, 11, false, false, 0xffffffff80000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0xffffffffffffffff, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 11, 1),
    (true, false, 15, 0x000000007fffffff, 0xffffffffffffffff, 15, false, false, 0x0000000000000000, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x000000007fffffff, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x000000007fffffff, 15, 1),
    (true, false, 15, 0x00000000075bcd15, 0x00000000000003e8, 2, false, false, 0x000000007fffffff, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x00000000075bcd15, 2, 2),
    (true, false, 7, 0x0019a773489ccb58, 0x000761f9ecb04e43, 5, false, false, 0x000000000373cd15, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x000000927008f07c, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x000000000085cd15, 2, 14),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000315, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000315, 2, 1),
    (true, false, 15, 0xffffffffffffffff, 0x0000000000000001, 7, false, false, 0x0000000000000315, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0xffffffffffffffff, 7, 2),
    (true, false, 2, 0x000b29d8226ba18e, 0x0009e3cf1ce8ea45, 10, false, false, 0x000000003fffffff, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000006e67bbf4cd, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x000000000fffffff, 7, 28),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000000000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 7, 1),
    (true, false, 15, 0x0000000000000001, 0xffffffffffffffff, 10, false, false, 0x0000000000000000, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000001, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000001, 10, 1),
    (true, false, 15, 0x4000000000000000, 0x0000000080000000, 13, false, false, 0x0000000000000001, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 13, 1),
    (true, false, 15, 0x0018fdf32e5d9f30, 0x000000000000025e, 0, false, false, 0x0000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x000000002e5d9f30, 0, 21),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x00000000000001e4, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00000000000001e4, 0, 1),
    (true, false, 11, 0x0003d912b4024a6a, 0x00000000000002ba, 8, false, false, 0x00000000000001e4, 0, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 23),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x000000000042053d, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x000000000042053d, 8, 1),
    (true, false, 14, 0x00042d091c411d54, 0x0000000000000399, 2, false, false, 0x000000000042053d, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x000000001c411d54, 2, 20),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x000000000000033b, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000000000000033b, 2, 1),
    (true, false, 15, 0x001e33e227e5deb2, 0x000ff3d890e5d3e6, 9, false, false, 0x000000000000033b, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000027e5deb2, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000027e5deb2, 9, 1),
    (true, false, 11, 0x00000000000a1c6f, 0x0000000000000368, 12, false, false, 0x0000000027e5deb2, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 11),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x00000000000002f7, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x00000000000002f7, 12, 1),
    (true, false, 10, 0x0000000005614e1c, 0x0000000034cccf8e, 10, false, false, 0x00000000000002f7, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 10, 1),
    (true, false, 10, 0x000000004e721f74, 0x00000000e20b15a3, 13, false, false, 0x0000000000000000, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 3),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0xfffffffffffffffe, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0xfffffffffffffffe, 13, 1),
    (true, false, 9, 0x00000001d4ef62da, 0x000000001fc0f677, 3, false, false, 0xfffffffffffffffe, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x000000000000000e, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x000000000000000e, 3, 1),
    (true, false, 14, 0x0015ff65782b2bd8, 0x00090a96e4aa16e1, 11, false, false, 0x000000000000000e, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x00000000782b2bd8, 11, 3),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x000000000ad3875c, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x000000000ad3875c, 11, 1),
    (true, false, 15, 0x001b68f427c691a0, 0x0014431a38fe1843, 1, false, false, 0x000000000ad3875c, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000027c691a0, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000027c691a0, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000027c691a0, 1, 1),
    (true, false, 12, 0x00073b3bfe28998e, 0x0011dacd582d5105, 5, false, false, 0x0000000027c691a0, 1, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x00073b3bfe28998e, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00073b3bfe28998e, 5, 1),
    (true, false, 10, 0x00000000000ec9a4, 0x0000000000000119, 8, false, false, 0x00073b3bfe28998e, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 12),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x0000000000000d78, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000d78, 8, 1),
    (true, false, 15, 0x00000001dd21e30b, 0x000000006418d674, 7, false, false, 0x0000000000000d78, 8, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0xffffffffdd21e30b, 7, 2),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, true, false, 0x0000000014f03623, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000014f03623, 7, 1),
    (true, false, 11, 0x000bef5416a14497, 0x0008a018cbc24599, 12, false, false, 0x0000000014f03623, 7, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, 13, 0x0015f155d85f7543, 0x001eb5ce2438da10, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0015f155d85f7543, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0015f155d85f7543, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0015f155d85f7543, 15, 1),
    (true, false, 9, 0x00000000bcb256b0, 0x000000003b195aea, 3, false, false, 0x0015f155d85f7543, 15, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 3),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, false, 0x0000000000000003, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000003, 3, 1),
    (true, false, 15, 0x0000000000017fa9, 0x0000000000000340, 9, false, false, 0x0000000000000003, 3, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000017fa9, 9, 8),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, true, false, 0x0000000000000029, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000029, 9, 1),
    (true, false, 14, 0x001b0b8b8cc53ea1, 0x00085f17dc6e9eaf, 4, false, false, 0x0000000000000029, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0xffffffff8cc53ea1, 4, 3),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0xfffffffff7796294, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0xfffffffff7796294, 4, 1),
    (true, false, 12, 0x000950b9c470c432, 0x001ed35261e129e3, 10, false, false, 0xfffffffff7796294, 4, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x000950b9c470c432, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000950b9c470c432, 10, 1),
    (true, false, 15, 0x000000000009f59f, 0x000000000000030d, 13, false, false, 0x000950b9c470c432, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x000000000009f59f, 13, 11),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, true, false, 0x0000000000000238, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000238, 13, 1),
    (true, false, 14, 0x000f6169db996752, 0x00000000000000c2, 11, false, false, 0x0000000000000238, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0xffffffffdb996752, 11, 24),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, true, false, 0xffffffffffffffba, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0xffffffffffffffba, 11, 1),
    (true, false, 15, 0x00000000a244ff5d, 0x000000009bb3f2a5, 6, false, false, 0xffffffffffffffba, 11, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0xffffffffa244ff5d, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x0000000006910cb8, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000006910cb8, 6, 1),
    (true, false, 9, 0x000000012b8fbffc, 0x0000000002ddc19f, 10, false, false, 0x0000000006910cb8, 6, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 8),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, true, false, 0x0000000000000068, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000068, 10, 1),
    (true, false, 11, 0x000e63c037e13a10, 0x000000000000028f, 5, false, false, 0x0000000000000068, 10, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000000, 5, 21),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, true, false, 0x000000000015d70c, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000000000015d70c, 5, 1),
    (true, false, 8, 0x8000000000000000, 0x0000000000000001, 13, false, false, 0x000000000015d70c, 5, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 61),
    (true, false, 0, 0x0000000000000425, 0x0000000000000003, 11, false, false, 0xf000000000000000, 13, 1),
    (true, false, 0, 0x0000000000000426, 0x0000000000000003, 12, true, false, 0x0000000000000c6f, 11, 1),
    (true, false, 0, 0x0000000000000427, 0x0000000000000003, 13, true, false, 0x0000000000000c72, 12, 1),
    (true, false, 1, 0xffffffffffffffff, 0x0000000000000002, 14, true, false, 0x0000000000000c75, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x8000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x8000000000000000, 13, 1),
    (true, false, 9, 0xffffffffffffffff, 0x0000000000000003, 2, false, false, 0x8000000000000000, 13, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000000, 2, 2),
    (false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000002, 2, 1),
    (true, false, 0, 0x0000000000000006, 0x0000000000000007, 6, false, true, 0x0000000000000005, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, true, true, 0x000000000000002a, 6, 1),
    (true, true, 8, 0x0000000000000064, 0x0000000000000007, 8, false, true, 0x0000000000000005, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000005, 2, 2),
    (true, true, 0, 0x0000000000000006, 0x0000000000000007, 11, false, true, 0x0000000000000005, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000005, 2, 2),
    (true, false, 9, 0x0000000000000005, 0x0000000000000000, 14, false, false, 0x0000000000000005, 2, 1),
    (false, true, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0xffffffffffffffff, 14, 2),
    (true, false, 9, 0x0000000000000064, 0x0000000000000007, 2, false, false, 0xffffffffffffffff, 14, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000000, 2, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, true, false, 0x000000000000000e, 2, 1),
    (true, false, 12, 0x0000000000000064, 0x0000000000000007, 9, false, false, 0x000000000000000e, 2, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000064, 9, 5),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, true, false, 0x0000000000000002, 9, 1),
    (false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000002, 9, 2),
];
// (valid, flush, out_rdy, opcode, a, b, id, exp_in_rdy, exp_out_vld, exp_res, exp_id, repeat)
const SERDIV64_REPLAY: &[(bool, bool, bool, u8, u64, u64, u8, bool, bool, u64, u8, u16)] = &[
    (true, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 0, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0xffffffffffffffff, 0, 1),
    (true, false, false, 0, 0x0000000000000005, 0x0000000000000000, 2, false, false, 0xffffffffffffffff, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0xffffffffffffffff, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0xffffffffffffffff, 2, 1),
    (true, false, false, 0, 0xfffffffffffffffb, 0x0000000000000000, 5, false, false, 0xffffffffffffffff, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0xffffffffffffffff, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xffffffffffffffff, 5, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0xffffffffffffffff, 5, 1),
    (true, false, false, 0, 0x8000000000000000, 0xffffffffffffffff, 9, false, false, 0xffffffffffffffff, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 9, 1),
    (true, false, false, 0, 0x8000000000000000, 0x0000000000000001, 12, false, false, 0x0000000000000000, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 64),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x8000000000000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x8000000000000000, 12, 1),
    (true, false, true, 0, 0x0000000000000064, 0x0000000000000007, 15, false, false, 0x8000000000000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x0000000000000000, 15, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x000000000000000e, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000000000e, 15, 1),
    (true, false, false, 0, 0xffffffffffffff9c, 0x0000000000000007, 8, false, false, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 62),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x2492492492492484, 8, 1),
    (true, false, false, 0, 0x0000000000000007, 0x0000000000000064, 8, false, false, 0x2492492492492484, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 8, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000000, 8, 1),
    (true, false, false, 0, 0x0000000000000000, 0x0000000000000005, 11, false, false, 0x0000000000000000, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000000, 11, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 11, 1),
    (true, false, false, 0, 0xffffffffffffffff, 0xffffffffffffffff, 15, false, false, 0x0000000000000000, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000001, 15, 1),
    (true, false, true, 0, 0x8000000000000000, 0x0000000000000003, 2, false, false, 0x0000000000000001, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000000, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 2, 62),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x2aaaaaaaaaaaaaaa, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x2aaaaaaaaaaaaaaa, 2, 1),
    (true, false, false, 0, 0x00000000075bcd15, 0x00000000000003e8, 4, false, false, 0x2aaaaaaaaaaaaaaa, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 4, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000001e240, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000000000001e240, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000001e240, 4, 1),
    (true, false, false, 0, 0xffffffffffffffff, 0x0000000000000001, 10, false, false, 0x000000000001e240, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 64),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0xffffffffffffffff, 10, 1),
    (true, false, false, 0, 0x0000000000000001, 0xffffffffffffffff, 12, false, false, 0xffffffffffffffff, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, true, 1, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0xffffffffffffffff, 15, 1),
    (true, false, false, 1, 0x0000000000000005, 0x0000000000000000, 1, false, false, 0xffffffffffffffff, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0xffffffffffffffff, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0xffffffffffffffff, 1, 1),
    (true, false, false, 1, 0xfffffffffffffffb, 0x0000000000000000, 4, false, false, 0xffffffffffffffff, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0xffffffffffffffff, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0xffffffffffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xffffffffffffffff, 4, 1),
    (true, false, false, 1, 0x8000000000000000, 0xffffffffffffffff, 8, false, false, 0xffffffffffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x8000000000000000, 8, 1),
    (true, false, false, 1, 0x8000000000000000, 0x0000000000000001, 10, false, false, 0x8000000000000000, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 64),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x8000000000000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x8000000000000000, 10, 1),
    (true, false, true, 1, 0x0000000000000064, 0x0000000000000007, 13, false, false, 0x8000000000000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000000, 13, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x000000000000000e, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x000000000000000e, 13, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000000000e, 13, 1),
    (true, false, false, 1, 0xffffffffffffff9c, 0x0000000000000007, 6, false, false, 0x000000000000000e, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x0000000000000000, 6, 6),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0xfffffffffffffff2, 6, 1),
    (true, false, false, 1, 0x0000000000000007, 0x0000000000000064, 14, false, false, 0xfffffffffffffff2, 6, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 14, 1),
    (true, false, false, 1, 0x0000000000000000, 0x0000000000000005, 1, false, false, 0x0000000000000000, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 1, 1),
    (true, false, false, 1, 0xffffffffffffffff, 0xffffffffffffffff, 5, false, false, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000001, 5, 1),
    (true, false, true, 1, 0x8000000000000000, 0x0000000000000003, 7, false, false, 0x0000000000000001, 5, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 7, 62),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0xd555555555555556, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0xd555555555555556, 7, 1),
    (true, false, false, 1, 0x00000000075bcd15, 0x00000000000003e8, 9, false, false, 0xd555555555555556, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000000000001e240, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x000000000001e240, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000001e240, 9, 1),
    (true, false, false, 1, 0xffffffffffffffff, 0x0000000000000001, 15, false, false, 0x000000000001e240, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0xffffffffffffffff, 15, 1),
    (true, false, false, 1, 0x0000000000000001, 0xffffffffffffffff, 2, false, false, 0xffffffffffffffff, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0xffffffffffffffff, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0xffffffffffffffff, 2, 1),
    (true, false, true, 2, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0xffffffffffffffff, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 5, 1),
    (true, false, false, 2, 0x0000000000000005, 0x0000000000000000, 7, false, false, 0x0000000000000000, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000005, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000005, 7, 1),
    (true, false, false, 2, 0xfffffffffffffffb, 0x0000000000000000, 10, false, false, 0x0000000000000005, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0xfffffffffffffffb, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xfffffffffffffffb, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0xfffffffffffffffb, 10, 1),
    (true, false, false, 2, 0x8000000000000000, 0xffffffffffffffff, 14, false, false, 0xfffffffffffffffb, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x8000000000000000, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x8000000000000000, 14, 1),
    (true, false, false, 2, 0x8000000000000000, 0x0000000000000001, 1, false, false, 0x8000000000000000, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x8000000000000000, 1, 64),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, true, 2, 0x0000000000000064, 0x0000000000000007, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000064, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000064, 4, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000002, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000002, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000002, 4, 1),
    (true, false, false, 2, 0xffffffffffffff9c, 0x0000000000000007, 13, false, false, 0x0000000000000002, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0xffffffffffffff9c, 13, 62),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 13, 1),
    (true, false, false, 2, 0x0000000000000007, 0x0000000000000064, 13, false, false, 0x0000000000000000, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000007, 13, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000007, 13, 1),
    (true, false, false, 2, 0x0000000000000000, 0x0000000000000005, 0, false, false, 0x0000000000000007, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 0, 1),
    (true, false, false, 2, 0xffffffffffffffff, 0xffffffffffffffff, 4, false, false, 0x0000000000000000, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0xffffffffffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, true, 2, 0x8000000000000000, 0x0000000000000003, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x8000000000000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x8000000000000000, 7, 62),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000002, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000002, 7, 1),
    (true, false, false, 2, 0x00000000075bcd15, 0x00000000000003e8, 9, false, false, 0x0000000000000002, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x00000000075bcd15, 9, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000315, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000315, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000315, 9, 1),
    (true, false, false, 2, 0xffffffffffffffff, 0x0000000000000001, 15, false, false, 0x0000000000000315, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0xffffffffffffffff, 15, 64),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 15, 1),
    (true, false, false, 2, 0x0000000000000001, 0xffffffffffffffff, 1, false, false, 0x0000000000000000, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000001, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000001, 1, 1),
    (true, false, true, 3, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000001, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000000, 4, 1),
    (true, false, false, 3, 0x0000000000000005, 0x0000000000000000, 6, false, false, 0x0000000000000000, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000005, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000005, 6, 1),
    (true, false, false, 3, 0xfffffffffffffffb, 0x0000000000000000, 9, false, false, 0x0000000000000005, 6, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0xfffffffffffffffb, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0xfffffffffffffffb, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xfffffffffffffffb, 9, 1),
    (true, false, false, 3, 0x8000000000000000, 0xffffffffffffffff, 13, false, false, 0xfffffffffffffffb, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 13, 1),
    (true, false, false, 3, 0x8000000000000000, 0x0000000000000001, 15, false, false, 0x0000000000000000, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x8000000000000000, 15, 64),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, true, 3, 0x0000000000000064, 0x0000000000000007, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000064, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000064, 2, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000002, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000002, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000002, 2, 1),
    (true, false, false, 3, 0xffffffffffffff9c, 0x0000000000000007, 11, false, false, 0x0000000000000002, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0xffffffffffffff9c, 11, 6),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0xfffffffffffffffe, 11, 1),
    (true, false, false, 3, 0x0000000000000007, 0x0000000000000064, 3, false, false, 0xfffffffffffffffe, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000007, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000007, 3, 1),
    (true, false, false, 3, 0x0000000000000000, 0x0000000000000005, 6, false, false, 0x0000000000000007, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000000, 6, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000000, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 6, 1),
    (true, false, false, 3, 0xffffffffffffffff, 0xffffffffffffffff, 10, false, false, 0x0000000000000000, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 10, 1),
    (true, false, true, 3, 0x8000000000000000, 0x0000000000000003, 12, false, false, 0x0000000000000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x8000000000000000, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x8000000000000000, 12, 62),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xfffffffffffffffe, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0xfffffffffffffffe, 12, 1),
    (true, false, false, 3, 0x00000000075bcd15, 0x00000000000003e8, 14, false, false, 0xfffffffffffffffe, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x00000000075bcd15, 14, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000315, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000315, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000315, 14, 1),
    (true, false, false, 3, 0xffffffffffffffff, 0x0000000000000001, 4, false, false, 0x0000000000000315, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0xffffffffffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, false, 3, 0x0000000000000001, 0xffffffffffffffff, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000000, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 7, 1),
    (true, false, false, 2, 0x0013321247bbd91e, 0x00000000000001b0, 10, false, false, 0x0000000000000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0013321247bbd91e, 10, 45),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x00000000000000be, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x00000000000000be, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x00000000000000be, 10, 1),
    (true, false, false, 2, 0x00142017e9653929, 0x00029d43faab1aa7, 11, false, false, 0x00000000000000be, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x00142017e9653929, 11, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0001d33c0eb77e98, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0001d33c0eb77e98, 11, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0001d33c0eb77e98, 11, 1),
    (true, false, false, 0, 0x001587275638dcbf, 0x0000000000000148, 3, false, false, 0x0001d33c0eb77e98, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 45),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x000010cd636283cb, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x000010cd636283cb, 3, 1),
    (true, false, false, 3, 0x00000000000cbed2, 0x00000000000003a5, 3, false, false, 0x000010cd636283cb, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x00000000000cbed2, 3, 11),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x00000000000000f7, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x00000000000000f7, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x00000000000000f7, 3, 1),
    (true, false, false, 2, 0x001cd7a1f12a6a1a, 0x001111dd34ed0685, 2, false, false, 0x00000000000000f7, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x001cd7a1f12a6a1a, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x000bc5c4bc3d6395, 2, 1),
    (true, false, false, 3, 0x00020d8b96d44bc0, 0x001c551fe7bac1dc, 5, false, false, 0x000bc5c4bc3d6395, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x00020d8b96d44bc0, 5, 1),
    (true, false, false, 0, 0x001872d862a17456, 0x0000000000000065, 7, false, false, 0x00020d8b96d44bc0, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 47),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00003df800f9fe9e, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x00003df800f9fe9e, 7, 1),
    (true, false, false, 2, 0x001edd222e6f29fa, 0x000000000000034b, 9, false, false, 0x00003df800f9fe9e, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x001edd222e6f29fa, 9, 44),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x00000000000001f3, 9, 1),
    (true, false, false, 1, 0x00167729b4e5b2de, 0x001e65775a3ab58e, 7, false, false, 0x00000000000001f3, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 7, 1),
    (true, false, false, 1, 0x0001b46104a572c0, 0x001cfbb4cc39a31e, 10, false, false, 0x0000000000000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000000, 10, 1),
    (true, false, false, 1, 0x0007fe6273f51b74, 0x0000000000000193, 14, false, false, 0x0000000000000000, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000000, 14, 43),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x00000513efc58802, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x00000513efc58802, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x00000513efc58802, 14, 1),
    (true, false, false, 2, 0x00000000000e804d, 0x0000000000000344, 13, false, false, 0x00000513efc58802, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x00000000000e804d, 13, 11),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000000028d, 13, 1),
    (true, false, false, 0, 0x00002d228bc9ece3, 0x0000000000000199, 10, false, false, 0x000000000000028d, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 38),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000001c402f6ffe, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000001c402f6ffe, 10, 1),
    (true, false, false, 3, 0x00000000000eadbe, 0x0000000000000162, 3, false, false, 0x0000001c402f6ffe, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x00000000000eadbe, 3, 12),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x00000000000000a4, 3, 1),
    (true, false, false, 0, 0x00071fa643f1cf55, 0x00000000000000d6, 1, false, false, 0x00000000000000a4, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000000000000, 1, 44),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000008858fde7038, 1, 1),
    (true, false, false, 2, 0x000000000000d614, 0x0000000000000397, 15, false, false, 0x000008858fde7038, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x000000000000d614, 15, 7),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000247, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000247, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000247, 15, 1),
    (true, false, false, 0, 0x001992f1d004b748, 0x00000000000003e5, 10, false, false, 0x0000000000000247, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 44),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000006910f9d67a9, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000006910f9d67a9, 10, 1),
    (true, false, false, 3, 0x0000000000078b59, 0x0000000000000002, 9, false, false, 0x000006910f9d67a9, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000078b59, 9, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000001, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000001, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000001, 9, 1),
    (true, false, false, 1, 0x0018cb78b12fa01f, 0x00000000000001b9, 15, false, false, 0x0000000000000001, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 45),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x00000e64b33207e8, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x00000e64b33207e8, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x00000e64b33207e8, 15, 1),
    (true, false, false, 1, 0x000c1422e9e1c6e3, 0x00000000000000cb, 0, false, false, 0x00000e64b33207e8, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x0000000000000000, 0, 45),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x00000f3b71637a0b, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x00000f3b71637a0b, 0, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x00000f3b71637a0b, 0, 1),
    (true, false, false, 2, 0x000000000007db57, 0x0000000000000009, 1, false, false, 0x00000f3b71637a0b, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x000000000007db57, 1, 16),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000004, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000004, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000004, 1, 1),
    (true, false, false, 3, 0x000e5c02688cdbb9, 0x00022d210349f744, 5, false, false, 0x0000000000000004, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x000e5c02688cdbb9, 5, 3),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x00014d3c54d11021, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x00014d3c54d11021, 5, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x00014d3c54d11021, 5, 1),
    (true, false, false, 0, 0x001590530bb1995d, 0x000000000000024c, 12, false, false, 0x00014d3c54d11021, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 44),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x00000963681305eb, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x00000963681305eb, 12, 1),
    (true, false, false, 0, 0x00000000000bbc14, 0x0000000000000106, 11, false, false, 0x00000963681305eb, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x0000000000000000, 11, 12),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000b77, 11, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000b77, 11, 1),
    (true, false, false, 0, 0xffffffffffffffff, 0x0000000000000003, 10, false, false, 0x0000000000000b77, 11, 1),
    (true, false, false, 0, 0x0000000000000064, 0x0000000000000007, 11, false, false, 0x0000000000000000, 10, 1),
    (false, true, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x0000000000000001, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0x0000000000000002, 10, 2),
    (true, true, false, 0, 0x0000000000000064, 0x0000000000000007, 15, false, false, 0x0000000000000002, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, true, false, 0x0000000000000002, 10, 2),
    (true, false, false, 0, 0x0000000000000064, 0x0000000000000007, 2, false, false, 0x0000000000000002, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000000, 2, 5),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000000000000000e, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000000000e, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x000000000000000e, 2, 1),
    (true, false, false, 1, 0x0000000000000005, 0x0000000000000000, 11, false, false, 0x000000000000000e, 2, 1),
    (false, true, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0xffffffffffffffff, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, true, false, 0xffffffffffffffff, 11, 2),
    (true, false, false, 0, 0x0000000000000064, 0x0000000000000007, 15, false, false, 0xffffffffffffffff, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 5),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x000000000000000e, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, true, false, 0x000000000000000e, 15, 2),
];
// (valid, flush, out_rdy, opcode, a, b, id, exp_in_rdy, exp_out_vld, exp_res, exp_id, repeat)
const SERDIV32_REPLAY: &[(bool, bool, bool, u8, u64, u64, u8, bool, bool, u64, u8, u16)] = &[
    (true, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 0, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x00000000ffffffff, 0, 1),
    (true, false, false, 0, 0x0000000000000005, 0x0000000000000000, 2, false, false, 0x00000000ffffffff, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x00000000ffffffff, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x00000000ffffffff, 2, 1),
    (true, false, false, 0, 0x00000000fffffffb, 0x0000000000000000, 5, false, false, 0x00000000ffffffff, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x00000000ffffffff, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00000000ffffffff, 5, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x00000000ffffffff, 5, 1),
    (true, false, false, 0, 0x0000000080000000, 0x00000000ffffffff, 9, false, false, 0x00000000ffffffff, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 9, 1),
    (true, false, false, 0, 0x0000000080000000, 0x0000000000000001, 12, false, false, 0x0000000000000000, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 32),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000080000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000080000000, 12, 1),
    (true, false, true, 0, 0x0000000000000064, 0x0000000000000007, 15, false, false, 0x0000000080000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x0000000000000000, 15, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x000000000000000e, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000000000e, 15, 1),
    (true, false, false, 0, 0x00000000ffffff9c, 0x0000000000000007, 8, false, false, 0x000000000000000e, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 30),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000024924916, 8, 1),
    (true, false, false, 0, 0x0000000000000007, 0x0000000000000064, 8, false, false, 0x0000000024924916, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 8, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000000, 8, 1),
    (true, false, false, 0, 0x0000000000000000, 0x0000000000000005, 11, false, false, 0x0000000000000000, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000000, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000000, 11, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 11, 1),
    (true, false, false, 0, 0x00000000ffffffff, 0x00000000ffffffff, 15, false, false, 0x0000000000000000, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000001, 15, 1),
    (true, false, true, 0, 0x0000000080000000, 0x0000000000000003, 2, false, false, 0x0000000000000001, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000000, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 2, 30),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x000000002aaaaaaa, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x000000002aaaaaaa, 2, 1),
    (true, false, false, 0, 0x00000000075bcd15, 0x00000000000003e8, 4, false, false, 0x000000002aaaaaaa, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 4, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000001e240, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000000000001e240, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000001e240, 4, 1),
    (true, false, false, 0, 0x00000000ffffffff, 0x0000000000000001, 10, false, false, 0x000000000001e240, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 32),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x00000000ffffffff, 10, 1),
    (true, false, false, 0, 0x0000000000000001, 0x00000000ffffffff, 12, false, false, 0x00000000ffffffff, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 12, 1),
    (true, false, true, 1, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000000, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x00000000ffffffff, 15, 1),
    (true, false, false, 1, 0x0000000000000005, 0x0000000000000000, 1, false, false, 0x00000000ffffffff, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x00000000ffffffff, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x00000000ffffffff, 1, 1),
    (true, false, false, 1, 0x00000000fffffffb, 0x0000000000000000, 4, false, false, 0x00000000ffffffff, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x00000000ffffffff, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x00000000ffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00000000ffffffff, 4, 1),
    (true, false, false, 1, 0x0000000080000000, 0x00000000ffffffff, 8, false, false, 0x00000000ffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000080000000, 8, 1),
    (true, false, false, 1, 0x0000000080000000, 0x0000000000000001, 10, false, false, 0x0000000080000000, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 32),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000080000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000080000000, 10, 1),
    (true, false, true, 1, 0x0000000000000064, 0x0000000000000007, 13, false, false, 0x0000000080000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000000000000, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000000000000, 13, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x000000000000000e, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x000000000000000e, 13, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000000000e, 13, 1),
    (true, false, false, 1, 0x00000000ffffff9c, 0x0000000000000007, 6, false, false, 0x000000000000000e, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x0000000000000000, 6, 6),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x00000000fffffff2, 6, 1),
    (true, false, false, 1, 0x0000000000000007, 0x0000000000000064, 14, false, false, 0x00000000fffffff2, 6, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000000, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 14, 1),
    (true, false, false, 1, 0x0000000000000000, 0x0000000000000005, 1, false, false, 0x0000000000000000, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000000, 1, 1),
    (true, false, false, 1, 0x00000000ffffffff, 0x00000000ffffffff, 5, false, false, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000001, 5, 1),
    (true, false, true, 1, 0x0000000080000000, 0x0000000000000003, 7, false, false, 0x0000000000000001, 5, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000000000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 7, 30),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00000000d5555556, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x00000000d5555556, 7, 1),
    (true, false, false, 1, 0x00000000075bcd15, 0x00000000000003e8, 9, false, false, 0x00000000d5555556, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000000000001e240, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x000000000001e240, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000001e240, 9, 1),
    (true, false, false, 1, 0x00000000ffffffff, 0x0000000000000001, 15, false, false, 0x000000000001e240, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x00000000ffffffff, 15, 1),
    (true, false, false, 1, 0x0000000000000001, 0x00000000ffffffff, 2, false, false, 0x00000000ffffffff, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x00000000ffffffff, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x00000000ffffffff, 2, 1),
    (true, false, true, 2, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x00000000ffffffff, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 5, 1),
    (true, false, false, 2, 0x0000000000000005, 0x0000000000000000, 7, false, false, 0x0000000000000000, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000005, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000005, 7, 1),
    (true, false, false, 2, 0x00000000fffffffb, 0x0000000000000000, 10, false, false, 0x0000000000000005, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x00000000fffffffb, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x00000000fffffffb, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x00000000fffffffb, 10, 1),
    (true, false, false, 2, 0x0000000080000000, 0x00000000ffffffff, 14, false, false, 0x00000000fffffffb, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x0000000080000000, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000080000000, 14, 1),
    (true, false, false, 2, 0x0000000080000000, 0x0000000000000001, 1, false, false, 0x0000000080000000, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, false, 0x0000000080000000, 1, 32),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 1, 1),
    (true, false, true, 2, 0x0000000000000064, 0x0000000000000007, 4, false, false, 0x0000000000000000, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000064, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000000000064, 4, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000002, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000002, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000002, 4, 1),
    (true, false, false, 2, 0x00000000ffffff9c, 0x0000000000000007, 13, false, false, 0x0000000000000002, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x00000000ffffff9c, 13, 30),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000002, 13, 1),
    (true, false, false, 2, 0x0000000000000007, 0x0000000000000064, 13, false, false, 0x0000000000000002, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000007, 13, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x0000000000000007, 13, 1),
    (true, false, false, 2, 0x0000000000000000, 0x0000000000000005, 0, false, false, 0x0000000000000007, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 0, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000000, 0, 1),
    (true, false, false, 2, 0x00000000ffffffff, 0x00000000ffffffff, 4, false, false, 0x0000000000000000, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x00000000ffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, true, 2, 0x0000000080000000, 0x0000000000000003, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, false, 0x0000000080000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000080000000, 7, 30),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000002, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000002, 7, 1),
    (true, false, false, 2, 0x00000000075bcd15, 0x00000000000003e8, 9, false, false, 0x0000000000000002, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x00000000075bcd15, 9, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000315, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000315, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000315, 9, 1),
    (true, false, false, 2, 0x00000000ffffffff, 0x0000000000000001, 15, false, false, 0x0000000000000315, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x00000000ffffffff, 15, 32),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 15, 1),
    (true, false, false, 2, 0x0000000000000001, 0x00000000ffffffff, 1, false, false, 0x0000000000000000, 15, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000001, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000001, 1, 1),
    (true, false, true, 3, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000001, 1, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000000, 4, 1),
    (true, false, false, 3, 0x0000000000000005, 0x0000000000000000, 6, false, false, 0x0000000000000000, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000005, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000005, 6, 1),
    (true, false, false, 3, 0x00000000fffffffb, 0x0000000000000000, 9, false, false, 0x0000000000000005, 6, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x00000000fffffffb, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x00000000fffffffb, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x00000000fffffffb, 9, 1),
    (true, false, false, 3, 0x0000000080000000, 0x00000000ffffffff, 13, false, false, 0x00000000fffffffb, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x0000000000000000, 13, 1),
    (true, false, false, 3, 0x0000000080000000, 0x0000000000000001, 15, false, false, 0x0000000000000000, 13, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, false, 0x0000000080000000, 15, 32),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000000, 15, 1),
    (true, false, true, 3, 0x0000000000000064, 0x0000000000000007, 2, false, false, 0x0000000000000000, 15, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, false, 0x0000000000000064, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000064, 2, 4),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000002, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000002, 2, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000000000002, 2, 1),
    (true, false, false, 3, 0x00000000ffffff9c, 0x0000000000000007, 11, false, false, 0x0000000000000002, 2, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, false, 0x00000000ffffff9c, 11, 6),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x00000000fffffffe, 11, 1),
    (true, false, false, 3, 0x0000000000000007, 0x0000000000000064, 3, false, false, 0x00000000fffffffe, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000007, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000007, 3, 1),
    (true, false, false, 3, 0x0000000000000000, 0x0000000000000005, 6, false, false, 0x0000000000000007, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x0000000000000000, 6, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000000, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 6, 1),
    (true, false, false, 3, 0x00000000ffffffff, 0x00000000ffffffff, 10, false, false, 0x0000000000000000, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000000, 10, 1),
    (true, false, true, 3, 0x0000000080000000, 0x0000000000000003, 12, false, false, 0x0000000000000000, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000080000000, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, false, 0x0000000080000000, 12, 30),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x00000000fffffffe, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x00000000fffffffe, 12, 1),
    (true, false, false, 3, 0x00000000075bcd15, 0x00000000000003e8, 14, false, false, 0x00000000fffffffe, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x00000000075bcd15, 14, 18),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x0000000000000315, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000315, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000315, 14, 1),
    (true, false, false, 3, 0x00000000ffffffff, 0x0000000000000001, 4, false, false, 0x0000000000000315, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x00000000ffffffff, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x0000000000000000, 4, 1),
    (true, false, false, 3, 0x0000000000000001, 0x00000000ffffffff, 7, false, false, 0x0000000000000000, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000000, 7, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000000, 7, 1),
    (true, false, false, 2, 0x00000000769a1dc3, 0x00000000000002d0, 10, false, false, 0x0000000000000000, 7, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x00000000769a1dc3, 10, 22),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x00000000000000d3, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x00000000000000d3, 10, 1),
    (true, false, false, 1, 0x00000000354c4151, 0x0000000000000362, 3, false, false, 0x00000000000000d3, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 21),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x00000000000fc167, 3, 1),
    (true, false, false, 1, 0x0000000073b7aa03, 0x00000000000002c4, 10, false, false, 0x00000000000fc167, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 22),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x000000000029d761, 10, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x000000000029d761, 10, 1),
    (true, false, false, 3, 0x000000005ff86dd5, 0x00000000a67f4e8c, 3, false, false, 0x000000000029d761, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x000000005ff86dd5, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000677bc61, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x000000000677bc61, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000677bc61, 3, 1),
    (true, false, false, 1, 0x000000000003c0a5, 0x00000000000003a7, 8, false, false, 0x000000000677bc61, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x0000000000000000, 8, 9),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000107, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x0000000000000107, 8, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000107, 8, 1),
    (true, false, false, 3, 0x0000000039352567, 0x00000000000003de, 5, false, false, 0x0000000000000107, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, false, 0x0000000039352567, 5, 21),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000000000055, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x0000000000000055, 5, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x0000000000000055, 5, 1),
    (true, false, false, 3, 0x00000000b312378c, 0x000000000000035f, 14, false, false, 0x0000000000000055, 5, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x00000000b312378c, 14, 23),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x00000000fffffd18, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x00000000fffffd18, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x00000000fffffd18, 14, 1),
    (true, false, false, 0, 0x00000000000537d7, 0x0000000000000209, 9, false, false, 0x00000000fffffd18, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, false, 0x0000000000000000, 9, 10),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x0000000000000290, 9, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x0000000000000290, 9, 1),
    (true, false, false, 1, 0x000000005b23aacc, 0x0000000000000054, 6, false, false, 0x0000000000000290, 9, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, false, 0x0000000000000000, 6, 25),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x000000000115c208, 6, 1),
    (true, false, false, 0, 0x000000000b1fae6d, 0x00000000c2fee9ee, 1, false, false, 0x000000000115c208, 6, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x0000000000000000, 1, 1),
    (true, false, false, 0, 0x00000000e4ac6607, 0x00000000000003c9, 3, false, false, 0x0000000000000000, 1, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 23),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x00000000003c69c7, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x00000000003c69c7, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x00000000003c69c7, 3, 1),
    (true, false, false, 2, 0x000000009d8f6fc3, 0x0000000000000294, 14, false, false, 0x00000000003c69c7, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, false, 0x000000009d8f6fc3, 14, 23),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x000000000000019b, 14, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000000019b, 14, 1),
    (true, false, false, 3, 0x00000000796858f3, 0x0000000076b4322c, 8, false, false, 0x000000000000019b, 14, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, false, 0x00000000796858f3, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x0000000002b426c7, 8, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x0000000002b426c7, 8, 1),
    (true, false, false, 1, 0x00000000000ec233, 0x00000000000002bb, 12, false, false, 0x0000000002b426c7, 8, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000000, 12, 11),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x0000000000000567, 12, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x0000000000000567, 12, 1),
    (true, false, false, 1, 0x00000000b2227002, 0x0000000000000151, 10, false, false, 0x0000000000000567, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, false, 0x0000000000000000, 10, 24),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x00000000ffc4d998, 10, 1),
    (true, false, false, 1, 0x00000000f8e3a1ee, 0x000000000000024a, 4, false, false, 0x00000000ffc4d998, 10, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 5, false, false, 0x0000000000000000, 4, 19),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x00000000fffce4c2, 4, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x00000000fffce4c2, 4, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x00000000fffce4c2, 4, 1),
    (true, false, false, 0, 0x00000000ffffffff, 0x0000000000000003, 11, false, false, 0x00000000fffce4c2, 4, 1),
    (true, false, false, 0, 0x0000000000000064, 0x0000000000000007, 12, false, false, 0x0000000000000000, 11, 1),
    (false, true, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, false, 0x0000000000000001, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x0000000000000002, 11, 2),
    (true, true, false, 0, 0x0000000000000064, 0x0000000000000007, 0, false, false, 0x0000000000000002, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, true, false, 0x0000000000000002, 11, 2),
    (true, false, false, 0, 0x0000000000000064, 0x0000000000000007, 3, false, false, 0x0000000000000002, 11, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, false, 0x0000000000000000, 3, 5),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000000000e, 3, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x000000000000000e, 3, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x000000000000000e, 3, 1),
    (true, false, false, 1, 0x0000000000000005, 0x0000000000000000, 12, false, false, 0x000000000000000e, 3, 1),
    (false, true, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x00000000ffffffff, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, true, false, 0x00000000ffffffff, 12, 2),
    (true, false, false, 0, 0x0000000000000064, 0x0000000000000007, 0, false, false, 0x00000000ffffffff, 12, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, false, 0x0000000000000000, 0, 5),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 7, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 8, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 9, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 10, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 11, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 12, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 13, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 14, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 15, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 0, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 1, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 2, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 3, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 4, false, true, 0x000000000000000e, 0, 1),
    (false, false, true, 0, 0x0000000000000000, 0x0000000000000000, 5, false, true, 0x000000000000000e, 0, 1),
    (false, false, false, 0, 0x0000000000000000, 0x0000000000000000, 6, true, false, 0x000000000000000e, 0, 2),
];
// (valid, op, a, b, id, exp_valid, exp_result, exp_id, repeat)
const MUL32_REPLAY: &[(bool, u8, u32, u32, u8, bool, u32, u8, u16)] = &[
    (true, 0, 0x00000000, 0x00000000, 0, false, 0x00000000, 0, 1),
    (true, 0, 0x00000001, 0xfffffffe, 1, true, 0x00000000, 0, 1),
    (true, 0, 0x00000002, 0x0000ffff, 2, true, 0xfffffffe, 1, 1),
    (true, 0, 0x00000007, 0x00000002, 3, true, 0x0001fffe, 2, 1),
    (true, 0, 0xffffffff, 0x7fffffff, 4, true, 0x0000000e, 3, 1),
    (true, 0, 0xfffffffe, 0x000f4240, 5, true, 0x80000001, 4, 1),
    (true, 0, 0x80000000, 0xffffffff, 6, true, 0xffe17b80, 5, 1),
    (true, 0, 0x7fffffff, 0xaaaaaaaa, 7, true, 0x80000000, 6, 1),
    (true, 0, 0x12345678, 0x00000001, 8, true, 0x55555556, 7, 1),
    (true, 0, 0xaaaaaaaa, 0x80000000, 9, true, 0x12345678, 8, 1),
    (true, 0, 0x0000ffff, 0x00010000, 10, true, 0x00000000, 9, 1),
    (true, 0, 0x00010000, 0x00000007, 11, true, 0xffff0000, 10, 1),
    (true, 0, 0x000f4240, 0x12345678, 12, true, 0x00070000, 11, 1),
    (false, 0, 0x00000000, 0x00000000, 13, true, 0x1c688e00, 12, 1),
    (true, 1, 0x00000000, 0x00000001, 14, false, 0x00000000, 13, 1),
    (true, 1, 0x00000001, 0x80000000, 15, true, 0x00000000, 14, 1),
    (true, 1, 0x00000002, 0x00010000, 0, true, 0xffffffff, 15, 1),
    (true, 1, 0x00000007, 0x00000007, 1, true, 0x00000000, 0, 1),
    (true, 1, 0xffffffff, 0x12345678, 2, true, 0x00000000, 1, 1),
    (true, 1, 0xfffffffe, 0x00000000, 3, true, 0xffffffff, 2, 1),
    (true, 1, 0x80000000, 0xfffffffe, 4, true, 0x00000000, 3, 1),
    (true, 1, 0x7fffffff, 0x0000ffff, 5, true, 0x00000001, 4, 1),
    (true, 1, 0x12345678, 0x00000002, 6, true, 0x00007fff, 5, 1),
    (true, 1, 0xaaaaaaaa, 0x7fffffff, 7, true, 0x00000000, 6, 1),
    (true, 1, 0x0000ffff, 0x000f4240, 8, true, 0xd5555555, 7, 1),
    (true, 1, 0x00010000, 0xffffffff, 9, true, 0x0000000f, 8, 1),
    (true, 1, 0x000f4240, 0xaaaaaaaa, 10, true, 0xffffffff, 9, 1),
    (false, 0, 0x00000000, 0x00000000, 11, true, 0xfffae9ea, 10, 1),
    (true, 2, 0x00000000, 0x00000002, 12, false, 0x00000000, 11, 1),
    (true, 2, 0x00000001, 0x7fffffff, 13, true, 0x00000000, 12, 1),
    (true, 2, 0x00000002, 0x000f4240, 14, true, 0x00000000, 13, 1),
    (true, 2, 0x00000007, 0xffffffff, 15, true, 0x00000000, 14, 1),
    (true, 2, 0xffffffff, 0xaaaaaaaa, 0, true, 0x00000006, 15, 1),
    (true, 2, 0xfffffffe, 0x00000001, 1, true, 0xffffffff, 0, 1),
    (true, 2, 0x80000000, 0x80000000, 2, true, 0xffffffff, 1, 1),
    (true, 2, 0x7fffffff, 0x00010000, 3, true, 0xc0000000, 2, 1),
    (true, 2, 0x12345678, 0x00000007, 4, true, 0x00007fff, 3, 1),
    (true, 2, 0xaaaaaaaa, 0x12345678, 5, true, 0x00000000, 4, 1),
    (true, 2, 0x0000ffff, 0x00000000, 6, true, 0xf9ee8dd7, 5, 1),
    (true, 2, 0x00010000, 0xfffffffe, 7, true, 0x00000000, 6, 1),
    (true, 2, 0x000f4240, 0x0000ffff, 8, true, 0x0000ffff, 7, 1),
    (false, 0, 0x00000000, 0x00000000, 9, true, 0x0000000f, 8, 1),
    (true, 3, 0x00000000, 0x00000007, 10, false, 0x00000000, 9, 1),
    (true, 3, 0x00000001, 0x12345678, 11, true, 0x00000000, 10, 1),
    (true, 3, 0x00000002, 0x00000000, 12, true, 0x00000000, 11, 1),
    (true, 3, 0x00000007, 0xfffffffe, 13, true, 0x00000000, 12, 1),
    (true, 3, 0xffffffff, 0x0000ffff, 14, true, 0x00000006, 13, 1),
    (true, 3, 0xfffffffe, 0x00000002, 15, true, 0x0000fffe, 14, 1),
    (true, 3, 0x80000000, 0x7fffffff, 0, true, 0x00000001, 15, 1),
    (true, 3, 0x7fffffff, 0x000f4240, 1, true, 0x3fffffff, 0, 1),
    (true, 3, 0x12345678, 0xffffffff, 2, true, 0x0007a11f, 1, 1),
    (true, 3, 0xaaaaaaaa, 0xaaaaaaaa, 3, true, 0x12345677, 2, 1),
    (true, 3, 0x0000ffff, 0x00000001, 4, true, 0x71c71c70, 3, 1),
    (true, 3, 0x00010000, 0x80000000, 5, true, 0x00000000, 4, 1),
    (true, 3, 0x000f4240, 0x00010000, 6, true, 0x00008000, 5, 1),
    (false, 0, 0x00000000, 0x00000000, 7, true, 0x0000000f, 6, 1),
    (true, 4, 0x00000000, 0xffffffff, 8, false, 0x00000000, 7, 1),
    (true, 4, 0x00000001, 0xaaaaaaaa, 9, true, 0x00000000, 8, 1),
    (true, 4, 0x00000002, 0x00000001, 10, true, 0xaaaaaaaa, 9, 1),
    (true, 4, 0x00000007, 0x80000000, 11, true, 0x00000002, 10, 1),
    (true, 4, 0xffffffff, 0x00010000, 12, true, 0x80000000, 11, 1),
    (true, 4, 0xfffffffe, 0x00000007, 13, true, 0xffff0000, 12, 1),
    (true, 4, 0x80000000, 0x12345678, 14, true, 0xfffffff2, 13, 1),
    (true, 4, 0x7fffffff, 0x00000000, 15, true, 0x00000000, 14, 1),
    (true, 4, 0x12345678, 0xfffffffe, 0, true, 0x00000000, 15, 1),
    (true, 4, 0xaaaaaaaa, 0x0000ffff, 1, true, 0xdb975310, 0, 1),
    (true, 4, 0x0000ffff, 0x00000002, 2, true, 0xffff5556, 1, 1),
    (true, 4, 0x00010000, 0x7fffffff, 3, true, 0x0001fffe, 2, 1),
    (true, 4, 0x000f4240, 0x000f4240, 4, true, 0xffff0000, 3, 1),
    (false, 0, 0x00000000, 0x00000000, 5, true, 0xd4a51000, 4, 1),
    (true, 5, 0x00000000, 0xfffffffe, 6, false, 0x00000000, 5, 1),
    (true, 5, 0x00000001, 0x0000ffff, 7, true, 0x00000000, 6, 1),
    (true, 5, 0x00000002, 0x00000002, 8, true, 0x0000ffff, 7, 1),
    (true, 5, 0x00000007, 0x7fffffff, 9, true, 0x00000004, 8, 1),
    (true, 5, 0xffffffff, 0x000f4240, 10, true, 0x7ffffffd, 9, 1),
    (true, 5, 0xfffffffe, 0xffffffff, 11, true, 0xfffac1c0, 10, 1),
    (true, 5, 0x80000000, 0xaaaaaaaa, 12, true, 0xaaaaaaaa, 11, 1),
    (true, 5, 0x7fffffff, 0x00000001, 13, true, 0x00000000, 12, 1),
    (true, 5, 0x12345678, 0x80000000, 14, true, 0x7fffffff, 13, 1),
    (true, 5, 0xaaaaaaaa, 0x00010000, 15, true, 0x00000000, 14, 1),
    (true, 5, 0x0000ffff, 0x00000007, 0, true, 0xaaaa0000, 15, 1),
    (true, 5, 0x00010000, 0x12345678, 1, true, 0x0002fffd, 0, 1),
    (true, 5, 0x000f4240, 0x00000000, 2, true, 0x56780000, 1, 1),
    (false, 0, 0x00000000, 0x00000000, 3, true, 0x00000000, 2, 1),
    (true, 6, 0x00000000, 0x80000000, 4, false, 0x00000000, 3, 1),
    (true, 6, 0x00000001, 0x00010000, 5, true, 0x00000000, 4, 1),
    (true, 6, 0x00000002, 0x00000007, 6, true, 0x00000000, 5, 1),
    (true, 6, 0x00000007, 0x12345678, 7, true, 0x00000000, 6, 1),
    (true, 6, 0xffffffff, 0x00000000, 8, true, 0x00000000, 7, 1),
    (true, 6, 0xfffffffe, 0xfffffffe, 9, true, 0x00000000, 8, 1),
    (true, 6, 0x80000000, 0x0000ffff, 10, true, 0x55555555, 9, 1),
    (true, 6, 0x7fffffff, 0x00000002, 11, true, 0x00007fff, 10, 1),
    (true, 6, 0x12345678, 0x7fffffff, 12, true, 0x00000000, 11, 1),
    (true, 6, 0xaaaaaaaa, 0x000f4240, 13, true, 0x0709e6eb, 12, 1),
    (true, 6, 0x0000ffff, 0xffffffff, 14, true, 0x00062bd5, 13, 1),
    (true, 6, 0x00010000, 0xaaaaaaaa, 15, true, 0x00005555, 14, 1),
    (true, 6, 0x000f4240, 0x00000001, 0, true, 0x0000aaaa, 15, 1),
    (false, 0, 0x00000000, 0x00000000, 1, true, 0x00000000, 0, 1),
    (true, 7, 0x00000000, 0x7fffffff, 2, false, 0x00000000, 1, 1),
    (true, 7, 0x00000001, 0x000f4240, 3, true, 0x00000000, 2, 1),
    (true, 7, 0x00000002, 0xffffffff, 4, true, 0x00000000, 3, 1),
    (true, 7, 0x00000007, 0xaaaaaaaa, 5, true, 0x00000003, 4, 1),
    (true, 7, 0xffffffff, 0x00000001, 6, true, 0x00000006, 5, 1),
    (true, 7, 0xfffffffe, 0x80000000, 7, true, 0x00000001, 6, 1),
    (true, 7, 0x80000000, 0x00010000, 8, true, 0xfffffffe, 7, 1),
    (true, 7, 0x7fffffff, 0x00000007, 9, true, 0x00010000, 8, 1),
    (true, 7, 0x12345678, 0x12345678, 10, true, 0x00000002, 9, 1),
    (true, 7, 0xaaaaaaaa, 0x00000000, 11, true, 0x02080a20, 10, 1),
    (true, 7, 0x0000ffff, 0xfffffffe, 12, true, 0x00000000, 11, 1),
    (true, 7, 0x00010000, 0x0000ffff, 13, true, 0x0000aaaa, 12, 1),
    (true, 7, 0x000f4240, 0x00000002, 14, true, 0x00000001, 13, 1),
    (false, 0, 0x00000000, 0x00000000, 15, true, 0x00000000, 14, 1),
    (true, 6, 0xbcba7132, 0x820c2a15, 0, false, 0x00000000, 15, 1),
    (true, 3, 0x176c6c58, 0x4685999e, 1, true, 0x5f234843, 0, 1),
    (true, 5, 0xf0e649ff, 0x5f66d4e9, 2, true, 0x0673df02, 1, 1),
    (true, 5, 0xa9792e65, 0x224ebc70, 3, true, 0xabb1f5a7, 2, 1),
    (true, 3, 0x2843e4b1, 0xa1d79f7a, 4, true, 0x8e187fb0, 3, 1),
    (true, 1, 0x8d3d7d71, 0x7e969892, 5, true, 0x19749ced, 4, 1),
    (true, 6, 0x7a8cd51d, 0x7fb7b20c, 6, true, 0xc740c160, 5, 1),
    (true, 3, 0xce2b8292, 0xd9735286, 7, true, 0x14df4de5, 6, 1),
    (true, 1, 0x17baad96, 0x52617163, 8, true, 0xaf1fc1af, 7, 1),
    (true, 7, 0xe7d84d59, 0xdff71351, 9, true, 0x07a2d3d8, 8, 1),
    (true, 7, 0x2e2b4ef1, 0x9e428ec4, 10, true, 0x8368bce9, 9, 1),
    (true, 2, 0xa1c523dd, 0x7f431878, 11, true, 0x28d2e4be, 10, 1),
    (true, 6, 0x8c5f3882, 0x7b0017f2, 12, true, 0xd1281a61, 11, 1),
    (true, 6, 0xac62d2b0, 0xb2ccc3fe, 13, true, 0x3fafc928, 12, 1),
    (true, 2, 0x2391d81d, 0xa7ec8730, 14, true, 0x48595c79, 13, 1),
    (true, 1, 0xf88efce7, 0xa014ac66, 15, true, 0x17550136, 14, 1),
    (false, 0, 0x00000000, 0x00000000, 0, true, 0x02c9c752, 15, 1),
    (true, 5, 0x610fd344, 0xfaab225a, 1, false, 0x00000000, 0, 1),
    (true, 5, 0xd80facb6, 0x44e48e0d, 2, true, 0x31cad1e8, 1, 1),
    (true, 6, 0xd1017f71, 0x4c0e4ec2, 3, true, 0xf8017fde, 2, 1),
    (true, 7, 0xde81f471, 0x5e7ddc5e, 4, true, 0x31880fa5, 3, 1),
    (true, 6, 0xc3d4ab7b, 0x2eb747e9, 5, true, 0x7cbfe358, 4, 1),
    (true, 1, 0x5f8c179c, 0xafd27e17, 6, true, 0x1c9b1f9b, 5, 1),
    (true, 6, 0x075623a7, 0x7c8fb1c2, 7, true, 0xe2133c82, 6, 1),
    (true, 6, 0xc3aa1eb9, 0x43bd6e6d, 8, true, 0x016e4107, 7, 1),
    (true, 5, 0xacdc70b7, 0xf9bad2c3, 9, true, 0x31de1f14, 8, 1),
    (true, 3, 0x1a6496cd, 0xd6887314, 10, true, 0x0a1ab999, 9, 1),
    (true, 5, 0x28e9e7f0, 0x9a0263dd, 11, true, 0x161e275c, 10, 1),
    (true, 3, 0x9bf3a15d, 0xd485ec40, 12, true, 0xdcdf2cb0, 11, 1),
    (true, 3, 0x14e0bb17, 0x316d6086, 13, true, 0x8177571f, 12, 1),
    (true, 3, 0x4a14046c, 0xa274a4a4, 14, true, 0x0407ef5e, 13, 1),
    (true, 2, 0x1f09086f, 0xf740d6b2, 15, true, 0x2f026b82, 14, 1),
    (true, 7, 0x804e3a7d, 0x8aeda175, 0, true, 0x1df9936c, 15, 1),
    (true, 7, 0x7d28eabc, 0x6aaab6d5, 1, true, 0x8aa63cbc, 0, 1),
    (false, 0, 0x00000000, 0x00000000, 2, true, 0x279c4998, 1, 1),
    (true, 6, 0x541bf266, 0x8d53c65b, 3, false, 0x00000000, 2, 1),
    (true, 2, 0x5056a3e2, 0xa4144ec4, 4, true, 0x29b9d715, 3, 1),
    (true, 2, 0x28fe81ac, 0x0212ef2c, 5, true, 0x337de079, 4, 1),
    (true, 5, 0xa82cc34e, 0xa1e8a06a, 6, true, 0x00550535, 5, 1),
    (false, 0, 0x00000000, 0x00000000, 7, true, 0x6f69e6ac, 6, 1),
    (true, 3, 0x79d797e0, 0x0c8ba438, 8, false, 0x00000000, 7, 1),
    (true, 4, 0x55dbfff7, 0x5b9728c2, 9, true, 0x05f89156, 8, 1),
    (true, 6, 0xe4b7389d, 0xe05c322c, 10, true, 0x3867912e, 9, 1),
    (true, 1, 0xa88e1fcd, 0x3d168ca4, 11, true, 0x57d377ae, 10, 1),
    (true, 2, 0xb43ae206, 0x8afe4a41, 12, true, 0xeb2229c0, 11, 1),
    (true, 1, 0xcf7ad2d1, 0x773e5181, 13, true, 0xd6dc7a49, 12, 1),
    (true, 2, 0x4da8cd3f, 0xa216d3cc, 14, true, 0xe966484b, 13, 1),
    (true, 7, 0x9cbc9c68, 0x491a2bee, 15, true, 0x312bbea3, 14, 1),
    (true, 3, 0xdccfebec, 0xd75aa4a0, 0, true, 0x46b4fd37, 15, 1),
    (true, 0, 0xb3714074, 0xd6c7a6ff, 1, true, 0xb9c0ce3b, 0, 1),
    (true, 1, 0x91957831, 0xd4e0d112, 2, true, 0x3fc66b8c, 1, 1),
    (true, 0, 0xcf00535b, 0x824d7447, 3, true, 0x129957f4, 2, 1),
    (true, 7, 0xda8484b3, 0x90cefbf6, 4, true, 0xd73b5a3d, 3, 1),
    (true, 2, 0x5383ca00, 0xfd6cbbdb, 5, true, 0xc16b5142, 4, 1),
    (true, 2, 0xb69f8c94, 0x759fa69f, 6, true, 0x52acb783, 5, 1),
    (true, 3, 0x659289c7, 0xc5ac6c4f, 7, true, 0xde492895, 6, 1),
    (false, 0, 0x00000000, 0x00000000, 8, true, 0x4e6e2d73, 7, 1),
    (true, 2, 0xa44280e2, 0x0021f2b4, 9, false, 0x00000000, 8, 1),
    (true, 4, 0x23de8ab6, 0x63cfb077, 10, true, 0xfff3d598, 9, 1),
    (true, 7, 0x7d56b912, 0xad494e36, 11, true, 0x36f99a9a, 10, 1),
    (false, 0, 0x00000000, 0x00000000, 12, true, 0x66ffdb94, 11, 1),
    (true, 5, 0x37b8ba1d, 0xde30b017, 13, false, 0x00000000, 12, 1),
    (true, 4, 0x207ccc22, 0x2f57276d, 14, true, 0x683c7783, 13, 1),
    (true, 7, 0xdb0a527f, 0x32f6452d, 15, true, 0x75ca187a, 14, 1),
    (false, 0, 0x00000000, 0x00000000, 0, true, 0x2e510590, 15, 1),
    (false, 0, 0x00000000, 0x00000000, 1, false, 0x00000000, 0, 1),
];
