//! Tests for `ratchet_stdlib::ram_rom_ecc` (RAM tranche items
//! 4-6: ROM, ECC/parity RAM, SRAM arbiter).
//!
//! Equivalence judge: stimulus replay against the original
//! prim SV under Verilator (ROM exact; arbiter PPC exact after
//! one idle post-reset cycle, first-cycle steering loss in
//! prim not replicated; ECC/parity exact against a one-line
//! patched `prim_ram_1p_adv` — upstream `inst_rdata` width
//! truncation bug at f23c56c, see module header), with these
//! directed + seeded-randomized golden-model tests as the
//! regression form: independent cycle models of `prim_rom`,
//! `prim_ram_1p_adv` (ECC functional contract + parity form,
//! all pipeline configurations), and `prim_sram_arbiter`+PPC
//! (mask-register grant order, contention/fairness, stall
//! lock, steering, overflow backpressure), plus ECC
//! single/double-bit flip injection into storage (testbench
//! poke of the `mem` state field, not an interface) at every
//! stored-bit position for W=16 and sampled positions/pairs
//! for W=32. Result at landing: 18/18 pass in debug and
//! release; driver check clean.

use ratchet::{bind, Bits, Caller, ExternalId, Sim};
use ratchet_stdlib::ram_rom_ecc::{
    EccRam16CL, EccRam32CL, EccRamCL, ParityRam32CL, RamReq, RamRsp, RomAsyncCL, RomSyncCL,
    SramArbiterCL,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

fn lcg(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state >> 33
}

fn rd<const W: usize>(addr: u32) -> RamReq<W> {
    RamReq {
        write: false,
        addr,
        wdata: Bits::ZERO,
        wmask: Bits::ONES,
    }
}

fn wr<const W: usize>(addr: u32, data: u64) -> RamReq<W> {
    RamReq {
        write: true,
        addr,
        wdata: Bits::from_u64(data),
        wmask: Bits::ONES,
    }
}

// ============================ ROM ============================

#[test]
fn rom_async_reads_contents() {
    let contents: [Bits<16>; 5] = [
        Bits::from_u64(0x1111),
        Bits::from_u64(0x2222),
        Bits::from_u64(0x3333),
        Bits::from_u64(0x4444),
        Bits::from_u64(0x5555),
    ];
    let mut sim = Sim::new();
    let rom = sim.add(RomAsyncCL::<16, 5>::construct(contents));
    let mut read = Caller::unbound();
    bind(&mut read, &rom, RomAsyncCL::<16, 5>::read_ref());
    sim.declare_external(&read);
    sim.elaborate().expect("elaborate");
    for cyc in 0..20u32 {
        let addr = cyc % 5;
        let mut got = None;
        sim.tick_with(|| {
            got = read.try_call(addr);
        });
        assert_eq!(got, Some(contents[addr as usize]), "cycle {cyc}");
    }
}

#[test]
#[should_panic(expected = "ROM address out of range")]
fn rom_async_oob_faults() {
    let mut sim = Sim::new();
    let rom = sim.add(RomAsyncCL::<16, 4>::construct([Bits::ZERO; 4]));
    let mut read = Caller::unbound();
    bind(&mut read, &rom, RomAsyncCL::<16, 4>::read_ref());
    sim.declare_external(&read);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        let _ = read.try_call(4);
    });
}

#[test]
fn rom_sync_prim_timing_hold_and_reset() {
    // Non-power-of-two depth; contents survive reset tick.
    let contents: [Bits<32>; 6] = std::array::from_fn(|i| Bits::from_u64(0xA000 + i as u64));
    let mut sim = Sim::new();
    let rom = sim.add(RomSyncCL::<32, 6>::construct(contents));
    let mut req = Caller::unbound();
    let mut rsp = Caller::unbound();
    let mut rvalid = Caller::unbound();
    let mut rdata = Caller::unbound();
    bind(&mut req, &rom, RomSyncCL::<32, 6>::req_ref());
    bind(&mut rsp, &rom, RomSyncCL::<32, 6>::rsp_ref());
    bind(&mut rvalid, &rom, RomSyncCL::<32, 6>::rvalid_ref());
    bind(&mut rdata, &rom, RomSyncCL::<32, 6>::rdata_ref());
    sim.declare_external(&req);
    sim.declare_external(&rsp);
    sim.declare_external(&rvalid);
    sim.declare_external(&rdata);
    sim.elaborate().expect("elaborate");

    // Golden: rvalid pulse one cycle after req; rdata holds.
    let mut rng = 0x1234_5678u64;
    let mut exp_valid = false;
    let mut exp_data = Bits::<32>::ZERO;
    for cyc in 0..300 {
        let do_req = lcg(&mut rng) % 3 != 0;
        let addr = (lcg(&mut rng) % 6) as u32;
        let take = lcg(&mut rng) % 2 == 0;
        let (ev, ed) = (exp_valid, exp_data);
        let mut obs = None;
        sim.tick_with(|| {
            let v = rvalid.try_call(()).expect("rvalid query");
            let d = rdata.try_call(()).expect("rdata query");
            let taken = if take { rsp.try_call(()) } else { None };
            // Signals hold for the whole cycle, after rsp().
            assert_eq!(rvalid.try_call(()), Some(v));
            assert_eq!(rdata.try_call(()), Some(d));
            if do_req {
                assert!(req.try_call(addr).is_some(), "req always accepted");
            }
            obs = Some((v, d, taken));
        });
        let (v, d, taken) = obs.expect("tick ran");
        assert_eq!(v, ev, "cycle {cyc} rvalid");
        assert_eq!(d, ed, "cycle {cyc} rdata (hold)");
        assert_eq!(
            taken,
            if take && ev { Some(ed) } else { None },
            "cycle {cyc} rsp"
        );
        exp_valid = do_req;
        if do_req {
            exp_data = contents[addr as usize];
        }
    }
    // Reset: rvalid clears, contents survive.
    sim.tick_reset();
    let mut obs = None;
    sim.tick_with(|| {
        obs = Some((
            rvalid.try_call(()).expect("rvalid"),
            req.try_call(3).is_some(),
        ));
    });
    assert_eq!(obs, Some((false, true)));
    let mut got = None;
    sim.tick_with(|| {
        got = rsp.try_call(());
    });
    assert_eq!(got, Some(contents[3]));
}

// ====================== ECC / parity RAM ======================

struct RamHandles<const W: usize> {
    req: Caller<RamReq<W>, ()>,
    rsp: Caller<(), RamRsp<W>>,
    rvalid: Caller<(), bool>,
    rdata: Caller<(), Bits<W>>,
    rerror: Caller<(), Bits<2>>,
}

macro_rules! ram_handles {
    ($sim:expr, $comp:expr, $ty:ty) => {{
        let mut h = RamHandles {
            req: Caller::unbound(),
            rsp: Caller::unbound(),
            rvalid: Caller::unbound(),
            rdata: Caller::unbound(),
            rerror: Caller::unbound(),
        };
        bind(&mut h.req, $comp, <$ty>::req_ref());
        bind(&mut h.rsp, $comp, <$ty>::rsp_ref());
        bind(&mut h.rvalid, $comp, <$ty>::rvalid_ref());
        bind(&mut h.rdata, $comp, <$ty>::rdata_ref());
        bind(&mut h.rerror, $comp, <$ty>::rerror_ref());
        $sim.declare_external(&h.req);
        $sim.declare_external(&h.rsp);
        $sim.declare_external(&h.rvalid);
        $sim.declare_external(&h.rdata);
        $sim.declare_external(&h.rerror);
        h
    }};
}

/// One cycle against a RAM: observe signals, optionally take
/// rsp, optionally present req. Returns (rvalid, rdata, rerror,
/// taken).
fn ram_cycle<const W: usize>(
    sim: &mut Sim,
    h: &RamHandles<W>,
    req: Option<RamReq<W>>,
    take: bool,
) -> (bool, Bits<W>, Bits<2>, Option<RamRsp<W>>) {
    let mut obs = None;
    sim.tick_with(|| {
        let v = h.rvalid.try_call(()).expect("rvalid query");
        let d = h.rdata.try_call(()).expect("rdata query");
        let e = h.rerror.try_call(()).expect("rerror query");
        if !v {
            assert_eq!(d, Bits::ZERO, "rdata zero while !rvalid (1p_adv)");
            assert_eq!(e, Bits::ZERO, "rerror zero while !rvalid");
        }
        let taken = if take { h.rsp.try_call(()) } else { None };
        assert_eq!(h.rvalid.try_call(()), Some(v), "rvalid whole-cycle");
        if let Some(r) = req {
            assert!(h.req.try_call(r).is_some(), "req always accepted");
        }
        obs = Some((v, d, e, taken));
    });
    obs.expect("tick ran")
}

/// Golden replay for ECC RAM at one pipeline configuration:
/// data array + due-response queue at latency 1+IN+OUT.
fn ecc_golden<const IN: bool, const OUT: bool>(seed: u64, cycles: usize) {
    const DEPTH: usize = 16;
    let latency = 1 + IN as usize + OUT as usize;
    let mut sim = Sim::new();
    let ram = sim.add(EccRam32CL::<DEPTH, IN, OUT>::construct());
    let h = ram_handles!(sim, &ram, EccRam32CL<DEPTH, IN, OUT>);
    sim.elaborate().expect("elaborate");
    let mut mem = [0u64; DEPTH];
    let mut due: VecDeque<(usize, RamRsp<32>)> = VecDeque::new();
    let mut rng = seed;
    for cyc in 0..cycles {
        let exp = if due.front().map(|(d, _)| *d) == Some(cyc) {
            Some(due.pop_front().unwrap().1)
        } else {
            None
        };
        let do_req = lcg(&mut rng) % 4 != 0;
        let write = lcg(&mut rng) % 2 == 0;
        let addr = (lcg(&mut rng) % DEPTH as u64) as u32;
        let data = lcg(&mut rng) & 0xffff_ffff;
        let req = if do_req {
            if write {
                mem[addr as usize] = data;
                Some(wr(addr, data))
            } else {
                due.push_back((
                    cyc + latency,
                    RamRsp {
                        rdata: Bits::from_u64(mem[addr as usize]),
                        rerror: Bits::ZERO,
                    },
                ));
                Some(rd(addr))
            }
        } else {
            None
        };
        let take = lcg(&mut rng) % 3 != 0;
        let (v, d, e, taken) = ram_cycle(&mut sim, &h, req, take);
        assert_eq!(v, exp.is_some(), "cyc {cyc} rvalid IN={IN} OUT={OUT}");
        if let Some(exp) = exp {
            assert_eq!(d, exp.rdata, "cyc {cyc} rdata");
            assert_eq!(e, exp.rerror, "cyc {cyc} rerror");
            assert_eq!(taken, if take { Some(exp) } else { None }, "cyc {cyc} rsp");
        } else {
            assert_eq!(taken, None, "cyc {cyc} rsp while !rvalid");
        }
    }
}

#[test]
fn ecc_ram_golden_all_pipelines() {
    ecc_golden::<false, false>(0xA1, 600);
    ecc_golden::<true, false>(0xA2, 600);
    ecc_golden::<false, true>(0xA3, 600);
    ecc_golden::<true, true>(0xA4, 600);
}

#[test]
fn ecc_ram_preload_and_zero_init() {
    let contents: [Bits<16>; 4] = std::array::from_fn(|i| Bits::from_u64(0xB000 + i as u64));
    let mut sim = Sim::new();
    let ram = sim.add(EccRam16CL::<4, false, false>::construct_with(contents));
    let h = ram_handles!(sim, &ram, EccRam16CL<4, false, false>);
    sim.elaborate().expect("elaborate");
    for (i, c) in contents.iter().enumerate() {
        ram_cycle(&mut sim, &h, Some(rd(i as u32)), true);
        let (v, d, e, taken) = ram_cycle(&mut sim, &h, None, true);
        assert!(v && d == *c && e == Bits::ZERO);
        assert_eq!(taken.map(|r| r.rdata), Some(*c));
    }
    // Zero-init form: unwritten reads data 0, no error.
    let mut sim = Sim::new();
    let ram = sim.add(EccRam32CL::<4, false, false>::construct());
    let h = ram_handles!(sim, &ram, EccRam32CL<4, false, false>);
    sim.elaborate().expect("elaborate");
    ram_cycle(&mut sim, &h, Some(rd(2)), true);
    let (v, d, e, _) = ram_cycle(&mut sim, &h, None, true);
    assert!(v && d == Bits::ZERO && e == Bits::ZERO);
}

/// Flip stored bits (testbench poke of `mem`, not an interface)
/// and read back: single-bit flips correct, double-bit detect.
fn ecc_flip_case<const W: usize, const PW: usize, const CW: usize, const TW: usize>(
    data: u64,
    flips: &[usize],
) -> RamRsp<W> {
    let mut sim = Sim::new();
    let ram = sim.add(EccRamCL::<W, PW, CW, TW, 4, false, false>::construct());
    let h = ram_handles!(sim, &ram, EccRamCL<W, PW, CW, TW, 4, false, false>);
    sim.elaborate().expect("elaborate");
    ram_cycle(&mut sim, &h, Some(wr(1, data)), true);
    ram_cycle(&mut sim, &h, None, true); // write lands, no rsp
    {
        let mut g = ram.borrow_mut();
        for &f in flips {
            let cur = g.mem[1].get(f);
            g.mem[1].set(f, !cur);
        }
    }
    ram_cycle(&mut sim, &h, Some(rd(1)), true);
    let (v, _, _, taken) = ram_cycle(&mut sim, &h, None, true);
    assert!(v, "rvalid on flip read");
    taken.expect("rsp taken")
}

#[test]
fn ecc_single_bit_flips_correct_w16_w32() {
    for data in [0u64, 0xBEEF, 0x1234] {
        for f in 0..22 {
            let rsp = ecc_flip_case::<16, 5, 21, 22>(data, &[f]);
            assert_eq!(rsp.rdata, Bits::from_u64(data), "W16 flip {f} data");
            assert_eq!(rsp.rerror, Bits::from_u64(0b01), "W16 flip {f} correctable");
        }
    }
    for data in [0u64, 0xDEAD_BEEF, 0x0123_4567] {
        for f in 0..39 {
            let rsp = ecc_flip_case::<32, 6, 38, 39>(data, &[f]);
            assert_eq!(rsp.rdata, Bits::from_u64(data), "W32 flip {f} data");
            assert_eq!(rsp.rerror, Bits::from_u64(0b01), "W32 flip {f} correctable");
        }
    }
}

#[test]
fn ecc_double_bit_flips_detect() {
    // Every pair at W=16.
    for a in 0..22 {
        for b in (a + 1)..22 {
            let rsp = ecc_flip_case::<16, 5, 21, 22>(0x5A5A, &[a, b]);
            assert_eq!(
                rsp.rerror,
                Bits::from_u64(0b10),
                "W16 double flip {a},{b} uncorrectable"
            );
        }
    }
    // Sampled pairs at W=32 (seeded).
    let mut rng = 0xF11D_u64;
    for _ in 0..300 {
        let a = (lcg(&mut rng) % 39) as usize;
        let mut b = (lcg(&mut rng) % 39) as usize;
        if b == a {
            b = (b + 1) % 39;
        }
        let rsp = ecc_flip_case::<32, 6, 38, 39>(0xCAFE_F00D, &[a, b]);
        assert_eq!(
            rsp.rerror,
            Bits::from_u64(0b10),
            "W32 double flip {a},{b} uncorrectable"
        );
    }
}

#[test]
fn ecc_correction_is_read_path_only_no_scrub() {
    let mut sim = Sim::new();
    let ram = sim.add(EccRam32CL::<4, false, false>::construct());
    let h = ram_handles!(sim, &ram, EccRam32CL<4, false, false>);
    sim.elaborate().expect("elaborate");
    ram_cycle(&mut sim, &h, Some(wr(0, 0xABCD_1234)), true);
    ram_cycle(&mut sim, &h, None, true);
    {
        let mut g = ram.borrow_mut();
        let cur = g.mem[0].get(3);
        g.mem[0].set(3, !cur);
    }
    for round in 0..2 {
        ram_cycle(&mut sim, &h, Some(rd(0)), true);
        let (_, d, e, _) = ram_cycle(&mut sim, &h, None, true);
        assert_eq!(d, Bits::from_u64(0xABCD_1234), "round {round}");
        assert_eq!(e, Bits::from_u64(0b01), "round {round}: error persists");
    }
}

#[test]
#[should_panic(expected = "prim_ram_1p_adv asserts ECC Width")]
fn ecc_width_64_asserts_prim_quirk() {
    let _ = EccRamCL::<64, 7, 71, 72, 4, false, false>::construct();
}

#[test]
#[should_panic(expected = "write mask must be all-ones")]
fn ecc_partial_mask_faults() {
    let mut sim = Sim::new();
    let ram = sim.add(EccRam32CL::<4, false, false>::construct());
    let h = ram_handles!(sim, &ram, EccRam32CL<4, false, false>);
    sim.elaborate().expect("elaborate");
    let bad = RamReq {
        write: true,
        addr: 0,
        wdata: Bits::ZERO,
        wmask: Bits::from_u64(0x0000_FFFF),
    };
    ram_cycle(&mut sim, &h, Some(bad), true);
}

#[test]
fn parity_ram_golden_byte_mask_and_errors() {
    const DEPTH: usize = 8;
    let mut sim = Sim::new();
    let ram = sim.add(ParityRam32CL::<DEPTH, true, true>::construct());
    let h = ram_handles!(sim, &ram, ParityRam32CL<DEPTH, true, true>);
    sim.elaborate().expect("elaborate");
    // Golden: byte array + written flags (unwritten = parity
    // error), latency 3.
    let mut mem = [[0u8; 4]; DEPTH];
    let mut written = [[false; 4]; DEPTH];
    let mut due: VecDeque<(usize, RamRsp<32>)> = VecDeque::new();
    let mut rng = 0x9A17_u64;
    for cyc in 0..600 {
        let exp = if due.front().map(|(d, _)| *d) == Some(cyc) {
            Some(due.pop_front().unwrap().1)
        } else {
            None
        };
        let do_req = lcg(&mut rng) % 4 != 0;
        let write = lcg(&mut rng) % 2 == 0;
        let addr = (lcg(&mut rng) % DEPTH as u64) as u32;
        let data = (lcg(&mut rng) & 0xffff_ffff) as u32;
        let byte_mask = (lcg(&mut rng) % 16) as u32;
        let req = if do_req {
            if write {
                let mut wmask = 0u32;
                for b in 0..4 {
                    if byte_mask >> b & 1 == 1 {
                        wmask |= 0xFF << (8 * b);
                        mem[addr as usize][b] = (data >> (8 * b)) as u8;
                        written[addr as usize][b] = true;
                    }
                }
                Some(RamReq {
                    write: true,
                    addr,
                    wdata: Bits::from_u64(data as u64),
                    wmask: Bits::from_u64(wmask as u64),
                })
            } else {
                let word = u32::from_le_bytes(mem[addr as usize]);
                let bad = written[addr as usize].iter().any(|w| !w);
                due.push_back((
                    cyc + 3,
                    RamRsp {
                        rdata: Bits::from_u64(word as u64),
                        rerror: Bits::from_u64(if bad { 0b10 } else { 0 }),
                    },
                ));
                Some(rd(addr))
            }
        } else {
            None
        };
        let (v, d, e, taken) = ram_cycle(&mut sim, &h, req, true);
        assert_eq!(v, exp.is_some(), "cyc {cyc} rvalid");
        if let Some(exp) = exp {
            assert_eq!((d, e), (exp.rdata, exp.rerror), "cyc {cyc} rsp signals");
            assert_eq!(taken, Some(exp), "cyc {cyc} rsp taken");
        }
    }
}

#[test]
fn parity_bit_flip_is_uncorrectable() {
    let mut sim = Sim::new();
    let ram = sim.add(ParityRam32CL::<4, false, false>::construct());
    let h = ram_handles!(sim, &ram, ParityRam32CL<4, false, false>);
    sim.elaborate().expect("elaborate");
    ram_cycle(&mut sim, &h, Some(wr(2, 0x1122_3344)), true);
    ram_cycle(&mut sim, &h, None, true);
    // Flip a data bit in byte 1's 9-bit group (stored bit 9+3).
    {
        let mut g = ram.borrow_mut();
        let cur = g.mem[2].get(12);
        g.mem[2].set(12, !cur);
    }
    ram_cycle(&mut sim, &h, Some(rd(2)), true);
    let (_, d, e, _) = ram_cycle(&mut sim, &h, None, true);
    assert_eq!(e, Bits::from_u64(0b10), "parity error uncorrectable");
    assert_eq!(
        d,
        Bits::from_u64(0x1122_3344 ^ (1 << (8 + 3))),
        "data passthrough with flipped bit"
    );
}

#[test]
#[should_panic(expected = "byte mask must be 00 or FF")]
fn parity_partial_byte_mask_faults() {
    let mut sim = Sim::new();
    let ram = sim.add(ParityRam32CL::<4, false, false>::construct());
    let h = ram_handles!(sim, &ram, ParityRam32CL<4, false, false>);
    sim.elaborate().expect("elaborate");
    let bad = RamReq {
        write: true,
        addr: 0,
        wdata: Bits::ZERO,
        wmask: Bits::from_u64(0x0000_000F),
    };
    ram_cycle(&mut sim, &h, Some(bad), true);
    ram_cycle(&mut sim, &h, None, true);
}

// ========================= SRAM arbiter =========================

struct ArbState {
    ptr: [usize; 4],
    accepted: Vec<(usize, usize)>, // (cycle, requester) recv acceptances
    grant_obs: Vec<Option<u32>>,
    rsp_obs: Vec<Option<(u32, u64, u64)>>, // (idx, rdata, rerror)
}

/// Run SramArbiterCL<32,4,STEER,EN_MASK> over an ECC RAM
/// (latency LAT) with per-requester beat queues; return
/// observations. Producers present each beat until accepted.
fn run_arbiter<const STEER: usize, const EN_MASK: bool, const IN: bool, const OUT: bool>(
    beats: [Vec<RamReq<32>>; 4],
    delays: [usize; 4],
    cycles: usize,
) -> ArbState {
    let mut sim = Sim::new();
    let arb = sim.add(SramArbiterCL::<32, 4, STEER, EN_MASK>::construct());
    let ram = sim.add(EccRam32CL::<16, IN, OUT>::construct());
    bind(
        &mut arb.borrow_mut().sram_req,
        &ram,
        EccRam32CL::<16, IN, OUT>::req_ref(),
    );
    bind(
        &mut arb.borrow_mut().sram_rsp,
        &ram,
        EccRam32CL::<16, IN, OUT>::rsp_ref(),
    );
    let mut prods = Vec::new();
    let mut prod_ids: Vec<ExternalId> = Vec::new();
    let mut rsps = Vec::new();
    let mut rsp_ids: Vec<ExternalId> = Vec::new();
    for i in 0..4 {
        let mut p = Caller::unbound();
        bind(
            &mut p,
            &arb,
            SramArbiterCL::<32, 4, STEER, EN_MASK>::recv_ref(i),
        );
        prod_ids.push(sim.declare_external(&p));
        prods.push(p);
        let mut r = Caller::unbound();
        bind(
            &mut r,
            &arb,
            SramArbiterCL::<32, 4, STEER, EN_MASK>::rsp_ref(i),
        );
        rsp_ids.push(sim.declare_external(&r));
        rsps.push(r);
    }
    let mut q_grant = Caller::unbound();
    bind(
        &mut q_grant,
        &arb,
        SramArbiterCL::<32, 4, STEER, EN_MASK>::grant_idx_ref(),
    );
    let q_grant_id = sim.declare_external(&q_grant);
    let mut q_rvalid = Caller::unbound();
    bind(
        &mut q_rvalid,
        &arb,
        SramArbiterCL::<32, 4, STEER, EN_MASK>::rsp_rvalid_ref(),
    );
    let q_rvalid_id = sim.declare_external(&q_rvalid);
    sim.elaborate().expect("elaborate");

    let state = Rc::new(RefCell::new(ArbState {
        ptr: [0; 4],
        accepted: Vec::new(),
        grant_obs: Vec::new(),
        rsp_obs: Vec::new(),
    }));
    for cyc in 0..cycles {
        let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
        for i in 0..4 {
            let prod = prods[i].clone();
            let st = state.clone();
            let queue = beats[i].clone();
            let delay = delays[i];
            parts.push((
                prod_ids[i],
                Box::new(move || {
                    let mut st = st.borrow_mut();
                    if cyc >= delay && st.ptr[i] < queue.len() {
                        if prod.try_call(queue[st.ptr[i]]).is_some() {
                            st.ptr[i] += 1;
                            st.accepted.push((cyc, i));
                        }
                    }
                }),
            ));
            let rsp = rsps[i].clone();
            let st = state.clone();
            parts.push((
                rsp_ids[i],
                Box::new(move || {
                    if let Some(r) = rsp.try_call(()) {
                        let mut st = st.borrow_mut();
                        assert!(
                            st.rsp_obs.len() == cyc,
                            "two steered responses in cycle {cyc}"
                        );
                        st.rsp_obs
                            .push(Some((i as u32, r.rdata.to_u64(), r.rerror.to_u64())));
                    }
                }),
            ));
        }
        {
            let st = state.clone();
            let q = q_grant.clone();
            parts.push((
                q_grant_id,
                Box::new(move || {
                    let g = q.try_call(()).expect("grant_idx query");
                    st.borrow_mut().grant_obs.push(g);
                }),
            ));
            let st = state.clone();
            let q = q_rvalid.clone();
            parts.push((
                q_rvalid_id,
                Box::new(move || {
                    let m = q.try_call(()).expect("rsp_rvalid query");
                    let mut st = st.borrow_mut();
                    if st.rsp_obs.len() == cyc {
                        // No rsp taken this cycle: steer mask must
                        // be zero (rsp parts run after capture, so
                        // a pulsing response would have been taken
                        // by its requester's part if scheduled
                        // before this query; accept either order
                        // by only checking the taken record below).
                        if m.is_zero() {
                            st.rsp_obs.push(None);
                        }
                    }
                }),
            ));
        }
        let mut part_refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
            .iter_mut()
            .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
            .collect();
        sim.tick_parts(&mut part_refs);
        let mut st = state.borrow_mut();
        if st.rsp_obs.len() == cyc {
            st.rsp_obs.push(None);
        }
        assert_eq!(st.grant_obs.len(), cyc + 1, "grant obs cycle {cyc}");
    }
    Rc::try_unwrap(state)
        .unwrap_or_else(|_| panic!("state still shared"))
        .into_inner()
}

/// Independent golden model of prim_sram_arbiter+PPC over a
/// latency-LAT RAM, under the beat-queue producer model and
/// the CL holding-slot contract. Returns (grant presentation
/// per cycle, steered response per cycle, recv acceptances).
fn arbiter_golden<const STEER: usize>(
    beats: &[Vec<RamReq<32>>; 4],
    delays: [usize; 4],
    cycles: usize,
    latency: usize,
) -> (
    Vec<Option<u32>>,
    Vec<Option<(u32, u64, u64)>>,
    Vec<(usize, usize)>,
) {
    let mut ptr = [0usize; 4];
    let mut slot: [Option<RamReq<32>>; 4] = [None; 4];
    let mut mask = [false; 4];
    let mut mem = [0u64; 16];
    let mut steer: VecDeque<u32> = VecDeque::new();
    let mut due: VecDeque<(usize, u64)> = VecDeque::new(); // (cycle, rdata)
    let mut grants = Vec::new();
    let mut rsps = Vec::new();
    let mut accepted = Vec::new();
    for cyc in 0..cycles {
        // Response due this cycle steers to the oldest reader.
        // DUT steer occupancy at grant time still counts it
        // (pop lands in next commit): record before popping.
        let steer_count_at_grant = steer.len();
        if due.front().map(|(d, _)| *d) == Some(cyc) {
            let (_, data) = due.pop_front().unwrap();
            let idx = steer.pop_front().expect("steer for due rsp");
            rsps.push(Some((idx, data, 0)));
        } else {
            rsps.push(None);
        }
        // Producers fill empty slots.
        for i in 0..4 {
            if cyc >= delays[i] && ptr[i] < beats[i].len() && slot[i].is_none() {
                slot[i] = Some(beats[i][ptr[i]]);
                ptr[i] += 1;
                accepted.push((cyc, i));
            }
        }
        // PPC choice.
        let valid: Vec<usize> = (0..4).filter(|&i| slot[i].is_some()).collect();
        let masked: Vec<usize> = valid.iter().copied().filter(|&i| mask[i]).collect();
        let winner = if !masked.is_empty() {
            Some(masked[0])
        } else {
            valid.first().copied()
        };
        grants.push(winner.map(|w| w as u32));
        if let Some(w) = winner {
            let msg = slot[w].unwrap();
            if msg.write || steer_count_at_grant < STEER {
                // Downstream always ready (ECC RAM req).
                slot[w] = None;
                for i in 0..4 {
                    mask[i] = i > w;
                }
                if msg.write {
                    mem[msg.addr as usize] = msg.wdata.to_u64();
                } else {
                    steer.push_back(w as u32);
                    due.push_back((cyc + latency, mem[msg.addr as usize]));
                }
            } else {
                for i in 0..4 {
                    mask[i] = i >= w;
                }
            }
        }
    }
    (grants, rsps, accepted)
}

fn check_arbiter<const STEER: usize, const IN: bool, const OUT: bool>(
    beats: [Vec<RamReq<32>>; 4],
    delays: [usize; 4],
    cycles: usize,
) {
    let latency = 1 + IN as usize + OUT as usize;
    let (g_grant, g_rsp, g_acc) = arbiter_golden::<STEER>(&beats, delays, cycles, latency);
    let obs = run_arbiter::<STEER, true, IN, OUT>(beats, delays, cycles);
    assert_eq!(obs.grant_obs, g_grant, "grant presentation");
    assert_eq!(obs.rsp_obs, g_rsp, "steered responses");
    assert_eq!(obs.accepted, g_acc, "recv acceptances");
}

#[test]
fn arbiter_contention_fairness_rotation() {
    // All four requesters read continuously: strict rotation.
    let beats: [Vec<RamReq<32>>; 4] =
        std::array::from_fn(|i| (0..24).map(|_| rd(i as u32)).collect());
    check_arbiter::<4, false, false>(beats.clone(), [0; 4], 40);
    let obs = run_arbiter::<4, true, false, false>(beats, [0; 4], 40);
    let grants: Vec<u32> = obs.grant_obs.iter().flatten().copied().collect();
    for (k, g) in grants.iter().enumerate() {
        assert_eq!(*g, (k % 4) as u32, "rotation grant {k}");
    }
    let mut counts = [0usize; 4];
    for g in &grants {
        counts[*g as usize] += 1;
    }
    assert!(
        counts.iter().max().unwrap() - counts.iter().min().unwrap() <= 1,
        "fair counts {counts:?}"
    );
}

#[test]
fn arbiter_randomized_golden() {
    for (seed, delays) in [(0xA11CE_u64, [0, 0, 0, 0]), (0xB0B, [0, 3, 1, 5])] {
        let mut rng = seed;
        let beats: [Vec<RamReq<32>>; 4] = std::array::from_fn(|_| {
            (0..30)
                .map(|_| {
                    let addr = (lcg(&mut rng) % 16) as u32;
                    if lcg(&mut rng) % 2 == 0 {
                        wr(addr, lcg(&mut rng) & 0xffff_ffff)
                    } else {
                        rd(addr)
                    }
                })
                .collect()
        });
        check_arbiter::<4, false, false>(beats.clone(), delays, 160);
        check_arbiter::<4, true, true>(beats, delays, 160);
    }
}

#[test]
fn arbiter_steer_overflow_backpressures() {
    // STEER=1, RAM latency 3: second read grant must wait for
    // the first response to be captured and popped (prim would
    // corrupt steering at depth 4; here depth 1 forces it).
    let beats: [Vec<RamReq<32>>; 4] = [
        vec![wr(0, 0x1111), rd(0), rd(0)],
        vec![rd(0), rd(0)],
        vec![],
        vec![],
    ];
    check_arbiter::<1, true, true>(beats.clone(), [0; 4], 30);
    let obs = run_arbiter::<1, true, true, true>(beats, [0; 4], 30);
    // Every read eventually responds with the written data.
    let rsps: Vec<_> = obs.rsp_obs.iter().flatten().collect();
    assert_eq!(rsps.len(), 4, "all reads respond: {:?}", obs.rsp_obs);
    assert!(rsps.iter().all(|(_, d, e)| *d == 0x1111 && *e == 0));
}

/// Mock downstream RAM with a ready flag, for the stall-lock
/// test (testbench-shaped, unmarked).
mod mock {
    use ratchet::{cl_component, cl_impl, Bits, Pending};
    use ratchet_stdlib::ram_rom_ecc::{RamReq, RamRsp};

    #[cl_component]
    pub struct MockRamCL {
        #[state(default = true)]
        pub ready: bool,
        #[state(default = false)]
        pub rsp_valid: bool,
        #[state(default = 0)]
        pub rsp_data: u64,
        #[pending(vis = bypass)]
        pub req_slot: Pending<RamReq<32>>,
        #[pending(vis = pipe)]
        pub rsp_taken: Pending<()>,
        #[state(default = 0)]
        pub req_count: u64,
        #[state(default = 0)]
        pub last_addr: u32,
    }

    impl MockRamCL {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }

    #[cl_impl]
    impl MockRamCL {
        #[callee(rdy = self.ready, vis = bypass)]
        pub fn req(&mut self, r: RamReq<32>) {
            self.req_slot.set(r);
        }

        #[callee(rdy = self.rsp_valid && !self.rsp_taken.valid())]
        pub fn rsp(&mut self) -> RamRsp<32> {
            self.rsp_taken.set(());
            RamRsp {
                rdata: Bits::from_u64(self.rsp_data),
                rerror: Bits::ZERO,
            }
        }

        #[commit]
        pub fn up_state(&mut self) {
            if self.rsp_taken.valid() {
                self.rsp_taken.consume();
            }
            self.rsp_valid = false;
            if self.req_slot.valid() {
                let r = self.req_slot.consume();
                self.req_count += 1;
                self.last_addr = r.addr;
                if !r.write {
                    self.rsp_valid = true;
                    self.rsp_data = 0xD000 + r.addr as u64;
                }
            }
        }
    }
}

#[test]
fn arbiter_stall_locks_winner() {
    // Requester 2 presents first while downstream not ready;
    // requester 0 (lower index) arrives during the stall. PPC
    // mask lock must keep 2 as winner; 0 is granted after.
    let mut sim = Sim::new();
    let arb = sim.add(SramArbiterCL::<32, 4, 4, true>::construct());
    let ram = sim.add(mock::MockRamCL::construct());
    ram.borrow_mut().ready = false;
    bind(
        &mut arb.borrow_mut().sram_req,
        &ram,
        mock::MockRamCL::req_ref(),
    );
    bind(
        &mut arb.borrow_mut().sram_rsp,
        &ram,
        mock::MockRamCL::rsp_ref(),
    );
    let mut prods = Vec::new();
    let mut prod_ids = Vec::new();
    let mut rsps = Vec::new();
    let mut rsp_ids = Vec::new();
    for i in 0..4 {
        let mut p = Caller::unbound();
        bind(&mut p, &arb, SramArbiterCL::<32, 4, 4, true>::recv_ref(i));
        prod_ids.push(sim.declare_external(&p));
        prods.push(p);
        let mut r = Caller::unbound();
        bind(&mut r, &arb, SramArbiterCL::<32, 4, 4, true>::rsp_ref(i));
        rsp_ids.push(sim.declare_external(&r));
        rsps.push(r);
    }
    let mut q_grant = Caller::unbound();
    bind(
        &mut q_grant,
        &arb,
        SramArbiterCL::<32, 4, 4, true>::grant_idx_ref(),
    );
    let q_grant_id = sim.declare_external(&q_grant);
    sim.elaborate().expect("elaborate");

    let state = Rc::new(RefCell::new((
        Vec::<Option<u32>>::new(),
        Vec::<(u32, u64)>::new(),
    )));
    // Cycle plan: 0: req2 arrives (stall). 1: req0 arrives
    // (stall, winner must stay 2). 2: ready -> grant 2.
    // 3: rsp to 2, grant 0. 4: rsp to 0.
    for cyc in 0..6 {
        if cyc == 2 {
            ram.borrow_mut().ready = true;
        }
        let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
        for i in 0..4 {
            let prod = prods[i].clone();
            parts.push((
                prod_ids[i],
                Box::new(move || {
                    let present = (cyc == 0 && i == 2) || (cyc == 1 && i == 0);
                    if present {
                        assert!(prod.try_call(rd(i as u32)).is_some());
                    }
                }),
            ));
            let rsp = rsps[i].clone();
            let st = state.clone();
            parts.push((
                rsp_ids[i],
                Box::new(move || {
                    if let Some(r) = rsp.try_call(()) {
                        st.borrow_mut().1.push((i as u32, r.rdata.to_u64()));
                    }
                }),
            ));
        }
        {
            let st = state.clone();
            let q = q_grant.clone();
            parts.push((
                q_grant_id,
                Box::new(move || {
                    st.borrow_mut().0.push(q.try_call(()).expect("grant query"));
                }),
            ));
        }
        let mut part_refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
            .iter_mut()
            .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
            .collect();
        sim.tick_parts(&mut part_refs);
    }
    let (grants, rsps) = &*state.borrow();
    assert_eq!(
        grants[..4],
        [Some(2), Some(2), Some(2), Some(0)],
        "winner locked at 2 during stall, then 0"
    );
    assert_eq!(rsps, &[(2, 0xD002), (0, 0xD000)], "steered responses");
    assert_eq!(ram.borrow().req_count, 2);
}

#[test]
fn arbiter_en_mask_false_forces_all_ones() {
    // EN_MASK=false over parity RAM: a write presented with
    // wmask=0 must land as a full-word write.
    let mut sim = Sim::new();
    let arb = sim.add(SramArbiterCL::<32, 2, 4, false>::construct());
    let ram = sim.add(ParityRam32CL::<4, false, false>::construct());
    bind(
        &mut arb.borrow_mut().sram_req,
        &ram,
        ParityRam32CL::<4, false, false>::req_ref(),
    );
    bind(
        &mut arb.borrow_mut().sram_rsp,
        &ram,
        ParityRam32CL::<4, false, false>::rsp_ref(),
    );
    let mut prod = Caller::unbound();
    bind(
        &mut prod,
        &arb,
        SramArbiterCL::<32, 2, 4, false>::recv_ref(0),
    );
    let prod_id = sim.declare_external(&prod);
    let mut rsp = Caller::unbound();
    bind(&mut rsp, &arb, SramArbiterCL::<32, 2, 4, false>::rsp_ref(0));
    let rsp_id = sim.declare_external(&rsp);
    sim.elaborate().expect("elaborate");
    let got = Rc::new(RefCell::new(None));
    for cyc in 0..5 {
        let mut parts: Vec<(ExternalId, Box<dyn FnMut()>)> = Vec::new();
        {
            let prod = prod.clone();
            parts.push((
                prod_id,
                Box::new(move || {
                    if cyc == 0 {
                        let w = RamReq {
                            write: true,
                            addr: 1,
                            wdata: Bits::from_u64(0xFEED_FACE),
                            wmask: Bits::ZERO,
                        };
                        assert!(prod.try_call(w).is_some());
                    } else if cyc == 1 {
                        assert!(prod.try_call(rd(1)).is_some());
                    }
                }),
            ));
            let rsp = rsp.clone();
            let got = got.clone();
            parts.push((
                rsp_id,
                Box::new(move || {
                    if let Some(r) = rsp.try_call(()) {
                        *got.borrow_mut() = Some((r.rdata.to_u64(), r.rerror.to_u64()));
                    }
                }),
            ));
        }
        let mut part_refs: Vec<(ExternalId, &mut dyn FnMut())> = parts
            .iter_mut()
            .map(|(id, f)| (*id, f.as_mut() as &mut dyn FnMut()))
            .collect();
        sim.tick_parts(&mut part_refs);
    }
    assert_eq!(*got.borrow(), Some((0xFEED_FACE, 0)));
}
