//! Tests for `ratchet_stdlib::ram_banked` (RAM tranche items
//! 7-10): directed bank-conflict / lane-mask / tile-select /
//! LVT-visibility / shell-twin cases plus seeded-randomized
//! golden cross-checks per component. Judge: golden model (see
//! module docs for why no SV replay).

use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::ram_banked::{
    BankedRamCL, MacroRam1rw1rCL, MacroRam1rw1rTwinCL, MacroRam1rwCL, MacroRam1rwTwinCL,
    RamReadReq, RamReq, ReplicatedRamCL, TiledRamCL, WidthSplitRamCL,
};

fn rng(state: &mut u64) -> u64 {
    // xorshift64*, fixed seeds per test for reproducibility.
    let mut x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    x.wrapping_mul(0x2545_f491_4f6c_dd1d)
}

fn merge(old: u64, wdata: u64, wmask: u8) -> u64 {
    let mut out = old;
    for i in 0..8 {
        if (wmask >> i) & 1 == 1 {
            out = (out & !(0xffu64 << (i * 8))) | (wdata & (0xffu64 << (i * 8)));
        }
    }
    out
}

// ============================ banked ============================

struct BankedHarness {
    sim: Sim,
    req: [Caller<RamReq, bool>; 2],
    rsp: [Caller<(), Option<u64>>; 2],
    take: [Caller<(), ()>; 2],
}

fn banked_harness() -> BankedHarness {
    let mut sim = Sim::new();
    let dut = sim.add(BankedRamCL::<4, 64>::construct());
    let mut req = [Caller::unbound(), Caller::unbound()];
    let mut rsp = [Caller::unbound(), Caller::unbound()];
    let mut take = [Caller::unbound(), Caller::unbound()];
    for i in 0..2 {
        bind(&mut req[i], &dut, BankedRamCL::<4, 64>::req_ref(i));
        bind(&mut rsp[i], &dut, BankedRamCL::<4, 64>::rsp_ref(i));
        bind(&mut take[i], &dut, BankedRamCL::<4, 64>::rsp_take_ref(i));
        sim.declare_external(&req[i]);
        sim.declare_external(&rsp[i]);
        sim.declare_external(&take[i]);
    }
    sim.elaborate().expect("elaborate banked");
    BankedHarness {
        sim,
        req,
        rsp,
        take,
    }
}

#[test]
fn banked_conflict_and_parallel() {
    let mut h = banked_harness();
    // Cycle 0: port0 write addr0 (bank0), port1 write addr4
    // (bank0) denied, port1 write addr1 (bank1) granted.
    let (mut g0, mut g1, mut g1b) = (false, true, false);
    h.sim.tick_with(|| {
        g0 = h.req[0].try_call(RamReq::write(0, 0xaa, 0xff)).unwrap();
        g1 = h.req[1].try_call(RamReq::write(4, 0xbb, 0xff)).unwrap();
        g1b = h.req[1].try_call(RamReq::write(1, 0xcc, 0xff)).unwrap();
    });
    assert!(
        g0 && !g1 && g1b,
        "same-bank denied, diff-bank granted: {g0} {g1} {g1b}"
    );
    // Cycle 1: acks visible; without take, new req denied
    // (response slot occupied); after take, granted.
    let (mut r0, mut r1, mut denied, mut granted) = (None, None, true, false);
    h.sim.tick_with(|| {
        r0 = h.rsp[0].try_call(()).unwrap();
        r1 = h.rsp[1].try_call(()).unwrap();
        denied = h.req[0].try_call(RamReq::read(0)).unwrap();
        h.take[0].try_call(()).unwrap();
        h.take[1].try_call(()).unwrap();
        granted = h.req[0].try_call(RamReq::read(0)).unwrap();
        // Parallel read of addr1 on port1 (bank1 vs bank0).
        assert!(h.req[1].try_call(RamReq::read(1)).unwrap());
    });
    assert_eq!((r0, r1), (Some(0), Some(0)), "write acks");
    assert!(!denied && granted, "rsp hold backpressure then take frees");
    let (mut v0, mut v1) = (None, None);
    h.sim.tick_with(|| {
        v0 = h.rsp[0].try_call(()).unwrap();
        v1 = h.rsp[1].try_call(()).unwrap();
    });
    assert_eq!((v0, v1), (Some(0xaa), Some(0xcc)), "parallel bank reads");
    // Denied write to addr4 never landed.
    h.sim.tick_with(|| {
        h.take[0].try_call(()).unwrap();
        h.take[1].try_call(()).unwrap();
        assert!(h.req[0].try_call(RamReq::read(4)).unwrap());
    });
    let mut v = None;
    h.sim.tick_with(|| v = h.rsp[0].try_call(()).unwrap());
    assert_eq!(v, Some(0), "denied same-bank write dropped");
}

#[test]
fn banked_random_golden() {
    let mut h = banked_harness();
    let mut golden = [0u64; 64];
    let mut exp_rsp: [Option<u64>; 2] = [None, None];
    let mut seed = 0x1234_5678_9abc_def1u64;
    for cyc in 0..600 {
        // Decide this cycle's requests up front.
        let mut want: [Option<RamReq>; 2] = [None, None];
        for p in 0..2 {
            if rng(&mut seed) % 4 != 0 {
                let addr = (rng(&mut seed) % 64) as u32;
                want[p] = Some(if rng(&mut seed) % 2 == 0 {
                    RamReq::read(addr)
                } else {
                    RamReq::write(addr, rng(&mut seed), (rng(&mut seed) % 256) as u8)
                });
            }
        }
        let mut got_rsp: [Option<u64>; 2] = [None, None];
        let mut got_gnt = [false; 2];
        h.sim.tick_with(|| {
            for p in 0..2 {
                got_rsp[p] = h.rsp[p].try_call(()).unwrap();
                if got_rsp[p].is_some() {
                    h.take[p].try_call(()).unwrap();
                }
            }
            for p in 0..2 {
                if let Some(r) = want[p] {
                    got_gnt[p] = h.req[p].try_call(r).unwrap();
                }
            }
        });
        assert_eq!(got_rsp, exp_rsp, "cycle {cyc} rsp");
        // Expected grants: port0 always (slot freed above);
        // port1 denied iff same bank as granted port0.
        let exp_gnt = [
            want[0].is_some(),
            want[1].is_some()
                && !(want[0].is_some()
                    && (want[0].unwrap().addr & 3) == (want[1].unwrap().addr & 3)),
        ];
        assert_eq!(got_gnt, exp_gnt, "cycle {cyc} grants want={want:?}");
        // Golden update: captures before writes (read-first).
        exp_rsp = [None, None];
        for p in 0..2 {
            if exp_gnt[p] {
                let r = want[p].unwrap();
                exp_rsp[p] = Some(if r.we { 0 } else { golden[r.addr as usize] });
            }
        }
        for p in 0..2 {
            if exp_gnt[p] {
                let r = want[p].unwrap();
                if r.we {
                    golden[r.addr as usize] = merge(golden[r.addr as usize], r.wdata, r.wmask);
                }
            }
        }
    }
}

// ============================ width-split ============================

#[test]
fn width_split_lane_mask_and_random() {
    let mut sim = Sim::new();
    let dut = sim.add(WidthSplitRamCL::<4, 32>::construct());
    let mut req: Caller<RamReq, bool> = Caller::unbound();
    let mut rsp: Caller<(), Option<u64>> = Caller::unbound();
    let mut take: Caller<(), ()> = Caller::unbound();
    bind(&mut req, &dut, WidthSplitRamCL::<4, 32>::req_ref());
    bind(&mut rsp, &dut, WidthSplitRamCL::<4, 32>::rsp_ref());
    bind(&mut take, &dut, WidthSplitRamCL::<4, 32>::rsp_take_ref());
    sim.declare_external(&req);
    sim.declare_external(&rsp);
    sim.declare_external(&take);
    sim.elaborate().expect("elaborate width-split");

    let mut golden = [0u64; 32]; // only low 4 bytes exist
    let mut exp_rsp: Option<u64> = None;
    let mut seed = 0x0fed_cba9_8765_4321u64;
    // Directed first cycles, then random: same golden loop.
    let directed = [
        Some(RamReq::write(3, 0x1122_3344_5566_7788, 0xff)),
        Some(RamReq::write(3, 0xaaaa_bbbb_cccc_dddd, 0b0101)),
        Some(RamReq::read(3)),
        Some(RamReq::write(3, 0xffff_ffff_ffff_ffff, 0xf0)), // lanes >= 4: no-op
        Some(RamReq::read(3)),
    ];
    for cyc in 0..400 {
        let want = if cyc < directed.len() {
            directed[cyc]
        } else if rng(&mut seed) % 4 == 0 {
            None
        } else {
            let addr = (rng(&mut seed) % 32) as u32;
            Some(if rng(&mut seed) % 2 == 0 {
                RamReq::read(addr)
            } else {
                RamReq::write(addr, rng(&mut seed), (rng(&mut seed) % 256) as u8)
            })
        };
        let (mut got_rsp, mut gnt) = (None, false);
        sim.tick_with(|| {
            got_rsp = rsp.try_call(()).unwrap();
            if got_rsp.is_some() {
                take.try_call(()).unwrap();
            }
            if let Some(r) = want {
                gnt = req.try_call(r).unwrap();
            }
        });
        assert_eq!(got_rsp, exp_rsp, "cycle {cyc}");
        if cyc == 3 {
            // 0x55667788 with lanes 0,2 replaced by 0xdd,0xcc.
            assert_eq!(got_rsp, Some(0x0000_0000_55cc_77dd), "lane mask join");
        }
        assert_eq!(gnt, want.is_some(), "cycle {cyc} grant");
        exp_rsp = None;
        if let Some(r) = want {
            exp_rsp = Some(if r.we { 0 } else { golden[r.addr as usize] });
            if r.we {
                golden[r.addr as usize] = merge(golden[r.addr as usize], r.wdata, r.wmask & 0x0f);
            }
        }
    }
}

// ============================ tiled ============================

#[test]
fn tiled_select_and_random() {
    let mut sim = Sim::new();
    let dut = sim.add(TiledRamCL::<8, 32>::construct()); // 4 tiles
    let mut req: Caller<RamReq, bool> = Caller::unbound();
    let mut rsp: Caller<(), Option<u64>> = Caller::unbound();
    let mut tile: Caller<(), u32> = Caller::unbound();
    let mut take: Caller<(), ()> = Caller::unbound();
    bind(&mut req, &dut, TiledRamCL::<8, 32>::req_ref());
    bind(&mut rsp, &dut, TiledRamCL::<8, 32>::rsp_ref());
    bind(&mut tile, &dut, TiledRamCL::<8, 32>::rsp_tile_ref());
    bind(&mut take, &dut, TiledRamCL::<8, 32>::rsp_take_ref());
    sim.declare_external(&req);
    sim.declare_external(&rsp);
    sim.declare_external(&tile);
    sim.declare_external(&take);
    sim.elaborate().expect("elaborate tiled");

    // Seed one word per tile at offset 2, then back-to-back
    // reads across tiles checking the flopped select each time.
    let mut golden = [0u64; 32];
    let mut exp_rsp: Option<u64> = None;
    let mut exp_tile = 0u32;
    let mut seed = 0x1357_9bdf_2468_ace0u64;
    let directed = [
        RamReq::write(2, 0x10, 0xff),
        RamReq::write(10, 0x11, 0xff),
        RamReq::write(18, 0x12, 0xff),
        RamReq::write(26, 0x13, 0xff),
        RamReq::read(26),
        RamReq::read(2),
        RamReq::read(18),
        RamReq::read(10),
    ];
    for cyc in 0..400 {
        let want = if cyc < directed.len() {
            Some(directed[cyc])
        } else if rng(&mut seed) % 4 == 0 {
            None
        } else {
            let addr = (rng(&mut seed) % 32) as u32;
            Some(if rng(&mut seed) % 2 == 0 {
                RamReq::read(addr)
            } else {
                RamReq::write(addr, rng(&mut seed), (rng(&mut seed) % 256) as u8)
            })
        };
        let (mut got_rsp, mut got_tile, mut gnt) = (None, 0u32, false);
        sim.tick_with(|| {
            got_rsp = rsp.try_call(()).unwrap();
            got_tile = tile.try_call(()).unwrap();
            if got_rsp.is_some() {
                take.try_call(()).unwrap();
            }
            if let Some(r) = want {
                gnt = req.try_call(r).unwrap();
            }
        });
        assert_eq!(got_rsp, exp_rsp, "cycle {cyc} rsp");
        if exp_rsp.is_some() {
            assert_eq!(got_tile, exp_tile, "cycle {cyc} flopped tile select");
        }
        assert_eq!(gnt, want.is_some(), "cycle {cyc} grant");
        exp_rsp = None;
        if let Some(r) = want {
            exp_tile = r.addr / 8;
            exp_rsp = Some(if r.we { 0 } else { golden[r.addr as usize] });
            if r.we {
                golden[r.addr as usize] = merge(golden[r.addr as usize], r.wdata, r.wmask);
            }
        }
    }
}

// ============================ LVT ============================

#[test]
fn lvt_visibility_flip_ww_zero_and_random() {
    let mut sim = Sim::new();
    let dut = sim.add(ReplicatedRamCL::<32, true>::construct());
    let mut wr0 = Caller::unbound();
    let mut wr1 = Caller::unbound();
    bind(&mut wr0, &dut, ReplicatedRamCL::<32, true>::write_ref(0));
    bind(&mut wr1, &dut, ReplicatedRamCL::<32, true>::write_ref(1));
    let mut ra: Caller<u32, u64> = Caller::unbound();
    let mut rb: Caller<u32, u64> = Caller::unbound();
    let mut live: Caller<u32, u32> = Caller::unbound();
    bind(&mut ra, &dut, ReplicatedRamCL::<32, true>::read_a_ref());
    bind(&mut rb, &dut, ReplicatedRamCL::<32, true>::read_b_ref());
    bind(
        &mut live,
        &dut,
        ReplicatedRamCL::<32, true>::live_copy_ref(),
    );
    sim.declare_external(&wr0);
    sim.declare_external(&wr1);
    sim.declare_external(&ra);
    sim.declare_external(&rb);
    sim.declare_external(&live);
    sim.elaborate().expect("elaborate lvt");

    let mut golden = [0u64; 32];
    let mut exp_live = [0u32; 32];
    // Directed: write A, read same cycle old / next new; write
    // B same addr (selector flips, stale A copy invisible);
    // write A again (flips back); WW same cycle B wins; zero
    // reg write dropped. Then randomized golden.
    #[derive(Clone, Copy)]
    struct W(Option<(u32, u64)>, Option<(u32, u64)>);
    let directed = [
        W(Some((5, 0xa5)), None),
        W(None, Some((5, 0xb5))),
        W(Some((5, 0xa6)), None),
        W(Some((7, 0xa7)), Some((7, 0xb7))),
        W(Some((0, 0xff)), Some((0, 0xee))),
        W(None, None),
    ];
    let mut seed = 0x2468_ace0_1357_9bdfu64;
    for cyc in 0..400 {
        let w = if cyc < directed.len() {
            directed[cyc]
        } else {
            let mk = |seed: &mut u64| {
                if rng(seed) % 3 == 0 {
                    None
                } else {
                    Some(((rng(seed) % 32) as u32, rng(seed)))
                }
            };
            W(mk(&mut seed), mk(&mut seed))
        };
        let probe = (rng(&mut seed) % 32) as u32;
        let (mut pre_a, mut pre_b, mut pre_live) = (0u64, 0u64, 0u32);
        let (mut g0, mut g1) = (false, false);
        sim.tick_with(|| {
            // Async reads in the write cycle: old values.
            pre_a = ra.try_call(probe).unwrap();
            pre_b = rb.try_call(probe).unwrap();
            pre_live = live.try_call(probe).unwrap();
            if let Some((a, d)) = w.0 {
                g0 = wr0.try_call(RamReq::write(a, d, 0xff)).unwrap();
            }
            if let Some((a, d)) = w.1 {
                g1 = wr1.try_call(RamReq::write(a, d, 0xff)).unwrap();
            }
        });
        assert_eq!(pre_a, golden[probe as usize], "cycle {cyc} read_a old");
        assert_eq!(pre_b, golden[probe as usize], "cycle {cyc} read_b old");
        assert_eq!(pre_live, exp_live[probe as usize], "cycle {cyc} live");
        assert_eq!(g0, w.0.is_some(), "cycle {cyc} grant A");
        assert_eq!(g1, w.1.is_some(), "cycle {cyc} grant B");
        // Golden: A then B (B wins WW), zero reg dropped.
        for (port, wr) in [(0u32, w.0), (1u32, w.1)] {
            if let Some((a, d)) = wr {
                if a != 0 {
                    golden[a as usize] = d;
                    exp_live[a as usize] = port;
                }
            }
        }
        if cyc == 3 {
            // After WW cycle: addr7 = B value, live = 1. (Read
            // next cycle via probe-independent check below.)
        }
    }
    // Final directed readback: zero reg, WW winner.
    let (mut z, mut v7, mut l7) = (1u64, 0u64, 0u32);
    sim.tick_with(|| {
        z = ra.try_call(0).unwrap();
        v7 = rb.try_call(7).unwrap();
        l7 = live.try_call(7).unwrap();
    });
    assert_eq!(z, 0, "zero reg hardwired");
    assert_eq!(v7, golden[7]);
    assert_eq!(l7, exp_live[7]);
}

// ============================ macro shells ============================

/// Run one 1RW stimulus against a component type; return the
/// (grant, rsp) trace. Used for shell vs twin equivalence.
macro_rules! run_1rw {
    ($comp:ty) => {{
        let mut sim = Sim::new();
        let dut = sim.add(<$comp>::construct(0x5eed));
        let mut req: Caller<RamReq, bool> = Caller::unbound();
        let mut rsp: Caller<(), Option<u64>> = Caller::unbound();
        let mut take: Caller<(), ()> = Caller::unbound();
        bind(&mut req, &dut, <$comp>::req_ref());
        bind(&mut rsp, &dut, <$comp>::rsp_ref());
        bind(&mut take, &dut, <$comp>::rsp_take_ref());
        sim.declare_external(&req);
        sim.declare_external(&rsp);
        sim.declare_external(&take);
        sim.elaborate().expect("elaborate 1rw");
        let mut golden = [0u64; 32];
        let mut exp_rsp: Option<u64> = None;
        let mut trace = Vec::new();
        let mut seed = 0x1020_3040_5060_7080u64;
        for cyc in 0..400 {
            let want = if rng(&mut seed) % 4 == 0 {
                None
            } else {
                let addr = (rng(&mut seed) % 32) as u32;
                Some(if rng(&mut seed) % 2 == 0 {
                    RamReq::read(addr)
                } else {
                    RamReq::write(addr, rng(&mut seed), (rng(&mut seed) % 256) as u8)
                })
            };
            let (mut got_rsp, mut gnt) = (None, false);
            sim.tick_with(|| {
                got_rsp = rsp.try_call(()).unwrap();
                if got_rsp.is_some() && cyc % 5 != 4 {
                    take.try_call(()).unwrap();
                }
                if let Some(r) = want {
                    gnt = req.try_call(r).unwrap();
                }
            });
            assert_eq!(got_rsp, exp_rsp, "cycle {cyc} rsp vs golden");
            trace.push((gnt, got_rsp));
            // Golden grant: denied iff rsp held (not taken).
            let held = exp_rsp.is_some() && cyc % 5 == 4;
            assert_eq!(gnt, want.is_some() && !held, "cycle {cyc} grant");
            if !held {
                exp_rsp = None;
            }
            if gnt {
                let r = want.unwrap();
                exp_rsp = Some(if r.we { 0 } else { golden[r.addr as usize] });
                if r.we {
                    golden[r.addr as usize] = merge(golden[r.addr as usize], r.wdata, r.wmask);
                }
            }
        }
        trace
    }};
}

#[test]
fn macro_1rw_shell_twin_equivalence() {
    let shell = run_1rw!(MacroRam1rwCL<32>);
    let twin = run_1rw!(MacroRam1rwTwinCL<32>);
    assert_eq!(shell, twin, "blackbox shell vs synth twin trace");
}

macro_rules! run_1rw1r {
    ($comp:ty) => {{
        let mut sim = Sim::new();
        let dut = sim.add(<$comp>::construct(0xbeef));
        let mut req_rw: Caller<RamReq, bool> = Caller::unbound();
        let mut req_r: Caller<RamReadReq, bool> = Caller::unbound();
        let mut rsp: [Caller<(), Option<u64>>; 2] = [Caller::unbound(), Caller::unbound()];
        let mut take: [Caller<(), ()>; 2] = [Caller::unbound(), Caller::unbound()];
        bind(&mut req_rw, &dut, <$comp>::req_rw_ref());
        bind(&mut req_r, &dut, <$comp>::req_r_ref());
        for i in 0..2 {
            bind(&mut rsp[i], &dut, <$comp>::rsp_ref(i));
            bind(&mut take[i], &dut, <$comp>::rsp_take_ref(i));
            sim.declare_external(&rsp[i]);
            sim.declare_external(&take[i]);
        }
        sim.declare_external(&req_rw);
        sim.declare_external(&req_r);
        sim.elaborate().expect("elaborate 1rw1r");
        let mut golden = [0u64; 32];
        let mut exp_rsp: [Option<u64>; 2] = [None, None];
        let mut trace = Vec::new();
        let mut seed = 0x0a0b_0c0d_0e0f_1011u64;
        // Directed head: write addr9, then same-cycle RW write +
        // R read of addr9 (read-first old), then read new.
        let directed: [(Option<RamReq>, Option<u32>); 4] = [
            (Some(RamReq::write(9, 0x99, 0xff)), None),
            (Some(RamReq::write(9, 0x77, 0xff)), Some(9)),
            (None, Some(9)),
            (Some(RamReq::read(9)), Some(9)),
        ];
        for cyc in 0..400 {
            let (want_rw, want_r) = if cyc < directed.len() {
                directed[cyc]
            } else {
                let rw = if rng(&mut seed) % 4 == 0 {
                    None
                } else {
                    let addr = (rng(&mut seed) % 32) as u32;
                    Some(if rng(&mut seed) % 2 == 0 {
                        RamReq::read(addr)
                    } else {
                        RamReq::write(addr, rng(&mut seed), (rng(&mut seed) % 256) as u8)
                    })
                };
                let r = if rng(&mut seed) % 3 == 0 {
                    None
                } else {
                    Some((rng(&mut seed) % 32) as u32)
                };
                (rw, r)
            };
            let (mut got, mut g_rw, mut g_r) = ([None, None], false, false);
            sim.tick_with(|| {
                for i in 0..2 {
                    got[i] = rsp[i].try_call(()).unwrap();
                    if got[i].is_some() {
                        take[i].try_call(()).unwrap();
                    }
                }
                if let Some(r) = want_rw {
                    g_rw = req_rw.try_call(r).unwrap();
                }
                if let Some(a) = want_r {
                    g_r = req_r.try_call(RamReadReq { addr: a }).unwrap();
                }
            });
            assert_eq!(got, exp_rsp, "cycle {cyc} rsp vs golden");
            if cyc == 2 {
                assert_eq!(got[1], Some(0x99), "1RW1R RDW read-first old");
            }
            if cyc == 3 {
                assert_eq!(got[1], Some(0x77), "1RW1R read after write");
            }
            trace.push((g_rw, g_r, got));
            assert_eq!(g_rw, want_rw.is_some(), "cycle {cyc} rw grant");
            assert_eq!(g_r, want_r.is_some(), "cycle {cyc} r grant");
            exp_rsp = [None, None];
            if let Some(r) = want_rw {
                exp_rsp[0] = Some(if r.we { 0 } else { golden[r.addr as usize] });
            }
            if let Some(a) = want_r {
                exp_rsp[1] = Some(golden[a as usize]);
            }
            if let Some(r) = want_rw {
                if r.we {
                    golden[r.addr as usize] = merge(golden[r.addr as usize], r.wdata, r.wmask);
                }
            }
        }
        trace
    }};
}

#[test]
fn macro_1rw1r_shell_twin_equivalence() {
    let shell = run_1rw1r!(MacroRam1rw1rCL<32>);
    let twin = run_1rw1r!(MacroRam1rw1rTwinCL<32>);
    assert_eq!(shell, twin, "1RW1R blackbox shell vs synth twin trace");
}
