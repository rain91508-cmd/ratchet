//! Tests for `ratchet_stdlib::ram`: directed contract tests
//! (RDW/WW collisions, byte-mask merge, init flavors incl.
//! per-lane poison, latency pipeline, zero register) plus
//! randomized tests against independent golden models in this
//! file. The formal miter against prim_ram_1p / tc_sram lives in
//! `tests/ram_formal/`; see the module docs in `src/ram.rs`.
//!
//! Harness mapping, per cycle: each port claim / query runs in
//! its own `tick_parts` closure at its derived schedule position,
//! so `vis = bypass` write claims are observed by same-cycle
//! async read queries and `vis = pipe` synchronous claims are
//! observed only through the response chain, exactly as a
//! producer/consumer pair of `#[once]` blocks would see them.

use ratchet::{bind, Bits, Caller, CompHandle, ExternalId, MethodRef, Sim};
use ratchet_stdlib::ram::{
    AsyncRamCL, Ram1r1wCL, Ram2rwCL, RamAccess, RamInit, RamWrite, Rdw, RegFile2r1wCL,
    RegFile3r2wCL, RegFileWrite, SyncRam1rwCL, Ww,
};

type B16 = Bits<16>;

fn b(v: u64) -> B16 {
    Bits::<16>::from_u64(v)
}

fn ext<T: 'static, A: 'static, R: 'static>(
    sim: &mut Sim,
    comp: &CompHandle<T>,
    m: MethodRef<T, A, R>,
) -> (Caller<A, R>, ExternalId) {
    let mut c = Caller::unbound();
    bind(&mut c, comp, m);
    let id = sim.declare_external(&c);
    (c, id)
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
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn coin(&mut self) -> bool {
        self.next() & 1 == 1
    }
}

/// Byte-lane merge for W=16, LANES=2 golden models.
fn merge16(old: u64, data: u64, mask: u64) -> u64 {
    let mut out = old;
    if mask & 1 != 0 {
        out = (out & 0xff00) | (data & 0x00ff);
    }
    if mask & 2 != 0 {
        out = (out & 0x00ff) | (data & 0xff00);
    }
    out
}

// ============================ AsyncRamCL ============================

struct AsyncH {
    sim: Sim,
    write: (Caller<RamWrite<16, 2>, ()>, ExternalId),
    read: (Caller<u32, B16>, ExternalId),
}

impl AsyncH {
    fn new(comp: AsyncRamCL<16, 8, 2>) -> Self {
        let mut sim = Sim::new();
        let c = sim.add(comp);
        let write = ext(&mut sim, &c, AsyncRamCL::<16, 8, 2>::write_ref());
        let read = ext(&mut sim, &c, AsyncRamCL::<16, 8, 2>::read_ref());
        sim.elaborate().expect("elaborate");
        AsyncH { sim, write, read }
    }

    fn cycle(&mut self, w: Option<RamWrite<16, 2>>, raddr: u32) -> u64 {
        let mut out = 0u64;
        {
            let wc = &self.write.0;
            let rc = &self.read.0;
            let mut wp = || {
                if let Some(req) = w {
                    assert!(wc.try_call(req).is_some(), "write claim must be accepted");
                }
            };
            let mut rp = || {
                out = rc.try_call(raddr).expect("read query ready").to_u64();
            };
            self.sim
                .tick_parts(&mut [(self.write.1, &mut wp), (self.read.1, &mut rp)]);
        }
        out
    }
}

#[test]
fn async_old_new_and_byte_mask() {
    // Old: same-cycle write invisible; visible next cycle.
    let mut h = AsyncH::new(AsyncRamCL::construct_with(Rdw::Old, RamInit::Zero));
    assert_eq!(h.cycle(Some(RamWrite::full(3, b(0xabcd))), 3), 0x0000);
    assert_eq!(h.cycle(None, 3), 0xabcd);
    // Byte-mask partial write: low lane only.
    let w = RamWrite {
        addr: 3,
        data: b(0x1234),
        mask: Bits::<2>::from_u64(0b01),
    };
    assert_eq!(h.cycle(Some(w), 3), 0xabcd);
    assert_eq!(h.cycle(None, 3), 0xab34);
    // Mask 0 write changes nothing.
    let w0 = RamWrite {
        addr: 3,
        data: b(0xffff),
        mask: Bits::<2>::ZERO,
    };
    h.cycle(Some(w0), 0);
    assert_eq!(h.cycle(None, 3), 0xab34);

    // New: forwarded with mask merge the same cycle.
    let mut h = AsyncH::new(AsyncRamCL::construct_with(Rdw::New, RamInit::Zero));
    assert_eq!(h.cycle(Some(RamWrite::full(3, b(0xabcd))), 3), 0xabcd);
    let w = RamWrite {
        addr: 3,
        data: b(0x1234),
        mask: Bits::<2>::from_u64(0b10),
    };
    assert_eq!(h.cycle(Some(w), 3), 0x12cd);
    // Different address: no forwarding.
    assert_eq!(h.cycle(Some(RamWrite::full(4, b(0x7777))), 3), 0x12cd);
    assert_eq!(h.cycle(None, 4), 0x7777);
}

#[test]
fn async_init_flavors() {
    let mut h = AsyncH::new(AsyncRamCL::construct_with(Rdw::Old, RamInit::Ones));
    assert_eq!(h.cycle(None, 7), 0xffff);
    let contents = [b(10), b(11), b(12), b(13), b(14), b(15), b(16), b(17)];
    let mut h = AsyncH::new(AsyncRamCL::construct_const(Rdw::Old, contents));
    for i in 0..8u32 {
        assert_eq!(h.cycle(None, i), 10 + i as u64);
    }
}

#[test]
#[should_panic(expected = "poison")]
fn async_poison_read_panics() {
    let mut h = AsyncH::new(AsyncRamCL::construct());
    h.cycle(None, 0);
}

#[test]
#[should_panic(expected = "poison")]
fn async_partial_write_leaves_poison_lane() {
    let mut h = AsyncH::new(AsyncRamCL::construct());
    let w = RamWrite {
        addr: 2,
        data: b(0x1234),
        mask: Bits::<2>::from_u64(0b01),
    };
    // Read a different, fully written address first cycle is not
    // possible (all poison); write full to 0 and read it while
    // partial-writing 2 needs two write claims. Do it in two
    // cycles: full write 0 (read forwards under New), then
    // partial write 2 reading 0, then read 2 -> poison lane.
    let mut h2 = AsyncH::new(AsyncRamCL::construct_with(Rdw::New, RamInit::Poison));
    assert_eq!(h2.cycle(Some(RamWrite::full(0, b(0x55))), 0), 0x55);
    assert_eq!(h2.cycle(Some(w), 0), 0x55);
    h2.cycle(None, 2);
    let _ = &mut h;
}

#[test]
fn async_new_forwarding_covers_poison() {
    // Full-mask forwarded write makes a poison location readable
    // the same cycle under New.
    let mut h = AsyncH::new(AsyncRamCL::construct_with(Rdw::New, RamInit::Poison));
    assert_eq!(h.cycle(Some(RamWrite::full(5, b(0xbeef))), 5), 0xbeef);
    assert_eq!(h.cycle(None, 5), 0xbeef);
}

#[test]
#[should_panic(expected = "NoChange")]
fn async_nochange_rejected() {
    let _ = AsyncRamCL::<16, 8, 2>::construct_with(Rdw::NoChange, RamInit::Zero);
}

#[test]
fn async_random_golden() {
    for rdw in [Rdw::Old, Rdw::New] {
        for seed in [1u64, 0x1234_5678, 0xdead_beef] {
            let mut rng = Rng(seed ^ 0xa5a5);
            let mut h = AsyncH::new(AsyncRamCL::construct_with(rdw, RamInit::Zero));
            let mut mem = [0u64; 8];
            for _ in 0..600 {
                let w = if rng.coin() {
                    Some(RamWrite {
                        addr: rng.below(8) as u32,
                        data: b(rng.next() & 0xffff),
                        mask: Bits::<2>::from_u64(rng.below(4)),
                    })
                } else {
                    None
                };
                let raddr = rng.below(8) as u32;
                let mut expected = mem[raddr as usize];
                if rdw == Rdw::New {
                    if let Some(req) = w {
                        if req.addr == raddr {
                            expected =
                                merge16(expected, req.data.to_u64(), req.mask.to_u64());
                        }
                    }
                }
                assert_eq!(h.cycle(w, raddr), expected, "rdw={rdw:?} seed={seed:#x}");
                if let Some(req) = w {
                    let a = req.addr as usize;
                    mem[a] = merge16(mem[a], req.data.to_u64(), req.mask.to_u64());
                }
            }
        }
    }
}

// ============================ SyncRam1rwCL ============================

struct Sync1H<const LAT: usize> {
    sim: Sim,
    access: (Caller<RamAccess<16, 2>, ()>, ExternalId),
    rvalid: (Caller<(), bool>, ExternalId),
    resp: (Caller<(), B16>, ExternalId),
    rdata: (Caller<(), B16>, ExternalId),
}

impl<const LAT: usize> Sync1H<LAT> {
    fn new(comp: SyncRam1rwCL<16, 8, 2, LAT>) -> Self {
        let mut sim = Sim::new();
        let c = sim.add(comp);
        let access = ext(&mut sim, &c, SyncRam1rwCL::<16, 8, 2, LAT>::access_ref());
        let rvalid = ext(&mut sim, &c, SyncRam1rwCL::<16, 8, 2, LAT>::rvalid_ref());
        let resp = ext(&mut sim, &c, SyncRam1rwCL::<16, 8, 2, LAT>::resp_ref());
        let rdata = ext(&mut sim, &c, SyncRam1rwCL::<16, 8, 2, LAT>::rdata_ref());
        sim.elaborate().expect("elaborate");
        Sync1H {
            sim,
            access,
            rvalid,
            resp,
            rdata,
        }
    }

    /// Returns (rvalid, resp, rdata-hold) observed this cycle.
    fn cycle(&mut self, a: Option<RamAccess<16, 2>>) -> (bool, Option<u64>, u64) {
        let mut rv = false;
        let mut rsp = None;
        let mut rd = 0u64;
        {
            let ac = &self.access.0;
            let vc = &self.rvalid.0;
            let sc = &self.resp.0;
            let dc = &self.rdata.0;
            let mut ap = || {
                if let Some(req) = a {
                    assert!(ac.try_call(req).is_some(), "access must be accepted");
                }
            };
            let mut vp = || {
                rv = vc.try_call(()).expect("rvalid query ready");
            };
            let mut sp = || {
                rsp = sc.try_call(()).map(|v| v.to_u64());
            };
            let mut dp = || {
                rd = dc.try_call(()).expect("rdata query ready").to_u64();
            };
            self.sim.tick_parts(&mut [
                (self.access.1, &mut ap),
                (self.rvalid.1, &mut vp),
                (self.resp.1, &mut sp),
                (self.rdata.1, &mut dp),
            ]);
        }
        assert_eq!(rv, rsp.is_some(), "rvalid must match resp readiness");
        (rv, rsp, rd)
    }
}

fn rd(addr: u32) -> Option<RamAccess<16, 2>> {
    Some(RamAccess::read(addr))
}

fn wr(addr: u32, data: u64, mask: u64) -> Option<RamAccess<16, 2>> {
    Some(RamAccess::write(addr, b(data), Bits::<2>::from_u64(mask)))
}

#[test]
fn sync1rw_latency_pipeline_and_hold() {
    let mut h = Sync1H::<3>::new(SyncRam1rwCL::construct_with(Rdw::Old, RamInit::Zero));
    // c0 write, c1 read, c2 read other, c3 idle, c4 resp1, c5 resp2, c6 hold.
    assert_eq!(h.cycle(wr(2, 0xcafe, 0b11)), (false, None, 0));
    assert_eq!(h.cycle(rd(2)), (false, None, 0));
    assert_eq!(h.cycle(rd(3)), (false, None, 0));
    assert_eq!(h.cycle(None), (false, None, 0));
    assert_eq!(h.cycle(None), (true, Some(0xcafe), 0xcafe));
    assert_eq!(h.cycle(None), (true, Some(0x0000), 0x0000));
    // rdata holds the last response; no idle re-read.
    assert_eq!(h.cycle(wr(2, 0x1111, 0b11)), (false, None, 0x0000));
    assert_eq!(h.cycle(None), (false, None, 0x0000));
}

#[test]
fn sync1rw_latency1_back_to_back() {
    let mut h = Sync1H::<1>::new(SyncRam1rwCL::construct_with(Rdw::Old, RamInit::Ones));
    assert_eq!(h.cycle(rd(0)).1, None);
    assert_eq!(h.cycle(rd(1)).1, Some(0xffff));
    assert_eq!(h.cycle(wr(1, 0x00f0, 0b01)).1, Some(0xffff));
    // Write produced no response; read sees byte-merged word.
    assert_eq!(h.cycle(rd(1)).1, None);
    assert_eq!(h.cycle(None).1, Some(0xfff0));
}

#[test]
fn sync1rw_nochange_same_as_old() {
    let mut h = Sync1H::<2>::new(SyncRam1rwCL::construct_with(Rdw::NoChange, RamInit::Zero));
    h.cycle(wr(0, 0x2222, 0b11));
    h.cycle(rd(0));
    assert_eq!(h.cycle(None).1, None);
    assert_eq!(h.cycle(None).1, Some(0x2222));
}

#[test]
#[should_panic(expected = "second port")]
fn sync1rw_new_rejected() {
    let _ = SyncRam1rwCL::<16, 8, 2, 1>::construct_with(Rdw::New, RamInit::Zero);
}

#[test]
#[should_panic(expected = "poison")]
fn sync1rw_poison_read_panics() {
    let mut h = Sync1H::<1>::new(SyncRam1rwCL::construct());
    h.cycle(rd(4));
}

#[test]
fn sync1rw_random_golden() {
    // LATENCY=2, golden response queue.
    for seed in [7u64, 0x9999, 0x4242_4242] {
        let mut rng = Rng(seed);
        let mut h = Sync1H::<2>::new(SyncRam1rwCL::construct_with(Rdw::Old, RamInit::Zero));
        let mut mem = [0u64; 8];
        let mut due: Vec<Option<u64>> = vec![None, None];
        let mut hold = 0u64;
        for _ in 0..800 {
            let a = match rng.below(4) {
                0 => None,
                1 => rd(rng.below(8) as u32),
                _ => wr(rng.below(8) as u32, rng.next() & 0xffff, rng.below(4)),
            };
            let expected = due[0];
            if let Some(v) = expected {
                hold = v;
            }
            let (rv, rsp, rd_hold) = h.cycle(a);
            assert_eq!(rsp, expected, "seed={seed:#x}");
            assert_eq!(rv, expected.is_some());
            assert_eq!(rd_hold, hold, "rdata hold seed={seed:#x}");
            due.remove(0);
            let mut sample = None;
            if let Some(req) = a {
                if req.write {
                    let i = req.addr as usize;
                    mem[i] = merge16(mem[i], req.data.to_u64(), req.mask.to_u64());
                } else {
                    sample = Some(mem[req.addr as usize]);
                }
            }
            due.push(sample);
        }
    }
}

// ============================ register files ============================

struct Reg2H {
    sim: Sim,
    write: (Caller<RegFileWrite<16>, ()>, ExternalId),
    read0: (Caller<u32, B16>, ExternalId),
    read1: (Caller<u32, B16>, ExternalId),
}

impl Reg2H {
    fn new(comp: RegFile2r1wCL<16, 32, true>) -> Self {
        let mut sim = Sim::new();
        let c = sim.add(comp);
        let write = ext(&mut sim, &c, RegFile2r1wCL::<16, 32, true>::write_ref());
        let read0 = ext(&mut sim, &c, RegFile2r1wCL::<16, 32, true>::read0_ref());
        let read1 = ext(&mut sim, &c, RegFile2r1wCL::<16, 32, true>::read1_ref());
        sim.elaborate().expect("elaborate");
        Reg2H {
            sim,
            write,
            read0,
            read1,
        }
    }

    fn cycle(&mut self, w: Option<(u32, u64)>, a0: u32, a1: u32) -> (u64, u64) {
        let mut o0 = 0u64;
        let mut o1 = 0u64;
        {
            let wc = &self.write.0;
            let r0 = &self.read0.0;
            let r1 = &self.read1.0;
            let mut wp = || {
                if let Some((addr, data)) = w {
                    assert!(wc
                        .try_call(RegFileWrite { addr, data: b(data) })
                        .is_some());
                }
            };
            let mut p0 = || o0 = r0.try_call(a0).expect("read0 ready").to_u64();
            let mut p1 = || o1 = r1.try_call(a1).expect("read1 ready").to_u64();
            self.sim.tick_parts(&mut [
                (self.write.1, &mut wp),
                (self.read0.1, &mut p0),
                (self.read1.1, &mut p1),
            ]);
        }
        (o0, o1)
    }
}

#[test]
fn regfile2r1w_zero_reg_old_new() {
    let mut h = Reg2H::new(RegFile2r1wCL::construct());
    // Zero init, x0 hardwired: write to 0 dropped, read 0.
    assert_eq!(h.cycle(Some((0, 0x9999)), 0, 5), (0, 0));
    assert_eq!(h.cycle(None, 0, 5), (0, 0));
    // Old: same-cycle write invisible on both read ports.
    assert_eq!(h.cycle(Some((5, 0x1234)), 5, 5), (0, 0));
    assert_eq!(h.cycle(None, 5, 0), (0x1234, 0));

    let mut h = Reg2H::new(RegFile2r1wCL::construct_with(Rdw::New, RamInit::Zero));
    assert_eq!(h.cycle(Some((5, 0x1234)), 5, 6), (0x1234, 0));
    // Forwarding never overrides the zero register.
    assert_eq!(h.cycle(Some((0, 0x9999)), 0, 5), (0, 0x1234));
}

#[test]
#[should_panic(expected = "poison")]
fn regfile2r1w_poison_panics() {
    let mut h = Reg2H::new(RegFile2r1wCL::construct_with(Rdw::Old, RamInit::Poison));
    // x0 still reads zero under poison; x1 panics.
    assert_eq!(h.cycle(None, 0, 0), (0, 0));
    h.cycle(None, 1, 0);
}

struct Reg3H {
    sim: Sim,
    write0: (Caller<RegFileWrite<16>, ()>, ExternalId),
    write1: (Caller<RegFileWrite<16>, ()>, ExternalId),
    read0: (Caller<u32, B16>, ExternalId),
    read1: (Caller<u32, B16>, ExternalId),
    read2: (Caller<u32, B16>, ExternalId),
}

impl Reg3H {
    fn new(comp: RegFile3r2wCL<16, 32, true>) -> Self {
        let mut sim = Sim::new();
        let c = sim.add(comp);
        let write0 = ext(&mut sim, &c, RegFile3r2wCL::<16, 32, true>::write0_ref());
        let write1 = ext(&mut sim, &c, RegFile3r2wCL::<16, 32, true>::write1_ref());
        let read0 = ext(&mut sim, &c, RegFile3r2wCL::<16, 32, true>::read0_ref());
        let read1 = ext(&mut sim, &c, RegFile3r2wCL::<16, 32, true>::read1_ref());
        let read2 = ext(&mut sim, &c, RegFile3r2wCL::<16, 32, true>::read2_ref());
        sim.elaborate().expect("elaborate");
        Reg3H {
            sim,
            write0,
            write1,
            read0,
            read1,
            read2,
        }
    }

    fn cycle(
        &mut self,
        w0: Option<(u32, u64)>,
        w1: Option<(u32, u64)>,
        a: [u32; 3],
    ) -> [u64; 3] {
        let (mut o0, mut o1, mut o2) = (0u64, 0u64, 0u64);
        {
            let wc0 = &self.write0.0;
            let wc1 = &self.write1.0;
            let r0 = &self.read0.0;
            let r1 = &self.read1.0;
            let r2 = &self.read2.0;
            let mut wp0 = || {
                if let Some((addr, data)) = w0 {
                    assert!(wc0
                        .try_call(RegFileWrite { addr, data: b(data) })
                        .is_some());
                }
            };
            let mut wp1 = || {
                if let Some((addr, data)) = w1 {
                    assert!(wc1
                        .try_call(RegFileWrite { addr, data: b(data) })
                        .is_some());
                }
            };
            let mut p0 = || o0 = r0.try_call(a[0]).expect("read0 ready").to_u64();
            let mut p1 = || o1 = r1.try_call(a[1]).expect("read1 ready").to_u64();
            let mut p2 = || o2 = r2.try_call(a[2]).expect("read2 ready").to_u64();
            self.sim.tick_parts(&mut [
                (self.write0.1, &mut wp0),
                (self.write1.1, &mut wp1),
                (self.read0.1, &mut p0),
                (self.read1.1, &mut p1),
                (self.read2.1, &mut p2),
            ]);
        }
        [o0, o1, o2]
    }
}

#[test]
fn regfile3r2w_ww_priority_and_forwarding() {
    // HighWins (cv32e40p port B): write1 wins same-address dual write.
    let mut h = Reg3H::new(RegFile3r2wCL::construct());
    assert_eq!(
        h.cycle(Some((7, 0xaaaa)), Some((7, 0xbbbb)), [7, 7, 0]),
        [0, 0, 0]
    );
    assert_eq!(h.cycle(None, None, [7, 0, 0]), [0xbbbb, 0, 0]);

    // LowWins: write0 wins.
    let mut h = Reg3H::new(RegFile3r2wCL::construct_with(
        Rdw::Old,
        Ww::LowWins,
        RamInit::Zero,
    ));
    h.cycle(Some((7, 0xaaaa)), Some((7, 0xbbbb)), [0, 0, 0]);
    assert_eq!(h.cycle(None, None, [7, 0, 0])[0], 0xaaaa);

    // New forwarding follows the same priority.
    let mut h = Reg3H::new(RegFile3r2wCL::construct_with(
        Rdw::New,
        Ww::HighWins,
        RamInit::Zero,
    ));
    assert_eq!(
        h.cycle(Some((7, 0xaaaa)), Some((7, 0xbbbb)), [7, 7, 7]),
        [0xbbbb; 3]
    );
    let mut h = Reg3H::new(RegFile3r2wCL::construct_with(
        Rdw::New,
        Ww::LowWins,
        RamInit::Zero,
    ));
    assert_eq!(
        h.cycle(Some((7, 0xaaaa)), Some((7, 0xbbbb)), [7, 7, 7]),
        [0xaaaa; 3]
    );
    // Single-port forwarding under LowWins still forwards port 1.
    assert_eq!(h.cycle(None, Some((9, 0x7777)), [9, 0, 0])[0], 0x7777);
}

#[test]
#[should_panic(expected = "AssertNever")]
fn regfile3r2w_assert_never_panics() {
    let mut h = Reg3H::new(RegFile3r2wCL::construct_with(
        Rdw::Old,
        Ww::AssertNever,
        RamInit::Zero,
    ));
    h.cycle(Some((7, 1)), Some((7, 2)), [0, 0, 0]);
}

#[test]
fn regfile3r2w_assert_never_zero_reg_exempt() {
    let mut h = Reg3H::new(RegFile3r2wCL::construct_with(
        Rdw::Old,
        Ww::AssertNever,
        RamInit::Zero,
    ));
    // Both writes target the dropped zero register: no panic.
    assert_eq!(h.cycle(Some((0, 1)), Some((0, 2)), [0, 0, 0]), [0, 0, 0]);
}

#[test]
fn regfile3r2w_random_golden() {
    for (rdw, ww) in [
        (Rdw::Old, Ww::HighWins),
        (Rdw::New, Ww::HighWins),
        (Rdw::New, Ww::LowWins),
        (Rdw::Old, Ww::LowWins),
    ] {
        let mut rng = Rng(0x5eed ^ (rdw as u64) << 8 ^ (ww as u64));
        let mut h = Reg3H::new(RegFile3r2wCL::construct_with(rdw, ww, RamInit::Zero));
        let mut mem = [0u64; 32];
        for _ in 0..600 {
            let w0 = if rng.coin() {
                Some((rng.below(32) as u32, rng.next() & 0xffff))
            } else {
                None
            };
            let w1 = if rng.coin() {
                Some((rng.below(32) as u32, rng.next() & 0xffff))
            } else {
                None
            };
            let a = [
                rng.below(32) as u32,
                rng.below(32) as u32,
                rng.below(32) as u32,
            ];
            let mut expected = [0u64; 3];
            for i in 0..3 {
                expected[i] = if a[i] == 0 {
                    0
                } else if rdw == Rdw::New {
                    let (hi, lo) = if ww == Ww::LowWins { (w0, w1) } else { (w1, w0) };
                    if let Some((addr, data)) = hi {
                        if addr == a[i] {
                            data
                        } else if let Some((addr2, data2)) = lo {
                            if addr2 == a[i] {
                                data2
                            } else {
                                mem[a[i] as usize]
                            }
                        } else {
                            mem[a[i] as usize]
                        }
                    } else if let Some((addr2, data2)) = lo {
                        if addr2 == a[i] {
                            data2
                        } else {
                            mem[a[i] as usize]
                        }
                    } else {
                        mem[a[i] as usize]
                    }
                } else {
                    mem[a[i] as usize]
                };
            }
            assert_eq!(h.cycle(w0, w1, a), expected, "rdw={rdw:?} ww={ww:?}");
            let (first, second) = if ww == Ww::LowWins { (w1, w0) } else { (w0, w1) };
            for w in [first, second] {
                if let Some((addr, data)) = w {
                    if addr != 0 {
                        mem[addr as usize] = data;
                    }
                }
            }
        }
    }
}

// ============================ Ram1r1wCL ============================

struct Ram1r1wH<const LAT: usize> {
    sim: Sim,
    read: (Caller<u32, ()>, ExternalId),
    write: (Caller<RamWrite<16, 2>, ()>, ExternalId),
    rvalid: (Caller<(), bool>, ExternalId),
    resp: (Caller<(), B16>, ExternalId),
    rdata: (Caller<(), B16>, ExternalId),
}

impl<const LAT: usize> Ram1r1wH<LAT> {
    fn new(comp: Ram1r1wCL<16, 8, 2, LAT>) -> Self {
        let mut sim = Sim::new();
        let c = sim.add(comp);
        let read = ext(&mut sim, &c, Ram1r1wCL::<16, 8, 2, LAT>::read_ref());
        let write = ext(&mut sim, &c, Ram1r1wCL::<16, 8, 2, LAT>::write_ref());
        let rvalid = ext(&mut sim, &c, Ram1r1wCL::<16, 8, 2, LAT>::rvalid_ref());
        let resp = ext(&mut sim, &c, Ram1r1wCL::<16, 8, 2, LAT>::resp_ref());
        let rdata = ext(&mut sim, &c, Ram1r1wCL::<16, 8, 2, LAT>::rdata_ref());
        sim.elaborate().expect("elaborate");
        Ram1r1wH {
            sim,
            read,
            write,
            rvalid,
            resp,
            rdata,
        }
    }

    fn cycle(
        &mut self,
        r: Option<u32>,
        w: Option<RamWrite<16, 2>>,
    ) -> (bool, Option<u64>, u64) {
        let mut rv = false;
        let mut rsp = None;
        let mut rd_hold = 0u64;
        {
            let rc = &self.read.0;
            let wc = &self.write.0;
            let vc = &self.rvalid.0;
            let sc = &self.resp.0;
            let dc = &self.rdata.0;
            let mut rp = || {
                if let Some(addr) = r {
                    assert!(rc.try_call(addr).is_some());
                }
            };
            let mut wp = || {
                if let Some(req) = w {
                    assert!(wc.try_call(req).is_some());
                }
            };
            let mut vp = || rv = vc.try_call(()).expect("rvalid ready");
            let mut sp = || rsp = sc.try_call(()).map(|v| v.to_u64());
            let mut dp = || rd_hold = dc.try_call(()).expect("rdata ready").to_u64();
            self.sim.tick_parts(&mut [
                (self.read.1, &mut rp),
                (self.write.1, &mut wp),
                (self.rvalid.1, &mut vp),
                (self.resp.1, &mut sp),
                (self.rdata.1, &mut dp),
            ]);
        }
        assert_eq!(rv, rsp.is_some());
        (rv, rsp, rd_hold)
    }
}

#[test]
fn ram1r1w_rdw_modes() {
    // Old: read same address as same-cycle write returns old.
    let mut h = Ram1r1wH::<1>::new(Ram1r1wCL::construct_with(Rdw::Old, RamInit::Zero));
    h.cycle(None, Some(RamWrite::full(3, b(0x1111))));
    assert_eq!(h.cycle(Some(3), Some(RamWrite::full(3, b(0x2222)))).1, None);
    assert_eq!(h.cycle(Some(3), None).1, Some(0x1111));
    assert_eq!(h.cycle(None, None).1, Some(0x2222));

    // New: forwarded, mask-merged.
    let mut h = Ram1r1wH::<1>::new(Ram1r1wCL::construct_with(Rdw::New, RamInit::Zero));
    h.cycle(None, Some(RamWrite::full(3, b(0x1111))));
    let w = RamWrite {
        addr: 3,
        data: b(0xab34),
        mask: Bits::<2>::from_u64(0b10),
    };
    h.cycle(Some(3), Some(w));
    assert_eq!(h.cycle(None, None).1, Some(0xab11));

    // NoChange: any write claim suppresses the response, hold.
    let mut h = Ram1r1wH::<1>::new(Ram1r1wCL::construct_with(Rdw::NoChange, RamInit::Zero));
    h.cycle(None, Some(RamWrite::full(3, b(0x1111))));
    h.cycle(Some(3), None);
    assert_eq!(h.cycle(None, None), (true, Some(0x1111), 0x1111));
    // Write to a different address still suppresses.
    h.cycle(Some(3), Some(RamWrite::full(4, b(0x2222))));
    assert_eq!(h.cycle(None, None), (false, None, 0x1111));
    h.cycle(Some(3), None);
    assert_eq!(h.cycle(None, None).1, Some(0x1111));
}

#[test]
fn ram1r1w_random_golden() {
    for rdw in [Rdw::Old, Rdw::New, Rdw::NoChange] {
        let mut rng = Rng(0x1111_u64 ^ (rdw as u64));
        let mut h = Ram1r1wH::<2>::new(Ram1r1wCL::construct_with(rdw, RamInit::Zero));
        let mut mem = [0u64; 8];
        let mut due: Vec<Option<u64>> = vec![None, None];
        let mut hold = 0u64;
        for _ in 0..800 {
            let r = if rng.coin() {
                Some(rng.below(8) as u32)
            } else {
                None
            };
            let w = if rng.coin() {
                Some(RamWrite {
                    addr: rng.below(8) as u32,
                    data: b(rng.next() & 0xffff),
                    mask: Bits::<2>::from_u64(rng.below(4)),
                })
            } else {
                None
            };
            let expected = due[0];
            if let Some(v) = expected {
                hold = v;
            }
            let (_, rsp, rd_hold) = h.cycle(r, w);
            assert_eq!(rsp, expected, "rdw={rdw:?}");
            assert_eq!(rd_hold, hold, "rdw={rdw:?}");
            due.remove(0);
            let mut sample = None;
            if let Some(addr) = r {
                if !(rdw == Rdw::NoChange && w.is_some()) {
                    let mut out = mem[addr as usize];
                    if rdw == Rdw::New {
                        if let Some(req) = w {
                            if req.addr == addr {
                                out = merge16(out, req.data.to_u64(), req.mask.to_u64());
                            }
                        }
                    }
                    sample = Some(out);
                }
            }
            if let Some(req) = w {
                let a = req.addr as usize;
                mem[a] = merge16(mem[a], req.data.to_u64(), req.mask.to_u64());
            }
            due.push(sample);
        }
    }
}

// ============================ Ram2rwCL ============================

struct Ram2rwH<const LAT: usize> {
    sim: Sim,
    access0: (Caller<RamAccess<16, 2>, ()>, ExternalId),
    access1: (Caller<RamAccess<16, 2>, ()>, ExternalId),
    rvalid0: (Caller<(), bool>, ExternalId),
    resp0: (Caller<(), B16>, ExternalId),
    rdata0: (Caller<(), B16>, ExternalId),
    rvalid1: (Caller<(), bool>, ExternalId),
    resp1: (Caller<(), B16>, ExternalId),
    rdata1: (Caller<(), B16>, ExternalId),
}

impl<const LAT: usize> Ram2rwH<LAT> {
    fn new(comp: Ram2rwCL<16, 8, 2, LAT>) -> Self {
        let mut sim = Sim::new();
        let c = sim.add(comp);
        let access0 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::access0_ref());
        let access1 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::access1_ref());
        let rvalid0 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::rvalid0_ref());
        let resp0 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::resp0_ref());
        let rdata0 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::rdata0_ref());
        let rvalid1 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::rvalid1_ref());
        let resp1 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::resp1_ref());
        let rdata1 = ext(&mut sim, &c, Ram2rwCL::<16, 8, 2, LAT>::rdata1_ref());
        sim.elaborate().expect("elaborate");
        Ram2rwH {
            sim,
            access0,
            access1,
            rvalid0,
            resp0,
            rdata0,
            rvalid1,
            resp1,
            rdata1,
        }
    }

    /// ((rvalid0, resp0, hold0), (rvalid1, resp1, hold1))
    fn cycle(
        &mut self,
        a0: Option<RamAccess<16, 2>>,
        a1: Option<RamAccess<16, 2>>,
    ) -> ((bool, Option<u64>, u64), (bool, Option<u64>, u64)) {
        let mut o0 = (false, None, 0u64);
        let mut o1 = (false, None, 0u64);
        {
            let ac0 = &self.access0.0;
            let ac1 = &self.access1.0;
            let v0 = &self.rvalid0.0;
            let s0 = &self.resp0.0;
            let d0 = &self.rdata0.0;
            let v1 = &self.rvalid1.0;
            let s1 = &self.resp1.0;
            let d1 = &self.rdata1.0;
            let mut ap0 = || {
                if let Some(req) = a0 {
                    assert!(ac0.try_call(req).is_some());
                }
            };
            let mut ap1 = || {
                if let Some(req) = a1 {
                    assert!(ac1.try_call(req).is_some());
                }
            };
            let mut vp0 = || o0.0 = v0.try_call(()).expect("rvalid0 ready");
            let mut sp0 = || o0.1 = s0.try_call(()).map(|v| v.to_u64());
            let mut dp0 = || o0.2 = d0.try_call(()).expect("rdata0 ready").to_u64();
            let mut vp1 = || o1.0 = v1.try_call(()).expect("rvalid1 ready");
            let mut sp1 = || o1.1 = s1.try_call(()).map(|v| v.to_u64());
            let mut dp1 = || o1.2 = d1.try_call(()).expect("rdata1 ready").to_u64();
            self.sim.tick_parts(&mut [
                (self.access0.1, &mut ap0),
                (self.access1.1, &mut ap1),
                (self.rvalid0.1, &mut vp0),
                (self.resp0.1, &mut sp0),
                (self.rdata0.1, &mut dp0),
                (self.rvalid1.1, &mut vp1),
                (self.resp1.1, &mut sp1),
                (self.rdata1.1, &mut dp1),
            ]);
        }
        assert_eq!(o0.0, o0.1.is_some());
        assert_eq!(o1.0, o1.1.is_some());
        (o0, o1)
    }
}

#[test]
fn ram2rw_ww_per_lane_and_rdw_asymmetry() {
    // WW HighWins per lane: port0 writes low lane, port1 high
    // lane of the same word; both lanes land. Overlapping lane:
    // port1 wins.
    let mut h = Ram2rwH::<1>::new(Ram2rwCL::construct_with(
        Rdw::Old,
        Rdw::Old,
        Ww::HighWins,
        RamInit::Zero,
    ));
    h.cycle(wr(3, 0xaa11, 0b01), wr(3, 0xbb22, 0b10));
    h.cycle(rd(3), rd(3));
    let (o0, o1) = h.cycle(None, None);
    assert_eq!(o0.1, Some(0xbb11));
    assert_eq!(o1.1, Some(0xbb11));
    h.cycle(wr(3, 0xcccc, 0b11), wr(3, 0xdddd, 0b01));
    h.cycle(rd(3), None);
    assert_eq!(h.cycle(None, None).0 .1, Some(0xccdd));

    // WW LowWins overlapping: port0 wins its lanes.
    let mut h = Ram2rwH::<1>::new(Ram2rwCL::construct_with(
        Rdw::Old,
        Rdw::Old,
        Ww::LowWins,
        RamInit::Zero,
    ));
    h.cycle(wr(3, 0xcccc, 0b11), wr(3, 0xdddd, 0b01));
    h.cycle(rd(3), None);
    assert_eq!(h.cycle(None, None).0 .1, Some(0xcccc));

    // Transparency asymmetry: rdw0=New (port0 read sees port1
    // write), rdw1=Old (port1 read does not see port0 write).
    let mut h = Ram2rwH::<1>::new(Ram2rwCL::construct_with(
        Rdw::New,
        Rdw::Old,
        Ww::HighWins,
        RamInit::Zero,
    ));
    h.cycle(wr(3, 0x1111, 0b11), None);
    h.cycle(rd(3), wr(3, 0x2222, 0b11));
    assert_eq!(h.cycle(None, None).0 .1, Some(0x2222));
    h.cycle(wr(3, 0x3333, 0b11), rd(3));
    assert_eq!(h.cycle(None, None).1 .1, Some(0x2222));

    // NoChange on port0 only.
    let mut h = Ram2rwH::<1>::new(Ram2rwCL::construct_with(
        Rdw::NoChange,
        Rdw::Old,
        Ww::HighWins,
        RamInit::Zero,
    ));
    h.cycle(wr(3, 0x1111, 0b11), None);
    h.cycle(rd(3), wr(4, 0x2222, 0b11));
    assert_eq!(h.cycle(None, None).0, (false, None, 0));
    h.cycle(rd(3), rd(4));
    let (o0, o1) = h.cycle(None, None);
    assert_eq!(o0.1, Some(0x1111));
    assert_eq!(o1.1, Some(0x2222));
}

#[test]
#[should_panic(expected = "AssertNever")]
fn ram2rw_assert_never_disjoint_masks_still_panics() {
    // prim_ram_2p contract: any same-address dual write, even
    // with disjoint byte masks.
    let mut h = Ram2rwH::<1>::new(Ram2rwCL::construct_with(
        Rdw::Old,
        Rdw::Old,
        Ww::AssertNever,
        RamInit::Zero,
    ));
    h.cycle(wr(3, 0xaa11, 0b01), wr(3, 0xbb22, 0b10));
}

#[test]
fn ram2rw_random_golden() {
    for (rdw0, rdw1, ww) in [
        (Rdw::Old, Rdw::Old, Ww::HighWins),
        (Rdw::New, Rdw::Old, Ww::HighWins),
        (Rdw::Old, Rdw::New, Ww::LowWins),
        (Rdw::NoChange, Rdw::New, Ww::LowWins),
        (Rdw::New, Rdw::NoChange, Ww::HighWins),
    ] {
        let mut rng = Rng(0x2222_u64 ^ (rdw0 as u64) << 4 ^ (rdw1 as u64) << 8 ^ (ww as u64));
        let mut h = Ram2rwH::<2>::new(Ram2rwCL::construct_with(rdw0, rdw1, ww, RamInit::Zero));
        let mut mem = [0u64; 8];
        let mut due0: Vec<Option<u64>> = vec![None, None];
        let mut due1: Vec<Option<u64>> = vec![None, None];
        let (mut hold0, mut hold1) = (0u64, 0u64);
        for _ in 0..800 {
            let mk = |rng: &mut Rng| match rng.below(4) {
                0 => None,
                1 => rd(rng.below(8) as u32),
                _ => wr(rng.below(8) as u32, rng.next() & 0xffff, rng.below(4)),
            };
            let a0 = mk(&mut rng);
            let a1 = mk(&mut rng);
            if let Some(v) = due0[0] {
                hold0 = v;
            }
            if let Some(v) = due1[0] {
                hold1 = v;
            }
            let (o0, o1) = h.cycle(a0, a1);
            assert_eq!(o0.1, due0[0], "rdw0={rdw0:?} rdw1={rdw1:?} ww={ww:?}");
            assert_eq!(o1.1, due1[0], "rdw0={rdw0:?} rdw1={rdw1:?} ww={ww:?}");
            assert_eq!(o0.2, hold0);
            assert_eq!(o1.2, hold1);
            due0.remove(0);
            due1.remove(0);
            let sample = |a: Option<RamAccess<16, 2>>,
                          other: Option<RamAccess<16, 2>>,
                          rdw: Rdw,
                          mem: &[u64; 8]|
             -> Option<u64> {
                let a = a?;
                if a.write {
                    return None;
                }
                let other_write = other.map(|b| b.write).unwrap_or(false);
                if rdw == Rdw::NoChange && other_write {
                    return None;
                }
                let mut out = mem[a.addr as usize];
                if rdw == Rdw::New {
                    if let Some(b) = other {
                        if b.write && b.addr == a.addr {
                            out = merge16(out, b.data.to_u64(), b.mask.to_u64());
                        }
                    }
                }
                Some(out)
            };
            due0.push(sample(a0, a1, rdw0, &mem));
            due1.push(sample(a1, a0, rdw1, &mem));
            let (first, second) = if ww == Ww::LowWins { (a1, a0) } else { (a0, a1) };
            for a in [first, second] {
                if let Some(req) = a {
                    if req.write {
                        let i = req.addr as usize;
                        mem[i] = merge16(mem[i], req.data.to_u64(), req.mask.to_u64());
                    }
                }
            }
        }
    }
}

// ============================ geometry / misc ============================

#[test]
#[should_panic(expected = "divisible")]
fn geom_lane_divisibility_asserted() {
    let _ = AsyncRamCL::<20, 8, 3>::construct();
}

#[test]
#[should_panic(expected = "LATENCY")]
fn geom_latency_zero_asserted() {
    let _ = SyncRam1rwCL::<16, 8, 2, 0>::construct();
}

#[test]
#[should_panic(expected = "out of range")]
fn oor_address_panics() {
    let mut h = AsyncH::new(AsyncRamCL::construct_with(Rdw::Old, RamInit::Zero));
    h.cycle(None, 8);
}

#[test]
fn non_pow2_depth_and_wide_word() {
    // DEPTH=5, W=32, LANES=4 (byte lanes), latency 1.
    let mut sim = Sim::new();
    let c = sim.add(SyncRam1rwCL::<32, 5, 4, 1>::construct_with(
        Rdw::Old,
        RamInit::Zero,
    ));
    let access = ext(
        &mut sim,
        &c,
        SyncRam1rwCL::<32, 5, 4, 1>::access_ref(),
    );
    let resp = ext(&mut sim, &c, SyncRam1rwCL::<32, 5, 4, 1>::resp_ref());
    sim.elaborate().expect("elaborate");
    let cycle = |sim: &mut Sim, a: Option<RamAccess<32, 4>>| -> Option<u64> {
        let mut out = None;
        {
            let ac = &access.0;
            let sc = &resp.0;
            let mut ap = || {
                if let Some(req) = a {
                    assert!(ac.try_call(req).is_some());
                }
            };
            let mut sp = || out = sc.try_call(()).map(|v| v.to_u64());
            sim.tick_parts(&mut [(access.1, &mut ap), (resp.1, &mut sp)]);
        }
        out
    };
    cycle(
        &mut sim,
        Some(RamAccess::write(
            4,
            Bits::<32>::from_u64(0xdead_beef),
            Bits::<4>::from_u64(0b0101),
        )),
    );
    cycle(&mut sim, Some(RamAccess::read(4)));
    assert_eq!(cycle(&mut sim, None), Some(0x00ad_00ef));
}

#[test]
#[should_panic(expected = "poison")]
fn tick_reset_returns_to_poison() {
    // Documented caveat: init applies at construction;
    // tick_reset restores state defaults (all lanes poison).
    let mut h = AsyncH::new(AsyncRamCL::construct_with(Rdw::Old, RamInit::Zero));
    assert_eq!(h.cycle(Some(RamWrite::full(1, b(0x1234))), 1), 0);
    h.sim.tick_reset();
    h.cycle(None, 1);
}
