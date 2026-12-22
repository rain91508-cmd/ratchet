//! Tests for `ratchet_stdlib::sync_fifo` (Amaranth `SyncFIFO` /
//! `SyncFIFOBuffered` translation).
//!
//! Equivalence judge: stimulus replay against the original
//! Amaranth design generated to Verilog
//! (`amaranth.back.verilog.convert` over the census clone at
//! width 8; depths 1/4/5 sync, 1/2/4/5 buffered), simulated with
//! Icarus Verilog. Each embedded vector packs one cycle:
//! bit0 `w_en`, bit1 `r_en`, bits[9:2] `w_data`, bit10 `w_rdy`,
//! bit11 `r_rdy`, bits[14:12] `level`, bits[22:15] `r_data`
//! (masked to 0 when `!r_rdy`; upstream `r_data` is reset-less
//! there and was `x` in the buffered Verilog). Stimulus phases per
//! 160-cycle run: fill, drain, simultaneous read+write, random,
//! write-biased random — full, empty, simultaneous-accept and
//! (buffered depth 2) inner-full-but-not-total cycles all occur.
//! The replay also asserts the query callees return cycle-start
//! values before *and after* the cycle's transfer attempts.
//!
//! Directed + randomized golden-model runs (independent
//! `VecDeque` model below) cover depths 0/1/2/3/4/5/8 and a
//! non-`Bits` payload.

use ratchet::{bind, Bits, Caller, CompHandle, Sim};
use ratchet_stdlib::sync_fifo::{SyncFifoBufferedCL, SyncFifoCL};
use std::collections::VecDeque;
use std::fmt::Debug;

struct Handles<T: Copy> {
    enq: Caller<T, ()>,
    deq: Caller<(), T>,
    peek: Caller<(), T>,
    level: Caller<(), u32>,
    writable: Caller<(), bool>,
    readable: Caller<(), bool>,
}

macro_rules! make_handles {
    ($sim:expr, $q:expr, $ty:ty) => {{
        let mut h = Handles {
            enq: Caller::unbound(),
            deq: Caller::unbound(),
            peek: Caller::unbound(),
            level: Caller::unbound(),
            writable: Caller::unbound(),
            readable: Caller::unbound(),
        };
        bind(&mut h.enq, $q, <$ty>::enq_ref());
        bind(&mut h.deq, $q, <$ty>::deq_ref());
        bind(&mut h.peek, $q, <$ty>::peek_ref());
        bind(&mut h.level, $q, <$ty>::level_ref());
        bind(&mut h.writable, $q, <$ty>::writable_ref());
        bind(&mut h.readable, $q, <$ty>::readable_ref());
        $sim.declare_external(&h.enq);
        $sim.declare_external(&h.deq);
        $sim.declare_external(&h.peek);
        $sim.declare_external(&h.level);
        $sim.declare_external(&h.writable);
        $sim.declare_external(&h.readable);
        h
    }};
}

#[derive(Debug, PartialEq)]
struct Obs<T: Copy> {
    writable: bool,
    readable: bool,
    level: u32,
    peek: Option<T>,
    enq: Option<bool>,
    deq: Option<Option<T>>,
}

/// One cycle: query, attempt transfers, query again (must be the
/// same cycle-start values, including `peek` after `deq`).
fn run_cycle<T: Copy + PartialEq + Debug>(
    sim: &mut Sim,
    h: &Handles<T>,
    w_en: bool,
    w_data: T,
    r_en: bool,
) -> Obs<T> {
    let mut obs = None;
    sim.tick_with(|| {
        let writable = h.writable.try_call(()).expect("writable query");
        let readable = h.readable.try_call(()).expect("readable query");
        let level = h.level.try_call(()).expect("level query");
        let peek = h.peek.try_call(());
        assert_eq!(peek.is_some(), readable, "peek ready iff readable");
        let enq = if w_en {
            Some(h.enq.try_call(w_data).is_some())
        } else {
            None
        };
        let deq = if r_en { Some(h.deq.try_call(())) } else { None };
        // Cycle-start signal values survive the attempts.
        assert_eq!(h.writable.try_call(()), Some(writable));
        assert_eq!(h.readable.try_call(()), Some(readable));
        assert_eq!(h.level.try_call(()), Some(level));
        assert_eq!(h.peek.try_call(()), peek);
        obs = Some(Obs {
            writable,
            readable,
            level,
            peek,
            enq,
            deq,
        });
    });
    obs.expect("tick ran")
}

// ---- embedded Amaranth-Verilog replay vectors ----
// sync1: SyncFifo DEPTH=1, width 8
const SYNC1: &[u32] = &[
    0x00041d, 0x039891, 0x039905, 0x039979, 0x0399ed, 0x039a61, 0x039ad5, 0x039b49, 0x039bbd,
    0x039831, 0x0398a5, 0x039919, 0x03998d, 0x039a01, 0x039a75, 0x039ae9, 0x039b5d, 0x039bd1,
    0x039845, 0x0398b9, 0x03992d, 0x0399a1, 0x039a15, 0x039a89, 0x039afd, 0x039b71, 0x039be5,
    0x039859, 0x0398cd, 0x039941, 0x0399b5, 0x039a29, 0x039a9e, 0x000712, 0x000786, 0x0007fa,
    0x00046e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x239993, 0x000607, 0x409a7b, 0x0006ef, 0x5d9b63, 0x0007d7, 0x7a984b,
    0x0004bf, 0x179933, 0x0005a7, 0x349a1b, 0x00068f, 0x519b03, 0x000777, 0x6e9beb, 0x00045f,
    0x0b98d3, 0x000547, 0x2899bb, 0x00062f, 0x459aa3, 0x000717, 0x629b8b, 0x0007ff, 0x7f9873,
    0x0004e7, 0x1c995b, 0x0005cf, 0x399a43, 0x0006b7, 0x569b2b, 0x00079d, 0x739812, 0x000487,
    0x1098f8, 0x10996d, 0x1099e2, 0x000657, 0x4a9ac8, 0x4a9b3d, 0x4a9bb2, 0x000427, 0x049898,
    0x04990d, 0x049982, 0x0005f7, 0x3e9a68, 0x3e9add, 0x3e9b52, 0x0007c7, 0x789838, 0x7898ad,
    0x789922, 0x000597, 0x329a08, 0x329a7d, 0x329af2, 0x000767, 0x6c9bd8, 0x6c984d, 0x6c98c2,
    0x000537, 0x2699a8, 0x269a1d, 0x269a93, 0x000707, 0x609b7a, 0x0007ed, 0x7d9861, 0x7d98d5,
    0x7d9948, 0x7d99bd, 0x7d9a31, 0x7d9aa5, 0x7d9b18, 0x7d9b8f, 0x000401, 0x001875, 0x0018e8,
    0x00195d, 0x0019d3, 0x000647, 0x489aba, 0x00072d, 0x659ba1, 0x659815, 0x659888, 0x6598fd,
    0x659971, 0x6599e5, 0x659a58, 0x659acf, 0x000741, 0x681bb5, 0x681828,
];
// sync4: SyncFifo DEPTH=4, width 8
const SYNC4: &[u32] = &[
    0x00041d, 0x039c91, 0x03ad05, 0x03bd79, 0x03c9ed, 0x03ca61, 0x03cad5, 0x03cb49, 0x03cbbd,
    0x03c831, 0x03c8a5, 0x03c919, 0x03c98d, 0x03ca01, 0x03ca75, 0x03cae9, 0x03cb5d, 0x03cbd1,
    0x03c845, 0x03c8b9, 0x03c92d, 0x03c9a1, 0x03ca15, 0x03ca89, 0x03cafd, 0x03cb71, 0x03cbe5,
    0x03c859, 0x03c8cd, 0x03c941, 0x03c9b5, 0x03ca29, 0x03ca9e, 0x123f12, 0x20af86, 0x2f1ffa,
    0x00046e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x239d93, 0x321e07, 0x409e7b, 0x4f1eef, 0x5d9f63, 0x6c1fd7, 0x7a9c4b,
    0x091cbf, 0x179d33, 0x261da7, 0x349e1b, 0x431e8f, 0x519f03, 0x601f77, 0x6e9feb, 0x7d1c5f,
    0x0b9cd3, 0x1a1d47, 0x289dbb, 0x371e2f, 0x459ea3, 0x541f17, 0x629f8b, 0x711fff, 0x7f9c73,
    0x0e1ce7, 0x1c9d5b, 0x2b1dcf, 0x399e43, 0x481eb7, 0x569f2b, 0x651f9c, 0x651c11, 0x652c86,
    0x021cfb, 0x1f1d6c, 0x1f1de1, 0x1f2e56, 0x3c1ecb, 0x591f3c, 0x591fb1, 0x592c26, 0x761c9b,
    0x131d0c, 0x131d81, 0x132df6, 0x301e6b, 0x4d1edc, 0x4d1f51, 0x4d2fc6, 0x6a1c3b, 0x071cac,
    0x071d21, 0x072d96, 0x241e0b, 0x411e7c, 0x411ef1, 0x412f66, 0x5e1fdb, 0x7b1c4c, 0x7b1cc1,
    0x7b2d36, 0x181dab, 0x351e1e, 0x000691, 0x521f05, 0x522f79, 0x523fec, 0x523c61, 0x5248d5,
    0x524949, 0x5249bc, 0x524a33, 0x60bea5, 0x60cb19, 0x60cb8c, 0x60c801, 0x60c877, 0x6f3ceb,
    0x0c3d5e, 0x54add1, 0x54be45, 0x54cab9, 0x54cb2c, 0x54cba1, 0x54c815, 0x54c889, 0x54c8fc,
    0x54c973, 0x1d3de5, 0x1d4a59, 0x1d4acc, 0x1d4b41, 0x1d4bb7, 0x3a3c2b,
];
// sync5: SyncFifo DEPTH=5, width 8
const SYNC5: &[u32] = &[
    0x00041d, 0x039c91, 0x03ad05, 0x03bd79, 0x03cded, 0x03da61, 0x03dad5, 0x03db49, 0x03dbbd,
    0x03d831, 0x03d8a5, 0x03d919, 0x03d98d, 0x03da01, 0x03da75, 0x03dae9, 0x03db5d, 0x03dbd1,
    0x03d845, 0x03d8b9, 0x03d92d, 0x03d9a1, 0x03da15, 0x03da89, 0x03dafd, 0x03db71, 0x03dbe5,
    0x03d859, 0x03d8cd, 0x03d941, 0x03d9b5, 0x03da29, 0x03da9e, 0x124f12, 0x20bf86, 0x2f2ffa,
    0x3d9c6e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x239d93, 0x321e07, 0x409e7b, 0x4f1eef, 0x5d9f63, 0x6c1fd7, 0x7a9c4b,
    0x091cbf, 0x179d33, 0x261da7, 0x349e1b, 0x431e8f, 0x519f03, 0x601f77, 0x6e9feb, 0x7d1c5f,
    0x0b9cd3, 0x1a1d47, 0x289dbb, 0x371e2f, 0x459ea3, 0x541f17, 0x629f8b, 0x711fff, 0x7f9c73,
    0x0e1ce7, 0x1c9d5b, 0x2b1dcf, 0x399e43, 0x481eb7, 0x569f2b, 0x651f9f, 0x739c10, 0x739c85,
    0x73acfa, 0x109d6f, 0x2d9de0, 0x2d9e55, 0x2daeca, 0x4a9f3f, 0x679fb0, 0x679c25, 0x67ac9a,
    0x049d0f, 0x219d80, 0x219df5, 0x21ae6a, 0x3e9edf, 0x5b9f50, 0x5b9fc5, 0x5bac3a, 0x789caf,
    0x159d20, 0x159d95, 0x15ae0a, 0x329e7f, 0x4f9ef0, 0x4f9f65, 0x4fafda, 0x6c9c4f, 0x099cc0,
    0x099d35, 0x09adaa, 0x269e1f, 0x439e92, 0x000705, 0x609f79, 0x60afed, 0x60bc60, 0x60bcd5,
    0x60cd49, 0x60d9bd, 0x60da30, 0x60daa7, 0x6f4f19, 0x6f5b8d, 0x6f5800, 0x6f5875, 0x6f58eb,
    0x7dcd5f, 0x1acdd2, 0x293e45, 0x294eb9, 0x295b2d, 0x295ba0, 0x295815, 0x295889, 0x2958fd,
    0x295970, 0x2959e7, 0x634e59, 0x635acd, 0x635b40, 0x635bb5, 0x63582b,
];
// buf1: SyncFifoBuffered DEPTH=1, width 8
const BUF1: &[u32] = &[
    0x00041d, 0x039891, 0x039905, 0x039979, 0x0399ed, 0x039a61, 0x039ad5, 0x039b49, 0x039bbd,
    0x039831, 0x0398a5, 0x039919, 0x03998d, 0x039a01, 0x039a75, 0x039ae9, 0x039b5d, 0x039bd1,
    0x039845, 0x0398b9, 0x03992d, 0x0399a1, 0x039a15, 0x039a89, 0x039afd, 0x039b71, 0x039be5,
    0x039859, 0x0398cd, 0x039941, 0x0399b5, 0x039a29, 0x039a9e, 0x000712, 0x000786, 0x0007fa,
    0x00046e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x239993, 0x000607, 0x409a7b, 0x0006ef, 0x5d9b63, 0x0007d7, 0x7a984b,
    0x0004bf, 0x179933, 0x0005a7, 0x349a1b, 0x00068f, 0x519b03, 0x000777, 0x6e9beb, 0x00045f,
    0x0b98d3, 0x000547, 0x2899bb, 0x00062f, 0x459aa3, 0x000717, 0x629b8b, 0x0007ff, 0x7f9873,
    0x0004e7, 0x1c995b, 0x0005cf, 0x399a43, 0x0006b7, 0x569b2b, 0x00079e, 0x000413, 0x021884,
    0x0218f9, 0x02196e, 0x0005e3, 0x3c1a54, 0x3c1ac9, 0x3c1b3e, 0x0007b3, 0x761824, 0x761899,
    0x76190e, 0x000583, 0x3019f4, 0x301a69, 0x301ade, 0x000753, 0x6a1bc4, 0x6a1839, 0x6a18ae,
    0x000523, 0x241994, 0x241a09, 0x241a7e, 0x0006f3, 0x5e1b64, 0x5e1bd9, 0x5e184e, 0x0004c3,
    0x181934, 0x1819a9, 0x181a1d, 0x181a91, 0x181b04, 0x181b79, 0x181bef, 0x000463, 0x0c18d6,
    0x000549, 0x2919bd, 0x291a31, 0x291aa4, 0x291b19, 0x291b8d, 0x291801, 0x291874, 0x2918eb,
    0x00055d, 0x2b99d1, 0x2b9a44, 0x2b9ab9, 0x2b9b2f, 0x0007a3, 0x741816, 0x000489, 0x1118fd,
    0x111971, 0x1119e4, 0x111a59, 0x111acd, 0x111b41, 0x111bb4, 0x11182b,
];
// buf2: SyncFifoBuffered DEPTH=2, width 8
const BUF2: &[u32] = &[
    0x00041d, 0x001091, 0x039d05, 0x03a979, 0x03a9ed, 0x03aa61, 0x03aad5, 0x03ab49, 0x03abbd,
    0x03a831, 0x03a8a5, 0x03a919, 0x03a98d, 0x03aa01, 0x03aa75, 0x03aae9, 0x03ab5d, 0x03abd1,
    0x03a845, 0x03a8b9, 0x03a92d, 0x03a9a1, 0x03aa15, 0x03aa89, 0x03aafd, 0x03ab71, 0x03abe5,
    0x03a859, 0x03a8cd, 0x03a941, 0x03a9b5, 0x03aa29, 0x03aa9e, 0x209f12, 0x000786, 0x0007fa,
    0x00046e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x001193, 0x239e07, 0x00127b, 0x409eef, 0x001363, 0x5d9fd7, 0x00104b,
    0x7a9cbf, 0x001133, 0x179da7, 0x00121b, 0x349e8f, 0x001303, 0x519f77, 0x0013eb, 0x6e9c5f,
    0x0010d3, 0x0b9d47, 0x0011bb, 0x289e2f, 0x0012a3, 0x459f17, 0x00138b, 0x629fff, 0x001073,
    0x7f9ce7, 0x00115b, 0x1c9dcf, 0x001243, 0x399eb7, 0x00132b, 0x569f9d, 0x56a812, 0x739c87,
    0x0010f8, 0x109d6d, 0x10a9e2, 0x2d9e57, 0x0012c8, 0x4a9f3d, 0x4aabb2, 0x679c27, 0x001098,
    0x049d0d, 0x04a982, 0x219df7, 0x001268, 0x3e9edd, 0x3eab52, 0x5b9fc7, 0x001038, 0x789cad,
    0x78a922, 0x159d97, 0x001208, 0x329e7d, 0x32aaf2, 0x4f9f67, 0x0013d8, 0x6c9c4d, 0x6ca8c2,
    0x099d37, 0x0011a8, 0x269e1d, 0x26aa91, 0x26ab05, 0x26ab78, 0x26abed, 0x26a861, 0x26a8d5,
    0x26a948, 0x26a9bf, 0x439e31, 0x43aaa5, 0x43ab18, 0x43ab8d, 0x43a803, 0x461c77, 0x0010ea,
    0x0e9d5d, 0x0ea9d1, 0x0eaa45, 0x0eaab8, 0x0eab2d, 0x0eaba1, 0x0ea815, 0x0ea888, 0x0ea8ff,
    0x2b9d71, 0x2ba9e5, 0x2baa58, 0x2baacd, 0x2bab43, 0x2e1fb7, 0x00102a,
];
// buf4: SyncFifoBuffered DEPTH=4, width 8
const BUF4: &[u32] = &[
    0x00041d, 0x001491, 0x03ad05, 0x03bd79, 0x03c9ed, 0x03ca61, 0x03cad5, 0x03cb49, 0x03cbbd,
    0x03c831, 0x03c8a5, 0x03c919, 0x03c98d, 0x03ca01, 0x03ca75, 0x03cae9, 0x03cb5d, 0x03cbd1,
    0x03c845, 0x03c8b9, 0x03c92d, 0x03c9a1, 0x03ca15, 0x03ca89, 0x03cafd, 0x03cb71, 0x03cbe5,
    0x03c859, 0x03c8cd, 0x03c941, 0x03c9b5, 0x03ca29, 0x03ca9e, 0x123f12, 0x20af86, 0x2f1ffa,
    0x00046e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x001593, 0x23ae07, 0x322e7b, 0x40aeef, 0x4f2f63, 0x5dafd7, 0x6c2c4b,
    0x7aacbf, 0x092d33, 0x17ada7, 0x262e1b, 0x34ae8f, 0x432f03, 0x51af77, 0x602feb, 0x6eac5f,
    0x7d2cd3, 0x0bad47, 0x1a2dbb, 0x28ae2f, 0x372ea3, 0x45af17, 0x542f8b, 0x62afff, 0x712c73,
    0x7face7, 0x0e2d5b, 0x1cadcf, 0x2b2e43, 0x39aeb7, 0x482f2b, 0x56af9c, 0x56ac11, 0x56bc86,
    0x652cfb, 0x022d6c, 0x022de1, 0x023e56, 0x1f2ecb, 0x3c2f3c, 0x3c2fb1, 0x3c3c26, 0x592c9b,
    0x762d0c, 0x762d81, 0x763df6, 0x132e6b, 0x302edc, 0x302f51, 0x303fc6, 0x4d2c3b, 0x6a2cac,
    0x6a2d21, 0x6a3d96, 0x072e0b, 0x242e7c, 0x242ef1, 0x243f66, 0x412fdb, 0x5e2c4c, 0x5e2cc1,
    0x5e3d36, 0x7b2dab, 0x182e1c, 0x182e91, 0x183f05, 0x184b79, 0x184bec, 0x184863, 0x353cd5,
    0x354949, 0x3549bc, 0x354a31, 0x354aa7, 0x523f1b, 0x60bf8e, 0x1aac01, 0x1abc75, 0x1ac8e9,
    0x1ac95c, 0x1ac9d1, 0x1aca45, 0x1acab9, 0x1acb2c, 0x1acba3, 0x633c15, 0x634889, 0x6348fc,
    0x634971, 0x6349e7, 0x003e5b, 0x0ebece, 0x02af41, 0x02bfb5, 0x02c829,
];
// buf5: SyncFifoBuffered DEPTH=5, width 8
const BUF5: &[u32] = &[
    0x00041d, 0x001491, 0x03ad05, 0x03bd79, 0x03cded, 0x03da61, 0x03dad5, 0x03db49, 0x03dbbd,
    0x03d831, 0x03d8a5, 0x03d919, 0x03d98d, 0x03da01, 0x03da75, 0x03dae9, 0x03db5d, 0x03dbd1,
    0x03d845, 0x03d8b9, 0x03d92d, 0x03d9a1, 0x03da15, 0x03da89, 0x03dafd, 0x03db71, 0x03dbe5,
    0x03d859, 0x03d8cd, 0x03d941, 0x03d9b5, 0x03da29, 0x03da9e, 0x124f12, 0x20bf86, 0x2f2ffa,
    0x3d9c6e, 0x0004e2, 0x000556, 0x0005ca, 0x00063e, 0x0006b2, 0x000726, 0x00079a, 0x00040e,
    0x000482, 0x0004f6, 0x00056a, 0x0005de, 0x000652, 0x0006c6, 0x00073a, 0x0007ae, 0x000422,
    0x000496, 0x00050a, 0x00057e, 0x0005f2, 0x000666, 0x0006da, 0x00074e, 0x0007c2, 0x000436,
    0x0004aa, 0x00051f, 0x001593, 0x23ae07, 0x322e7b, 0x40aeef, 0x4f2f63, 0x5dafd7, 0x6c2c4b,
    0x7aacbf, 0x092d33, 0x17ada7, 0x262e1b, 0x34ae8f, 0x432f03, 0x51af77, 0x602feb, 0x6eac5f,
    0x7d2cd3, 0x0bad47, 0x1a2dbb, 0x28ae2f, 0x372ea3, 0x45af17, 0x542f8b, 0x62afff, 0x712c73,
    0x7face7, 0x0e2d5b, 0x1cadcf, 0x2b2e43, 0x39aeb7, 0x482f2b, 0x56af9f, 0x652c10, 0x652c85,
    0x653cfa, 0x73ad6f, 0x10ade0, 0x10ae55, 0x10beca, 0x2daf3f, 0x4aafb0, 0x4aac25, 0x4abc9a,
    0x67ad0f, 0x04ad80, 0x04adf5, 0x04be6a, 0x21aedf, 0x3eaf50, 0x3eafc5, 0x3ebc3a, 0x5bacaf,
    0x78ad20, 0x78ad95, 0x78be0a, 0x15ae7f, 0x32aef0, 0x32af65, 0x32bfda, 0x4fac4f, 0x6cacc0,
    0x6cad35, 0x6cbdaa, 0x09ae1d, 0x09be90, 0x09bf05, 0x09cf79, 0x09dbed, 0x09d860, 0x09d8d7,
    0x26cd49, 0x26d9bd, 0x26da30, 0x26daa5, 0x26db1b, 0x43cf8f, 0x60cc02, 0x6f3c75, 0x6f4ce9,
    0x6f595d, 0x6f59d0, 0x6f5a45, 0x6f5ab9, 0x6f5b2d, 0x6f5ba0, 0x6f5817, 0x294c89, 0x2958fd,
    0x295970, 0x2959e5, 0x295a5b, 0x71cecf, 0x0ecf42, 0x1d3fb5, 0x1d4c29,
];

fn replay<const DEPTH: usize>(vectors: &[u32], buffered: bool, seed: Option<u64>) {
    let mut sim = Sim::new();
    if let Some(s) = seed {
        sim.set_sched_seed(s);
    }
    // Both component types share the handle shape; build the one
    // under test and drive it through the same code path by
    // replaying inside each branch.
    macro_rules! drive {
        ($h:expr) => {
            for (cycle, &v) in vectors.iter().enumerate() {
                let w_en = v & 1 != 0;
                let r_en = v & 2 != 0;
                let w_data = Bits::<8>::from_u64(((v >> 2) & 0xff) as u64);
                let w_rdy = v & (1 << 10) != 0;
                let r_rdy = v & (1 << 11) != 0;
                let level = (v >> 12) & 0x7;
                let r_data = Bits::<8>::from_u64(((v >> 15) & 0xff) as u64);
                let obs = run_cycle(&mut sim, &$h, w_en, w_data, r_en);
                let ctx = format!("buffered={buffered} depth={DEPTH} cycle={cycle}");
                assert_eq!(obs.writable, w_rdy, "w_rdy {ctx}");
                assert_eq!(obs.readable, r_rdy, "r_rdy {ctx}");
                assert_eq!(obs.level, level, "level {ctx}");
                assert_eq!(
                    obs.peek,
                    if r_rdy { Some(r_data) } else { None },
                    "r_data {ctx}"
                );
                if w_en {
                    assert_eq!(obs.enq, Some(w_rdy), "write accept {ctx}");
                }
                if r_en {
                    assert_eq!(
                        obs.deq,
                        Some(if r_rdy { Some(r_data) } else { None }),
                        "read accept {ctx}"
                    );
                }
            }
        };
    }
    if buffered {
        let q: CompHandle<SyncFifoBufferedCL<Bits<8>, DEPTH>> =
            sim.add(SyncFifoBufferedCL::construct());
        let h = make_handles!(sim, &q, SyncFifoBufferedCL<Bits<8>, DEPTH>);
        sim.elaborate().expect("elaborate buffered");
        drive!(h);
    } else {
        let q: CompHandle<SyncFifoCL<Bits<8>, DEPTH>> = sim.add(SyncFifoCL::construct());
        let h = make_handles!(sim, &q, SyncFifoCL<Bits<8>, DEPTH>);
        sim.elaborate().expect("elaborate sync");
        drive!(h);
    }
}

#[test]
fn amaranth_verilog_replay() {
    replay::<1>(SYNC1, false, None);
    replay::<4>(SYNC4, false, None);
    replay::<5>(SYNC5, false, None);
    replay::<1>(BUF1, true, None);
    replay::<2>(BUF2, true, None);
    replay::<4>(BUF4, true, None);
    replay::<5>(BUF5, true, None);
}

#[test]
fn replay_sched_seed_invariant() {
    for seed in [Some(42), Some(7)] {
        replay::<4>(SYNC4, false, seed);
        replay::<4>(BUF4, true, seed);
    }
}

// ---- independent golden model ----

struct Golden {
    depth: usize,
    buffered: bool,
    inner: VecDeque<u64>,
    out: Option<u64>,
}

impl Golden {
    fn new(depth: usize, buffered: bool) -> Self {
        Golden {
            depth,
            buffered,
            inner: VecDeque::new(),
            out: None,
        }
    }
    fn cycle(&mut self, w_en: bool, w_data: u64, r_en: bool) -> Obs<u64> {
        let (writable, readable, level, head) = if self.buffered {
            let writable = if self.depth == 0 {
                false
            } else if self.depth == 1 {
                self.out.is_none()
            } else {
                self.inner.len() + 1 < self.depth
            };
            (
                writable,
                self.out.is_some(),
                (self.inner.len() + self.out.is_some() as usize) as u32,
                self.out,
            )
        } else {
            (
                self.inner.len() < self.depth,
                !self.inner.is_empty(),
                self.inner.len() as u32,
                self.inner.front().copied(),
            )
        };
        let enq = if w_en { Some(writable) } else { None };
        let deq = if r_en {
            Some(if readable { head } else { None })
        } else {
            None
        };
        let w_acc = w_en && writable;
        let r_acc = r_en && readable;
        if self.buffered {
            if self.depth == 1 {
                if r_acc {
                    self.out = None;
                }
                if w_acc {
                    self.out = Some(w_data);
                }
            } else if self.depth >= 2 {
                let do_inner = !self.inner.is_empty() && (self.out.is_none() || r_acc);
                if do_inner {
                    self.out = self.inner.pop_front();
                } else if r_acc {
                    self.out = None;
                }
                if w_acc {
                    self.inner.push_back(w_data);
                }
            }
        } else {
            if r_acc {
                self.inner.pop_front();
            }
            if w_acc {
                self.inner.push_back(w_data);
            }
        }
        Obs {
            writable,
            readable,
            level,
            peek: head,
            enq,
            deq,
        }
    }
}

fn golden_run<const DEPTH: usize>(buffered: bool, seed: u64, cycles: usize) {
    let mut sim = Sim::new();
    let mut golden = Golden::new(DEPTH, buffered);
    let mut state = seed;
    let mut next_data = 1u64;
    macro_rules! drive {
        ($h:expr) => {
            for cycle in 0..cycles {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let phase = (cycle / 64) % 5;
                let (w_en, r_en) = match phase {
                    0 => (true, false),
                    1 => (false, true),
                    2 => (true, true),
                    3 => (state & 1 != 0, state & 2 != 0),
                    _ => (state & 3 != 0, state & 0xc == 0),
                };
                let data = next_data;
                next_data += 1;
                let expected = golden.cycle(w_en, data, r_en);
                let obs = run_cycle(&mut sim, &$h, w_en, data, r_en);
                assert_eq!(
                    obs, expected,
                    "buffered={buffered} depth={DEPTH} cycle={cycle}"
                );
            }
        };
    }
    if buffered {
        let q: CompHandle<SyncFifoBufferedCL<u64, DEPTH>> =
            sim.add(SyncFifoBufferedCL::construct());
        let h = make_handles!(sim, &q, SyncFifoBufferedCL<u64, DEPTH>);
        sim.elaborate().expect("elaborate buffered");
        drive!(h);
    } else {
        let q: CompHandle<SyncFifoCL<u64, DEPTH>> = sim.add(SyncFifoCL::construct());
        let h = make_handles!(sim, &q, SyncFifoCL<u64, DEPTH>);
        sim.elaborate().expect("elaborate sync");
        drive!(h);
    }
}

#[test]
fn golden_model_randomized_all_depths() {
    for buffered in [false, true] {
        golden_run::<0>(buffered, 0x1111, 320);
        golden_run::<1>(buffered, 0x2222, 640);
        golden_run::<2>(buffered, 0x3333, 640);
        golden_run::<3>(buffered, 0x4444, 960);
        golden_run::<4>(buffered, 0x5555, 960);
        golden_run::<5>(buffered, 0x6666, 960);
        golden_run::<8>(buffered, 0x7777, 960);
    }
}

// ---- directed contract tests ----

#[test]
fn sync_no_same_cycle_refill_either_direction() {
    let mut sim = Sim::new();
    let q: CompHandle<SyncFifoCL<u64, 2>> = sim.add(SyncFifoCL::construct());
    let h = make_handles!(sim, &q, SyncFifoCL<u64, 2>);
    sim.elaborate().expect("elaborate");

    // Write to empty: accepted, but not readable this cycle.
    let o = run_cycle(&mut sim, &h, true, 10, true);
    assert_eq!(
        o,
        Obs {
            writable: true,
            readable: false,
            level: 0,
            peek: None,
            enq: Some(true),
            deq: Some(None)
        }
    );
    // Next cycle: FWFT head visible; fill to full.
    let o = run_cycle(&mut sim, &h, true, 20, false);
    assert_eq!(o.peek, Some(10));
    assert_eq!(o.level, 1);
    assert_eq!(o.enq, Some(true));
    // Full: pop does not refill writability this cycle.
    let o = run_cycle(&mut sim, &h, true, 30, true);
    assert_eq!(
        o,
        Obs {
            writable: false,
            readable: true,
            level: 2,
            peek: Some(10),
            enq: Some(false),
            deq: Some(Some(10))
        }
    );
    // Now writable again; simultaneous read+write keeps level.
    let o = run_cycle(&mut sim, &h, true, 30, true);
    assert_eq!(o.level, 1);
    assert_eq!(o.enq, Some(true));
    assert_eq!(o.deq, Some(Some(20)));
    let o = run_cycle(&mut sim, &h, false, 0, true);
    assert_eq!(o.level, 1);
    assert_eq!(o.deq, Some(Some(30)));
    let o = run_cycle(&mut sim, &h, false, 0, true);
    assert_eq!(o.level, 0);
    assert_eq!(o.deq, Some(None));
}

#[test]
fn buffered_two_cycle_latency_and_inner_full_anomaly() {
    let mut sim = Sim::new();
    let q: CompHandle<SyncFifoBufferedCL<u64, 2>> = sim.add(SyncFifoBufferedCL::construct());
    let h = make_handles!(sim, &q, SyncFifoBufferedCL<u64, 2>);
    sim.elaborate().expect("elaborate");

    // Cycle 0: write to empty accepted.
    let o = run_cycle(&mut sim, &h, true, 10, false);
    assert_eq!(o.enq, Some(true));
    assert_eq!(o.level, 0);
    // Cycle 1: inner FIFO (depth 1) holds the word, output register
    // still empty: not readable, and not writable even though
    // level (1) < DEPTH (2) — writability is inner occupancy only.
    let o = run_cycle(&mut sim, &h, true, 99, true);
    assert_eq!(
        o,
        Obs {
            writable: false,
            readable: false,
            level: 1,
            peek: None,
            enq: Some(false),
            deq: Some(None)
        }
    );
    // Cycle 2: readable (write-to-visible = 2 cycles), writable.
    // Simultaneous pop + write: inner was empty, so the output
    // register empties and the new word takes the inner slot.
    let o = run_cycle(&mut sim, &h, true, 20, true);
    assert_eq!(o.peek, Some(10));
    assert_eq!(o.level, 1);
    assert_eq!(o.enq, Some(true));
    assert_eq!(o.deq, Some(Some(10)));
    // Cycle 3: bubble — prefetching 20 into the output register.
    let o = run_cycle(&mut sim, &h, false, 0, false);
    assert_eq!(o.readable, false);
    assert_eq!(o.writable, false);
    assert_eq!(o.level, 1);
    // Cycle 4: 20 visible.
    let o = run_cycle(&mut sim, &h, false, 0, true);
    assert_eq!(o.deq, Some(Some(20)));
    assert_eq!(o.level, 1);
}

#[test]
fn buffered_sustained_throughput_no_bubble() {
    // Depth 4: prime the pipeline, then simultaneous enq+deq every
    // cycle must accept both every cycle, in order.
    let mut sim = Sim::new();
    let q: CompHandle<SyncFifoBufferedCL<u64, 4>> = sim.add(SyncFifoBufferedCL::construct());
    let h = make_handles!(sim, &q, SyncFifoBufferedCL<u64, 4>);
    sim.elaborate().expect("elaborate");
    for v in [1u64, 2, 3] {
        let o = run_cycle(&mut sim, &h, true, v, false);
        assert_eq!(o.enq, Some(true), "prime {v}");
    }
    // Output register now holds 1, inner holds [2, 3] (one more
    // write was still in flight through the prefetch cycle).
    let mut expect = 1u64;
    for v in 4u64..40 {
        let o = run_cycle(&mut sim, &h, true, v, true);
        assert_eq!(o.enq, Some(true), "enq {v}");
        assert_eq!(o.deq, Some(Some(expect)), "deq order at {v}");
        expect += 1;
    }
}

#[test]
fn buffered_depth1_single_register() {
    let mut sim = Sim::new();
    let q: CompHandle<SyncFifoBufferedCL<u64, 1>> = sim.add(SyncFifoBufferedCL::construct());
    let h = make_handles!(sim, &q, SyncFifoBufferedCL<u64, 1>);
    sim.elaborate().expect("elaborate");
    // Push every other cycle at best (upstream special case).
    let o = run_cycle(&mut sim, &h, true, 7, false);
    assert_eq!(o.enq, Some(true));
    let o = run_cycle(&mut sim, &h, true, 8, true);
    assert_eq!(o.writable, false);
    assert_eq!(o.enq, Some(false));
    assert_eq!(o.deq, Some(Some(7)));
    assert_eq!(o.level, 1);
    let o = run_cycle(&mut sim, &h, true, 8, false);
    assert_eq!(o.writable, true);
    assert_eq!(o.readable, false);
    assert_eq!(o.enq, Some(true));
    let o = run_cycle(&mut sim, &h, false, 0, true);
    assert_eq!(o.deq, Some(Some(8)));
}

#[test]
fn depth_zero_never_ready() {
    macro_rules! check {
        ($ty:ty) => {{
            let mut sim = Sim::new();
            let q: CompHandle<$ty> = sim.add(<$ty>::construct());
            let h = make_handles!(sim, &q, $ty);
            sim.elaborate().expect("elaborate depth 0");
            for _ in 0..4 {
                let o = run_cycle(&mut sim, &h, true, 5u64, true);
                assert_eq!(
                    o,
                    Obs {
                        writable: false,
                        readable: false,
                        level: 0,
                        peek: None,
                        enq: Some(false),
                        deq: Some(None)
                    }
                );
            }
        }};
    }
    check!(SyncFifoCL<u64, 0>);
    check!(SyncFifoBufferedCL<u64, 0>);
}

#[test]
fn reset_restores_empty_and_reruns() {
    macro_rules! check {
        ($ty:ty) => {{
            let mut sim = Sim::new();
            let q: CompHandle<$ty> = sim.add(<$ty>::construct());
            let h = make_handles!(sim, &q, $ty);
            sim.elaborate().expect("elaborate");
            for v in [1u64, 2, 3] {
                run_cycle(&mut sim, &h, true, v, false);
            }
            sim.tick_reset();
            let o = run_cycle(&mut sim, &h, true, 9, true);
            assert_eq!(o.level, 0);
            assert_eq!(o.readable, false);
            assert_eq!(o.enq, Some(true));
            assert_eq!(o.deq, Some(None));
        }};
    }
    check!(SyncFifoCL<u64, 4>);
    check!(SyncFifoBufferedCL<u64, 4>);
}
