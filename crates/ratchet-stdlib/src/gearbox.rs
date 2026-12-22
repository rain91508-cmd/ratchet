//! Width conversion: LiteX `stream.Gearbox`,
//! `stream.Pack`, and `stream.Converter`'s up-converter
//! (`_UpConverter`), translated to Ratchet CL.
//!
//! # Attribution and licensing (file level; not blanket MIT)
//!
//! Translated from LiteX `litex/soc/interconnect/stream.py`
//! (`Gearbox`, `Pack`, `_UpConverter`, `Converter`),
//! revision `0795032fce382837c6c8b27ab08e0ea2bf26ecea`.
//! Copyright (c) 2015 Sebastien Bourdeauducq, 2015-2020
//! Florent Kermarrec, 2018 Tim 'mithro' Ansell; LiteX
//! copyright Enjoy-Digital & LiteX developers.
//! SPDX-License-Identifier: BSD-2-Clause; this translation
//! retains that notice and is redistributed under
//! BSD-2-Clause. No MIT grant is claimed for it.
//!
//! # `GearboxCL<I_DW, O_DW, LCM, MSB_FIRST>` — E-class
//!
//! Arbitrary-ratio gearbox over an `LCM`-bit shift
//! register, where `LCM` is upstream's `io_lcm`:
//! `lcm(I_DW, O_DW)`, doubled if `io_lcm / I_DW < 2`, then
//! doubled again if (the possibly doubled) `io_lcm / O_DW
//! < 2`. It is an explicit const generic because
//! `Bits<LCM>` state cannot spell the computed width on
//! stable Rust; [`gearbox_lcm`] computes the required
//! value and `construct` asserts equality. `MSB_FIRST`
//! is upstream `msb_first` (default true upstream; here
//! explicit): when false, input and output words are
//! bit-reversed at the ports.
//!
//! Contract, exactly upstream: `sink.ready = level <
//! LCM - I_DW` (registered level only — a same-cycle pop
//! does not refill ready, and a beat that would exactly
//! fill the register is not accepted), `source.valid =
//! level >= O_DW`, `level` moves by `+I_DW` / `-O_DW` /
//! `I_DW - O_DW` on push / pop / both in one cycle.
//! Input beats land in successive `I_DW` slices from the
//! top of the shift register (`i_count` modulo
//! `LCM / I_DW`), output beats are read from successive
//! `O_DW` slices from the top (`o_count` modulo
//! `LCM / O_DW`); the register is a circular bit buffer,
//! so bit order is preserved end to end (with the
//! `MSB_FIRST = false` port reversals). Endpoint
//! `first`/`last` are not connected upstream
//! (`source.first`/`last` are undriven, sink framing is
//! ignored), so beats here are bare `Bits<I_DW>` /
//! `Bits<O_DW>` words with `enq`/`deq`/`peek` mapping
//! `valid`/`ready` as in [`crate::elastic`], plus a
//! `level()` query (upstream internal `level` signal).
//! E-class: ready/valid/data cycle-exact, ready included
//! in replay. `LCM <= 512` by the `Bits` width cap.
//!
//! # `PackCL<T, P, N, REVERSE>` — E-class
//!
//! Packs `N` input beats into one output beat whose
//! payload is `[Option<T>; N]` (upstream payload layout
//! `chunk0..chunkN-1`, each a copy of the input payload
//! layout; `REVERSE` is upstream `reverse`, filling
//! chunk `N-1` first). Accumulation ends early on a
//! `last` input beat. `source.valid` is the registered
//! `strobe_all`; `sink.ready = !strobe_all |
//! source.ready` (combinational refill, carried by the
//! consumer-before-producer schedule edge, as
//! `PipeValidCL`). Output `first`/`last` are the OR of
//! the accumulated beats' flags, reset by a transfer to
//! the refill beat's flags (or 0 when no refill beat is
//! accepted in the transfer cycle; upstream copies the
//! sink `first`/`last` *signals* in that cycle, so this
//! matches under the usual idle-`first`/`last`-low
//! driving, and is the one masked-signal assumption).
//! The param is re-sampled on every accepted input beat,
//! so the output param is the last accumulated beat's
//! param. Chunks not written since reset are `None`
//! (upstream: reset-less stale/x data, masked); chunks
//! written by an earlier packet retain their stale value
//! on an early-`last` packet, exactly as upstream. There
//! is no token count upstream, so chunk validity beyond
//! the accumulated beats is the consumer's framing
//! knowledge. `N = 1` is a 1-deep elastic register.
//! E-class under the idle-flag assumption above.
//!
//! # `UpConverterCL<FROM, TO, RATIO, REVERSE>` — E-class
//!
//! `stream.Converter(FROM, TO, reverse)` for `TO > FROM`
//! with `TO = FROM * RATIO`, `RATIO >= 2`, and
//! `report_valid_token_count = true`: packs `RATIO`
//! `Bits<FROM>` beats into one `Bits<TO>` beat (chunk
//! `i` at bits `[i*FROM, (i+1)*FROM)`, or reversed chunk
//! order with `REVERSE`), ending early on `last`. The
//! output beat is `PacketBeat<Bits<TO>, u32>` with the
//! upstream `valid_token_count` payload field carried in
//! the `param` slot: the number of input beats in this
//! output word (slices at or beyond it are stale/zero,
//! masked by the count). Control, `first`/`last`, and
//! refill ready are as `PackCL`. The identity converter
//! (`FROM == TO`, latency 0) is a wire — bind directly;
//! the down-converter / `Unpack` direction is not
//! translated here (deferred; it is combinational-output
//! like the dispatcher and wants its own P-class
//! treatment). E-class under the same idle-flag
//! assumption as `PackCL`.
//!
//! Reset is construction defaults / `Sim::tick_reset`:
//! level/counts 0, no strobe, shift register zero
//! (upstream reset-less; masked by `level` until written).
//!
//! # Equivalence judge
//!
//! Stimulus replay against the originals, embedded as
//! fixtures in `tests/gearbox.rs`: LiteX Verilog generated
//! by Migen `migen.fhdl.verilog.convert()` at the pinned
//! revision — Gearbox (8->12 msb-first, 12->8 lsb-first,
//! 10->2 lsb-first, 3->5 msb-first), Pack `n = 3` both
//! chunk orders (payload `data[7:0]`, param `tag[3:0]`),
//! Converter 8->24 both chunk orders with token count —
//! simulated with Icarus Verilog under valid-hold stimulus
//! with directed + seeded-random ready patterns, sampled
//! before each clock edge after reset. Replay compares
//! ready/valid/data/framing cycle by cycle (stale Pack
//! chunks and UpConverter slices beyond the token count
//! masked, as documented above). Directed tests plus
//! randomized tests against independent golden models in
//! the test file cover further ratios and packet shapes.
//! Results are recorded in `tests/gearbox.rs`.
//!
//! Formal sequential equivalence (yosys `equiv_induct`
//! of ratchet-sv-emitted SV against the LiteX Verilog)
//! was attempted for these E-class blocks and is blocked
//! in the base emitter: `GearboxCL` / `UpConverterCL`
//! emission fails on `Bits<LCM>` / `Bits<TO>`
//! const-generic widths (unknown type), and `PackCL`
//! emission on a named type-inference limit for the
//! chunk array. Replay is therefore the judge here;
//! formal equivalence is a follow-up once the emitter
//! covers those shapes.

use crate::packet::PacketBeat;
use ratchet::{cl_component, cl_impl, Bits, Pending, Poison, TraceValue};

/// Upstream `io_lcm` for `GearboxCL<I_DW, O_DW, LCM, _>`:
/// `lcm(i_dw, o_dw)`, doubled if the input ratio is < 2,
/// then doubled if the output ratio is < 2.
pub const fn gearbox_lcm(i_dw: usize, o_dw: usize) -> usize {
    let mut a = i_dw;
    let mut b = o_dw;
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    let mut io_lcm = (i_dw * o_dw) / a;
    if io_lcm / i_dw < 2 {
        io_lcm *= 2;
    }
    if io_lcm / o_dw < 2 {
        io_lcm *= 2;
    }
    io_lcm
}

// ============================ Gearbox ============================

/// LiteX `stream.Gearbox`. E-class. See the module
/// documentation; `LCM` must equal
/// `gearbox_lcm(I_DW, O_DW)`.
#[cl_component(synth)]
pub struct GearboxCL<const I_DW: usize, const O_DW: usize, const LCM: usize, const MSB_FIRST: bool>
{
    /// Circular shift register (upstream `shift_register`).
    #[state(default = Bits::<LCM>::ZERO)]
    pub shift_register: Bits<LCM>,
    /// Buffered bit count (upstream `level`).
    #[state(default = 0)]
    pub level_state: u32,
    #[state(default = 0)]
    pub i_count: u32,
    #[state(default = 0)]
    pub o_count: u32,
    #[pending(vis = pipe)]
    pub in_req: Pending<Bits<I_DW>>,
    #[pending(vis = bypass)]
    pub taken: Pending<()>,
}

impl<const I_DW: usize, const O_DW: usize, const LCM: usize, const MSB_FIRST: bool>
    GearboxCL<I_DW, O_DW, LCM, MSB_FIRST>
{
    pub fn construct() -> Self {
        assert!(I_DW >= 1 && O_DW >= 1, "GearboxCL widths must be >= 1");
        assert!(
            LCM == gearbox_lcm(I_DW, O_DW),
            "GearboxCL LCM must equal gearbox_lcm(I_DW, O_DW)"
        );
        Self::cl_new()
    }
}

#[cl_impl]
impl<const I_DW: usize, const O_DW: usize, const LCM: usize, const MSB_FIRST: bool>
    GearboxCL<I_DW, O_DW, LCM, MSB_FIRST>
{
    /// `sink.ready = level < LCM - I_DW`, registered level
    /// only (no same-cycle pop refill).
    #[callee(rdy = self.level_state < (LCM - I_DW) as u32, vis = pipe)]
    pub fn enq(&mut self, msg: Bits<I_DW>) {
        self.in_req.set(msg);
    }

    /// Claim the head output word (`source.valid =
    /// level >= O_DW`).
    #[callee(rdy = self.level_state >= O_DW as u32 && !self.taken.valid())]
    pub fn deq(&mut self) -> Bits<O_DW> {
        let base = LCM - O_DW * (self.o_count as usize + 1);
        let mut out = Bits::<O_DW>::ZERO;
        let mut j = 0usize;
        while j < O_DW {
            let bit = self.shift_register.get(base + j);
            if MSB_FIRST {
                out.set(j, bit);
            } else {
                out.set(O_DW - 1 - j, bit);
            }
            j += 1;
        }
        self.taken.set(());
        out
    }

    /// Head output word, no claim. Still returns the word
    /// in a cycle where `deq` claims it.
    #[callee(rdy = self.level_state >= O_DW as u32)]
    pub fn peek(&self) -> Bits<O_DW> {
        let base = LCM - O_DW * (self.o_count as usize + 1);
        let mut out = Bits::<O_DW>::ZERO;
        let mut j = 0usize;
        while j < O_DW {
            let bit = self.shift_register.get(base + j);
            if MSB_FIRST {
                out.set(j, bit);
            } else {
                out.set(O_DW - 1 - j, bit);
            }
            j += 1;
        }
        out
    }

    /// Buffered bit count (upstream `level`).
    #[callee]
    pub fn level(&self) -> u32 {
        self.level_state
    }

    #[commit]
    pub fn up_state(&mut self) {
        // Pop and push in the same cycle both apply; level
        // arithmetic nets out (upstream three-case update).
        if self.taken.valid() {
            self.taken.consume();
            self.o_count = if self.o_count + 1 == (LCM / O_DW) as u32 {
                0
            } else {
                self.o_count + 1
            };
            self.level_state -= O_DW as u32;
        }
        if self.in_req.valid() {
            let beat = self.in_req.consume();
            let base = LCM - I_DW * (self.i_count as usize + 1);
            let mut j = 0usize;
            while j < I_DW {
                let bit = if MSB_FIRST {
                    beat.get(j)
                } else {
                    beat.get(I_DW - 1 - j)
                };
                self.shift_register.set(base + j, bit);
                j += 1;
            }
            self.i_count = if self.i_count + 1 == (LCM / I_DW) as u32 {
                0
            } else {
                self.i_count + 1
            };
            self.level_state += I_DW as u32;
        }
    }
}

// ============================ Pack ============================

/// LiteX `stream.Pack`. E-class (idle `first`/`last`
/// assumption in the module docs). Output payload is
/// `[Option<T>; N]`, `None` for never-written chunks.
#[cl_component(synth)]
pub struct PackCL<
    T: Copy + TraceValue + 'static,
    P: Copy + TraceValue + 'static,
    const N: usize,
    const REVERSE: bool,
> {
    #[state(default = [None; N])]
    pub chunks: [Option<T>; N],
    #[state(default = 0)]
    pub demux: u32,
    /// Registered output valid (upstream `strobe_all`).
    #[state(default = false)]
    pub strobe: bool,
    #[state(default = false)]
    pub first_state: bool,
    #[state(default = false)]
    pub last_state: bool,
    #[state(uninit)]
    pub param_state: Poison<P>,
    #[pending(vis = pipe)]
    pub in_req: Pending<PacketBeat<T, P>>,
    #[pending(vis = bypass)]
    pub taken: Pending<()>,
}

impl<
        T: Copy + TraceValue + 'static,
        P: Copy + TraceValue + 'static,
        const N: usize,
        const REVERSE: bool,
    > PackCL<T, P, N, REVERSE>
{
    pub fn construct() -> Self {
        assert!(N >= 1, "PackCL requires N >= 1");
        Self::cl_new()
    }
}

#[cl_impl]
impl<
        T: Copy + TraceValue + 'static,
        P: Copy + TraceValue + 'static,
        const N: usize,
        const REVERSE: bool,
    > PackCL<T, P, N, REVERSE>
{
    /// `sink.ready = !strobe_all | source.ready`
    /// (combinational refill via the transfer claim).
    #[callee(rdy = !self.strobe || self.taken.valid(), vis = pipe)]
    pub fn enq(&mut self, msg: PacketBeat<T, P>) {
        self.in_req.set(msg);
    }

    #[callee(rdy = self.strobe && !self.taken.valid())]
    pub fn deq(&mut self) -> PacketBeat<[Option<T>; N], P> {
        let beat = PacketBeat {
            first: self.first_state,
            last: self.last_state,
            payload: self.chunks,
            param: self.param_state.get(),
        };
        self.taken.set(());
        beat
    }

    /// Output head beat, no claim.
    #[callee(rdy = self.strobe)]
    pub fn peek(&self) -> PacketBeat<[Option<T>; N], P> {
        PacketBeat {
            first: self.first_state,
            last: self.last_state,
            payload: self.chunks,
            param: self.param_state.get(),
        }
    }

    #[commit]
    pub fn up_state(&mut self) {
        let transfer = self.taken.valid();
        if transfer {
            self.taken.consume();
        }
        let mut load = false;
        let mut beat_first = false;
        let mut beat_last = false;
        if self.in_req.valid() {
            let beat = self.in_req.consume();
            load = true;
            beat_first = beat.first;
            beat_last = beat.last;
            let idx = if REVERSE {
                N - 1 - self.demux as usize
            } else {
                self.demux as usize
            };
            self.chunks[idx] = Some(beat.payload);
            self.param_state.set(beat.param);
            if self.demux as usize == N - 1 || beat.last {
                self.demux = 0;
                self.strobe = true;
            } else {
                self.demux += 1;
                if transfer {
                    self.strobe = false;
                }
            }
        } else if transfer {
            self.strobe = false;
        }
        // first/last: transfer resets to the refill beat's
        // flags (0 if none, idle-low assumption); otherwise
        // accumulation ORs each loaded beat's flags.
        if transfer {
            self.first_state = load && beat_first;
            self.last_state = load && beat_last;
        } else if load {
            self.first_state = self.first_state || beat_first;
            self.last_state = self.last_state || beat_last;
        }
    }
}

// ============================ UpConverter ============================

/// LiteX `stream.Converter` up direction
/// (`_UpConverter`, `report_valid_token_count = true`).
/// E-class (idle `first`/`last` assumption in the module
/// docs). Output `param` is `valid_token_count`.
#[cl_component(synth)]
pub struct UpConverterCL<
    const FROM: usize,
    const TO: usize,
    const RATIO: usize,
    const REVERSE: bool,
> {
    #[state(default = Bits::<TO>::ZERO)]
    pub data_state: Bits<TO>,
    #[state(default = 0)]
    pub demux: u32,
    #[state(default = false)]
    pub strobe: bool,
    #[state(default = false)]
    pub first_state: bool,
    #[state(default = false)]
    pub last_state: bool,
    /// Upstream `valid_token_count` register.
    #[state(default = 0)]
    pub token_count: u32,
    #[pending(vis = pipe)]
    pub in_req: Pending<PacketBeat<Bits<FROM>>>,
    #[pending(vis = bypass)]
    pub taken: Pending<()>,
}

impl<const FROM: usize, const TO: usize, const RATIO: usize, const REVERSE: bool>
    UpConverterCL<FROM, TO, RATIO, REVERSE>
{
    pub fn construct() -> Self {
        assert!(FROM >= 1, "UpConverterCL FROM must be >= 1");
        assert!(
            RATIO >= 2,
            "UpConverterCL requires RATIO >= 2; ratio 1 is a wire, bind directly"
        );
        assert!(
            TO == FROM * RATIO,
            "UpConverterCL requires TO == FROM * RATIO"
        );
        Self::cl_new()
    }
}

#[cl_impl]
impl<const FROM: usize, const TO: usize, const RATIO: usize, const REVERSE: bool>
    UpConverterCL<FROM, TO, RATIO, REVERSE>
{
    /// `sink.ready = !strobe_all | source.ready`
    /// (combinational refill via the transfer claim).
    #[callee(rdy = !self.strobe || self.taken.valid(), vis = pipe)]
    pub fn enq(&mut self, msg: PacketBeat<Bits<FROM>>) {
        self.in_req.set(msg);
    }

    #[callee(rdy = self.strobe && !self.taken.valid())]
    pub fn deq(&mut self) -> PacketBeat<Bits<TO>, u32> {
        let beat = PacketBeat {
            first: self.first_state,
            last: self.last_state,
            payload: self.data_state,
            param: self.token_count,
        };
        self.taken.set(());
        beat
    }

    /// Output head beat, no claim.
    #[callee(rdy = self.strobe)]
    pub fn peek(&self) -> PacketBeat<Bits<TO>, u32> {
        PacketBeat {
            first: self.first_state,
            last: self.last_state,
            payload: self.data_state,
            param: self.token_count,
        }
    }

    #[commit]
    pub fn up_state(&mut self) {
        let transfer = self.taken.valid();
        if transfer {
            self.taken.consume();
        }
        let mut load = false;
        let mut beat_first = false;
        let mut beat_last = false;
        if self.in_req.valid() {
            let beat = self.in_req.consume();
            load = true;
            beat_first = beat.first;
            beat_last = beat.last;
            let chunk = if REVERSE {
                RATIO - 1 - self.demux as usize
            } else {
                self.demux as usize
            };
            let base = chunk * FROM;
            let mut j = 0usize;
            while j < FROM {
                let bit = beat.payload.get(j);
                self.data_state.set(base + j, bit);
                j += 1;
            }
            self.token_count = self.demux + 1;
            if self.demux as usize == RATIO - 1 || beat.last {
                self.demux = 0;
                self.strobe = true;
            } else {
                self.demux += 1;
                if transfer {
                    self.strobe = false;
                }
            }
        } else if transfer {
            self.strobe = false;
        }
        if transfer {
            self.first_state = load && beat_first;
            self.last_state = load && beat_last;
        } else if load {
            self.first_state = self.first_state || beat_first;
            self.last_state = self.last_state || beat_last;
        }
    }
}
