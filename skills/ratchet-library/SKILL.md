---
name: ratchet-library
description: Choose reusable components and pure helpers from ratchet_stdlib — queues/FIFOs, elastic stream fork/join, packet/header transforms, gearbox, counters, LFSR, replacement/CAM, CRC/ECC, bit-manipulation, saturating, AES/SHA-2 rounds and iterative cores, RISC-V M/FP arithmetic, RAM/ROM/ECC/banked memory, DSP (CORDIC/FIR), Keccak/cSHAKE/KMAC, systolic tiles, and const-mult/div. Use when a Ratchet model needs a standard block instead of hand-rolling one, or when checking a library block contract, ready class, or license.
---

# Ratchet Library Selection

`ratchet_stdlib` blocks are synth-marked (except test helpers). Each family documents its
actual validation judge—formal proof, stimulus replay, independent golden model, KAT, or
CL-versus-emitted-SystemVerilog—in `docs/library/<family>.md`. These checks do not imply
equivalence to an upstream implementation unless that comparison is explicitly recorded.
Read the family doc before instantiating: contracts differ in latency, ready waveform, and
quirks that the type signature does not show. Language rules live in the
`ratchet-cl-modeling` skill; this skill only chooses blocks.

## Ready class E vs P — check before composing

- **E-class**: ready derives from registered state. Cycle-exact against the original,
  ready included. Compose freely; backpressure timing matches the source design.
- **P-class**: original ready is combinational through the block. Ratchet captures the
  beat in a pending/skid slot, so slot acceptance can be a cycle earlier than the
  original ready waveform; grant/data/valid remain cycle-exact, ready is masked in
  equivalence. Selection consequence: if a producer depends on ready deasserting in
  the transfer cycle, or on ready propagating combinationally through several stages
  in one cycle, a P-class block changes that timing — add a skid/elastic stage or
  pick the E-class alternative. Never claim cycle-exact ready for a P-class block.

## Queues, FIFOs, elastic stages

| Need | Choose | Contract |
|---|---|---|
| 0-cycle empty hand-off | `BypassQueueCL<T,N>` | enq→deq same cycle when empty; refill bubble after bypass deq |
| Registered boundary | `PipeQueueCL<T,N>` | enq→deq 1 cycle |
| Max throughput small depth | `NormalQueueCL<T,N>` | full queue accepts when pop pending same cycle |
| Fixed latency D, pull | `DelayPipeDeqCL<T,D>` / `DelayPipeDeq0CL` | exactly D / 0 cycles |
| Fixed latency D, push | `DelayPipeSendCL<T,D>` / `DelayPipeSend0CL` | forwards via `send` caller |
| Skid, registered ready, cap 2 | `elastic::SpillRegisterCL` | latency 1, no refill on drain (E) |
| Skid, refill ready, cap 1 | `elastic::StreamRegisterCL` / `PipeValidCL` | latency 1, combinational refill |
| 0-cycle empty skid | `elastic::FallThroughRegisterCL` / `PipeReadyCL` | bypass when empty (E) |
| Both valid+ready pipelined | `elastic::BufferValidReadyCL` | cap 2 composition |
| Exact FIFO ready semantics, level queries | `sync_fifo::SyncFifoCL` (FWFT) / `SyncFifoBufferedCL` | no same-cycle refill; `level/writable/readable` |
| Flagship FIFO, flush/usage | `fifo_flagship::CcFifoCL` / `CcFifoFallThroughCL` (+ stream forms) | no push-when-full even with pop (E) |
| Byte-enable/secure FIFO | `fifo_flagship::PrimFifoSyncCL` | PASS/OUTPUT_ZERO/SECURE params; Depth0 wire is P-class passthrough |
| Multi-consumer stream fork | `elastic::StreamForkCL<N>` | one item is retired after every output accepts it |
| Static stream rendezvous | `elastic::StreamJoinCL<N>` | combines one item from each input; dynamic join is not included |

Queues have no flush — tag and drop at consumer. Capacity counts stored entries; the
push slot is extra buffering. Details: `docs/library/core.md`, `elastic.md`,
`sync_fifo.md`, `fifo_flagship.md`.

## Arbitration, packet, width conversion

| Need | Choose | Contract |
|---|---|---|
| Simple fixed/RR, same-cycle forward | `ArbiterCL<T,N>` + `ArbPolicy` | authored; selected requester holds until downstream accepts |
| Translated fixed/RR grant semantics | `arbiters::{ChiselArbiter,ChiselRrArbiter,PrimArbiterFixed,CcStreamArbiter}CL` | P-class masked ready |
| Locked bursts | `arbiters::ChiselLocking{,Rr}ArbiterCL`, `ChiselLockUntilReleaseRrArbiterCL` | `LockBeat`/`ReleaseBeat` per-beat attributes |
| Packet mux/demux | `packet::{PacketArbiter,PacketDispatcher}CL` | packet-locked, P-class; invalid sel sinks |
| Packet FIFO | `packet::PacketFifoCL` | E-class; readable after last beat; payload depth 0 is degenerate never-ready (upstream wire gated by param FIFO), not passthrough |
| Header insertion/removal | `packet::{PacketizerCL,DepacketizerCL}` | LiteX byte-oriented headers, keep/byte-enable and truncation contract |
| Arbitrary-ratio gearbox | `gearbox::GearboxCL<I,O,LCM,MSB>` | E-class, `level()` query |
| Pack / up-convert | `gearbox::{Pack,UpConverter}CL` | token count, early-last |
| Unpack / down-convert | `gearbox::{Unpack,DownConverter}CL` | P-class slot, slice 0 in enq cycle; down param = final-slice token |

Details: `docs/library/arbiters.md`, `packet.md`, `gearbox.md`.

## State helpers: counters, LFSR, replacement, CRC/ECC

| Need | Choose |
|---|---|
| clr/load/en counter, overflow flag | `counters::{Counter,DeltaCounter}CL<W,STICKY>` |
| Wrap-at-N counter | `counters::WrapCounterCL<N>` |
| Programmable trip/last counter | `counters::TripCounterCL` — exact-count stop/last behavior; see family contract |
| LFSR widths 3..=168 | `lfsr::PrimLfsrCL` Galois/Fibonacci, seed/entropy/reseed, perm + NonLinearOut PRINCE SBox layer (pow2 W>=16) |
| Cache replacement per set | `replacement::pure::{plru,lru}_{way,next}` embed; `PseudoLruCL`/`TrueLruCL` single-set; `SeqPlruCL` sync-read per-set (1-cycle access, stale same-set hazard preserved); `SetAssocLruCL<SETS,WAYS,PLRU,LANES>` reg-vec per-set, comb `way(set)`, lane fold |
| Tag-matched reorder storage | `replacement::ReorderQueueCamCL` (no-match deq frees slot 0 — upstream quirk) |
| CRC processor | `crc_ecc::CrcProcessorCL` + catalog aliases, 1 word/cycle |
| SECDED | `crc_ecc::pure::{ecc_encode,ecc_decode}` combinational |

Details: `docs/library/counters.md`, `lfsr.md`, `replacement.md`, `crc_ecc.md`.

## Combinational helpers (pure, call via `pure::` in checked bodies)

| Need | Choose |
|---|---|
| popcount, priority encode, one-hot mux | `helpers::pure::{pop_count,priority_encoder,mux1h,oh_to_uint,uint_to_oh,...}` — zero-hot encoder returns N-1, use safe variant |
| Zbb/Zbkb/Zbc/Zbs | `bitmanip::pure::{clz,ctz,cpop,rol,ror,orc_b,rev8,clmul*,bclr/bext/binv/bset(+i),...}` shift/index modulo N |
| Saturating / rounding / Q-format | `saturating::pure::{sat_add_*,clamp_*,round_shift_rne_*,q_resize_rne_*}` |
| AES / SHA-2 rounds | `crypto_rounds::pure::{aes64*,sha256_*,sha512_*}` no round-key XOR in aes64 forms |

Details: `docs/library/helpers.md`, `bitmanip.md`, `saturating.md`, `crypto_rounds.md`.

## Iterative cryptographic cores

| Need | Choose | Contract |
|---|---|---|
| AES block encrypt/decrypt | `crypto_cores::AesCoreCL` | AES-128/256; complete key initialization first; same-cycle `init_key` wins and `start` is backpressured |
| SHA-224/256 compression | `crypto_cores::Sha256CoreCL` | padded 512-bit blocks and explicit chaining; no byte-stream/padding wrapper |

These clocked cores are separate from the combinational round helpers. See
`docs/library/crypto_cores.md` for sequencing and validation scope.

## RISC-V arithmetic

| Need | Choose | Contract |
|---|---|---|
| MUL/MULH[SU/U]/MULW/CLMUL | `m_unit::MultiplierCL<XLEN,IDW>` | latency 1, throughput 1, E-class |
| DIV/REM (+W) | `m_unit::SerDivCL<WIDTH,IDW>` | latency 1 early-out else `div_shift+2` (`serdiv_latency` exact), P-class ready, flush/take_result contract |
| FCLASS/FSGNJ/FMIN/FMAX/FCMP/FMV/FCVT | `fp_foundation::pure::{f16,f32,f64}_*`, `fcvt_*` | combinational, Bits boundary, canonical NaN |
| FADD/FSUB/FMUL/FMA | `fp_addmul::pure::{f16,f32,f64}_{add,sub,mul,fmadd,...}` | fused single rounding, all rm; stage with pending slots |
| FDIV/FSQRT | `fp_divsqrt::{FpDivSqrt32CL,FpDivSqrt64CL}` | latency 28/57, specials 2, P-class ready |

Details: `docs/library/m_unit.md`, `fp_foundation.md`, `fp_addmul.md`, `fp_divsqrt.md`.

## Arithmetic building blocks

| Need | Use | Contract |
|---|---|---|
| Multi-operand sum / compressor tree | `csa_prefix::pure::{compress_3_2,compress_4_2,csa_reduce_wallace,csa_reduce_dadda,multi_operand_add_*}` | exact redundant pair or CPA sum; carry unshifted |
| Fast adder network | `csa_prefix::pure::prefix_add_{kogge_stone,brent_kung,han_carlson,sklansky}` | any N 1..=512, `(sum, cout)` |
| Booth multiplier / mulh | `booth::pure::{booth4_mul*,trunc_mulh*}` or `booth::BoothMulCL` | pure comb, or latency 1 throughput 1; approx trunc bound documented |
| Chunked / digit-serial multiply | `chunked_mul::pure::mul_chunked*` or `chunked_mul::DigitSerialMulCL` | exact trunc slice; component latency `ceil(partials/CPC)` |
| Execute ALU / AMO datapath | `rocket_alu::pure::{alu,amoalu,load_gen,store_gen}` | rocket fn encoding, dw64 word forms, config switches as inputs |
| Rotate/vector, sin/cos, magnitude/angle | `cordic::pure::{cordic_rotate_compensated,cordic_sincos,cordic_vector}` or `cordic::{CordicIterCL,CordicPipeCL}` | Q2.30 angle, gain-compensated, range 1.7433 rad, error <2^-18 @20 iters; iter latency ITERS, pipe throughput 1 |
| FIR filter | `fir::pure::{fir_dot,fir_round_sat}` or `fir::{FirSeqCL,FirParallelCL}` | exact i64 acc (bound asserted), round-half-away+saturate; seq latency/II K, parallel latency 1 throughput 1 |
| Keccak / SHA3 / SHAKE | `keccak::pure::{keccak_round,keccak_f1600}`, `keccak::{sha3_256,shake128,KeccakF1600CL}` | [u64;25] lanes; component latency 24, throughput 1/24 |
| cSHAKE / KMAC | `cshake_kmac::{cshake128,cshake256,kmac128,kmac256,kmacxof128,kmacxof256}`; `Sp800185EncodeCL` | SP 800-185 byte-oriented wrappers; fixed-width encoder synth block |
| Multiply/divide by constant | `const_arith::pure::{const_mul_csd,div_const_u32,div_const_u64,div_const_s32,div_const_s64}` | CSD shift-add network; magic-number division, params exposed, D=0 asserts |
| Low-precision FP16/BF16/E5M2/E4M3 | `lowprec_fp::pure::*` | explicit OCP/FNUZ naming, OVF/SAT converts, widening FMA, stochastic rounding rbits caller-supplied |
| Int/FP dot product | `dotprod::pure::{dot4_*,dot2_*,e4m3_dot*}` | acc wrap default, sat explicit; FP dot fused single rounding |
| Systolic matmul tile | `systolic::{SystolicWsCL,SystolicOsCL}` | signed-int8 WS and OS tiles; valid-only lock-step, no backpressure |
| GF / AES S-box / GHASH | `gf::pure::*` | poly explicit, GHASH reflected convention |
| NTT (Kyber/Dilithium) | `ntt::pure::*` | moduli not interchangeable, Montgomery forms pinned |
| Reed-Solomon | `rs::pure::*` | erasure != error, two parity constructions |
| BCD / complex Q | `bcd_complex::pure::*` | validity flags; complex single RNE + saturate |
| Posit / quire | `posit::pure::*`, `posit::QuireAccCL` | pattern RNE, NaR only special, quire exact |

Details: `docs/library/csa_prefix.md`, `booth.md`, `chunked_mul.md`, `rocket_alu.md`, `cordic.md`, `fir.md`, `keccak.md`, `cshake_kmac.md`, `const_arith.md`, `lowprec_fp.md`, `dotprod.md`, `systolic.md`, `gf.md`, `ntt.md`, `rs.md`, `bcd_complex.md`, `posit.md`.
Reference model: `docs/library/pipeline.md`.

## RAM, ROM, ECC, banked memory

Three modules, three different request types — not interchangeable; only
the arbiter composes directly onto the ECC/parity RAM. Full contracts,
quirks, judges, SPDX: `docs/library/ram.md`.

| Need | Choose | Contract |
|---|---|---|
| Async-read RAM / regfile | `ram::{AsyncRamCL,RegFile2r1wCL,RegFile3r2wCL}` | combinational read, always-accept write claim; `Rdw::Old` default / `New` forwarding; `ZERO_REG` on regfiles |
| Sync RAM 1RW / 1R1W / 2RW | `ram::{SyncRam1rwCL,Ram1r1wCL,Ram2rwCL}<W,DEPTH,LANES,LATENCY>` | response `LATENCY` cycles after read, one-cycle pulse, `rdata()` holds; per-port `Rdw` incl. `NoChange`, `Ww` priority/`AssertNever`; `RamInit` incl. per-lane `Poison` |
| ROM | `ram_rom_ecc::{RomAsyncCL,RomSyncCL}` | contents fixed at construct; async combinational, or sync req→pulse next cycle with `rdata` hold |
| SECDED / parity RAM | `ram_rom_ecc::{EccRam16CL,EccRam32CL,ParityRam32CL}` | latency `1+IN_PIPE+OUT_PIPE`, expiring response pulse, `rerror` bit1 uncorrectable / bit0 correctable; ECC W=16/32 only, full-word writes; parity byte-granular |
| N requesters → 1 SRAM port | `ram_rom_ecc::SramArbiterCL` / `SramArbiterPrimCL` | PPC round-robin, response steering; P-class masked ready; downstream must expose `RamReq<W>`/`RamRsp<W>` caller pair (ECC/parity RAM do) |
| 2 ports, bank-parallel | `ram_banked::BankedRamCL<BANKS,DEPTH>` | req/gnt bool, retry on same-bank conflict (port 0 priority) or occupied response slot; latency 1, response holds until `rsp_take` |
| Width-split / depth-tiled | `ram_banked::{WidthSplitRamCL,TiledRamCL}` | same req/gnt + held-response contract, fixed 64-bit word; lane banks resp. flopped tile select (`rsp_tile()`) |
| Multi-write-port regfile | `ram_banked::ReplicatedRamCL<DEPTH,ZERO_REG>` | LVT replicated copies, async reads (old data in write cycle), full-word writes, port B wins same-address WW |
| SRAM macro mapping | `ram_banked::{MacroRam1rwCL,MacroRam1rw1rCL}` + `*TwinCL` | blackbox shell with opaque `impl_key`, 1RW / 1RW+1R only, byte enables, read-first; synth twin = identical contract for formal/synth |

Traps: items 1–6 panic on out-of-range address, `ram_banked` wraps modulo
`DEPTH`; response lifetime differs (one-cycle pulse vs expiring pulse vs
hold-until-take); ECC stored encoding is the `cc_ecc` form, not prim Hsiao
(no stored-word/init-file compatibility).

## Compose vs translate vs author

- Compose library blocks first: hierarchy bind wiring is free, contracts are judged.
- Translate a new block only when its exact ready/latency contract matters and no
  composition matches; record judge + ready class in the file header and family doc.
- Author when semantics are textbook (pure helpers) — mark MIT OR Apache-2.0.
- Pure helper + pending slot = pipelined unit; do not widen a slot for multi-outstanding,
  use a queue plus tag.

## Licenses

Crate default is dual MIT OR Apache-2.0, but translated files stay under their original
license at file level with attribution retained — the blanket crate license does not
overclaim them. Copying a file copies its header obligations. Full table:
`docs/library/README.md`. Summary:

| Family | SPDX | Obligation |
|---|---|---|
| core, pipeline, fp_divsqrt, booth, chunked_mul, cordic, fir, keccak, cshake_kmac, const_arith, gf, rs | MIT OR Apache-2.0 | authored; either license |
| elastic (PULP part), fifo_flagship (PULP part), arbiters, bitmanip, counters (PULP part), crc_ecc (ECC part), crypto_rounds, fp_foundation, fp_addmul, helpers (part), lfsr, m_unit, saturating, ram, ram_rom_ecc, csa_prefix, lowprec_fp, dotprod, ntt, bcd_complex | Apache-2.0 (SHL-0.51 election where noted) | retain attribution/license notice; no MIT grant |
| elastic (LiteX part), sync_fifo, gearbox, packet, crc_ecc (CRC part), helpers (part), ram (Amaranth transparency notice), counters (Chisel part is Apache-2.0) | BSD-2-Clause | retain copyright + conditions; no MIT grant |
| crypto_cores | Apache-2.0; secworks BSD-2-Clause reference notices retained | retain Apache and BSD notices; no MIT grant |
| replacement | Apache-2.0 + BSD-3-Clause | retain both SiFive and Berkeley notices; no MIT grant |
| rocket_alu | Apache-2.0 with Berkeley BSD-3-Clause upstream notice retained | retain attribution and source notices; no MIT grant |
| ram_banked | no explicit SPDX line; mixed SHL-0.51/Apache-2.0/BSD-3-Clause source obligations per header | retain all source-specific notices; no MIT grant |
| systolic, posit | BSD-3-Clause | retain copyright, conditions, disclaimer, and non-endorsement; no MIT grant |

Mixed files split per component in their family doc. When in doubt, the file header wins.
