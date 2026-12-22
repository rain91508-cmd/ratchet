# RAM (`ratchet_stdlib::ram`, `::ram_rom_ecc`, `::ram_banked`)

RAM tranche items 1–10, in three modules. All blocks are single-clock and
synth-marked, except the item-10 macro shells, which are blackbox-marked with
synth twins. The three modules have **different request types and acceptance
contracts** — they are not interchangeable, and only the item 4–6 pair
composes directly (arbiter → ECC/parity RAM):

| Module | Items | Contents | Request / acceptance | Address / init |
|---|---|---|---|---|
| `ram` | 1–3 | async/sync RAM, regfiles, 1R1W/2RW transparency | `RamAccess`/`RamWrite`/`RegFileWrite` claims, always-accept, one per port per cycle | `u32` word index, out-of-range panics; `RamInit` flavor |
| `ram_rom_ecc` | 4–6 | ROM, SECDED/parity ECC RAM, N:1 SRAM arbiter | `RamReq<W>`/`RamRsp<W>`, one request per cycle always accepted (arbiter: P-class, below) | `u32` word index, out-of-range panics; ROM/ECC contents at construct, else zero |
| `ram_banked` | 7–10 | banked / width-split / tiled / replicated-LVT wrappers, macro shells | `RamReq` (fixed 64-bit word), req/gnt: `req(..) -> bool`, retry next cycle if not granted | wraps modulo `DEPTH`; contents reset to zero, no Poison form |

Sources: `crates/ratchet-stdlib/src/ram.rs`,
`crates/ratchet-stdlib/src/ram_rom_ecc.rs`,
`crates/ratchet-stdlib/src/ram_banked.rs`. Tests:
`crates/ratchet-stdlib/tests/ram.rs`, `tests/ram_rom_ecc.rs`,
`tests/ram_banked.rs`; formal miter: `tests/ram_formal/`.

## Items 1–3: core RAM (`ram`)

Async-read RAM, synchronous 1RW RAM, 2R1W / 3R2W register files, synchronous
1R1W / 2RW RAMs with per-read-port transparency. `DEPTH` is arbitrary
(non-power-of-two allowed). Write masks are per-lane (`LANES` lanes of
`W / LANES` bits; byte enables are `LANES = W / 8`).

| Component | Parameters | Read timing | Collision config |
|---|---|---|---|
| `AsyncRamCL<W, DEPTH, LANES>` | config `Rdw`, `RamInit` | combinational `read(addr)` query, pre-write state | `Old` (default) / `New` |
| `SyncRam1rwCL<W, DEPTH, LANES, LATENCY>` | `LATENCY >= 1` | `rvalid()`/`resp()` `LATENCY` cycles after read access; `rdata()` holds | `Old` / `NoChange` (coincide; `New` rejected) |
| `RegFile2r1wCL<W, DEPTH, ZERO_REG>` | `ZERO_REG` hardwires entry 0 | combinational `read0`/`read1` queries | `Old` (default) / `New` |
| `RegFile3r2wCL<W, DEPTH, ZERO_REG>` | as above | combinational `read0..2` queries | `Old` / `New`, `Ww` |
| `Ram1r1wCL<W, DEPTH, LANES, LATENCY>` | `LATENCY >= 1` | response `LATENCY` cycles after read claim | per-read-port `Rdw` |
| `Ram2rwCL<W, DEPTH, LANES, LATENCY>` | `LATENCY >= 1` | per-port response `LATENCY` cycles after read access | `Rdw` per port, `Ww` |

Constructors: `construct()` (defaults below), `construct_with(...)`
(explicit `Rdw`/`Ww`/`RamInit`), `construct_const(..., contents)` for
exact-array init. RAM `construct()` = `Rdw::Old` + `RamInit::Poison`;
register-file `construct()` = `Rdw::Old` (+ `Ww::HighWins`) +
`RamInit::Zero`.

### Interface contract

Claims are callees taking one struct argument (`RamWrite { addr, data,
mask }`, `RamAccess { addr, write, data, mask }` with `read`/`write`
constructors, `RegFileWrite { addr, data }`); async reads and synchronous
response queries are query callees. Bind a `Caller` per port to
`<Comp>::<method>_ref()`; each port must have a unique calling action, as
usual. A claim is accepted every cycle (derived `rdy` is true at the
caller's schedule position); there is no grant/ready waveform to match,
so the E/P ready distinction does not arise — data/valid timing is
cycle-exact against the originals under the mapping in the module docs.

Collision rules are explicit parameters, never undefined:

- `Rdw::Old` (default): read-first, pre-write word (prim / tc_sram
  same-clock; Amaranth empty transparency set).
- `Rdw::New`: write-first, same-cycle write forwarded with mask merge
  (the write port is in that read port's Amaranth transparency set).
- `Rdw::NoChange`: any write claim in the read cycle suppresses the
  synchronous response and `rdata()` holds (Migen `NO_CHANGE`
  generalized cross-port). Rejected at construct for async-read blocks
  (no read register to hold) — asserted, never silent. `Rdw::New` is
  likewise rejected for `SyncRam1rwCL` (no second port).
- `Ww::HighWins` (default): same-address dual writes merge per lane,
  higher-indexed port wins each lane it enables (tc_sram; cv32e40p
  port B). `Ww::LowWins` inverts. `Ww::AssertNever` panics on any
  same-address dual write, even disjoint masks (prim_ram_2p), checked
  in the claim cycle; dropped zero-register writes are exempt.

Initialization (`RamInit`): `Zero`, `Ones`, `Const` (exact array via
`construct_const`), `Poison`. Poison is per mask lane: reading a lane
never written (and not covered by a forwarded `New` write) panics.
Caveat: init applies at construction; `Sim::tick_reset` restores state
defaults (zero data, all lanes poison), not the init flavor — state
defaults are const expressions and cannot capture a construct argument
(same caveat as `PrimLfsrCL` custom seeds). No reset-contents promise;
model tag validity explicitly where correctness depends on it.

Synchronous responses ride a registered chain of `LATENCY` slots:
sampled in the claim cycle by a `#[once]` advance block, staged through
a `vis = pipe` pending sample slot, shifted per commit, presented for
exactly one cycle, back-to-back reads pipelined. `rdata()` holds the
last response (prim_ram_1p behavior), masked by `rvalid()`.

## Items 4–6: ROM, ECC/parity RAM, SRAM arbiter (`ram_rom_ecc`)

Translated from OpenTitan `prim` (revision in the module header).

| Component | Parameters | Contract |
|---|---|---|
| `RomAsyncCL<W, DEPTH>` | `construct(contents)` | combinational `read(addr)`, no valid signal |
| `RomSyncCL<W, DEPTH>` | `construct(contents)` | `req(addr)` cycle T → `rvalid` pulse + `rdata` cycle T+1, pipelined; `rdata` holds while `!rvalid` |
| `EccRamCL<W, PW, CW, TW, DEPTH, IN_PIPE, OUT_PIPE>` | aliases `EccRam16CL<DEPTH, IN_PIPE, OUT_PIPE>`, `EccRam32CL<...>`; `construct()` / `construct_with(contents)` | SECDED; latency `1 + IN_PIPE + OUT_PIPE`; full-word writes only |
| `ParityRamCL<W, TW, DEPTH, IN_PIPE, OUT_PIPE>` | alias `ParityRam32CL<DEPTH, IN_PIPE, OUT_PIPE>`; `construct()` / `construct_with(contents)` | byte parity, byte-granular writes; same latency form |
| `SramArbiterCL<W, N, STEER_DEPTH, EN_MASK>` | alias `SramArbiterPrimCL<W, N>` = `STEER_DEPTH` 4, `EN_MASK` true; `1 <= N <= 64` | N requesters → one downstream SRAM port, PPC round-robin; P-class (below) |

Shared req/rsp contract (`RamReq<W>` / `RamRsp<W>`): one request per cycle,
always accepted when presented (a second same-cycle call is not ready);
`write = false` is a read; `wmask` is the full-width bit mask. A read
response is a **one-cycle pulse** `1 + IN_PIPE + OUT_PIPE` cycles after the
request (latency 1..=3, back-to-back pipelined, no backpressure); writes
produce no response. Consume with `rsp()` in its pulse cycle or it expires;
`rvalid()` / `rdata()` / `rerror()` queries expose the prim output signals
for the whole pulse cycle, including after `rsp()` has taken the response.
`rerror` is prim's 2-bit encoding: bit 1 uncorrectable, bit 0 correctable.

Reset is construction state: pipeline/response registers clear and
ECC/parity storage returns to zero-initialised contents — prim's
contents-survive-reset is **not** promised. ROM contents are a plain
construct field and do survive reset, as in prim. There is no file loading
(`MemInitFile` / `$readmemh` become `construct(contents)` /
`construct_with(contents)`), no write port on ROM, and prim `cfg_i`/`cfg_o`
macro-config sideband and mubi/alert hardening are dropped.

ECC/parity specifics and quirks:

- **Width quirk (preserved):** prim's header claims ECC for 32/64-bit
  memories, but the code asserts `Width inside {16, 32}` and instantiates
  only the 22_16 / 39_32 codecs. `EccRamCL::construct` asserts
  `W == 16 || W == 32` to match the code. The reused `crc_ecc` helpers are
  width-generic; lifting the assert for 64-bit (stored width 72) is a
  deliberate one-line deviation, not done.
- **Stored-encoding deviation:** prim stores inverted Hsiao SECDED; here
  the stored word is the `crc_ecc::pure` `cc_ecc` form flattened as
  `{parity, code_word}`. Stored widths coincide (22 / 39) and the
  functional contract is identical — single-bit and overall-parity-bit
  errors correctable (`rerror = 2'b01`), double-bit uncorrectable
  (`2'b10`, data through the cc correction rule) — but stored bit patterns
  differ, so no bit-exact stored-word or init-file compatibility with prim
  is claimed. Correction is read-path only; no scrub/writeback (as prim).
  Single tile only (`InstDepth = Depth`; tiling is item 8).
- **Mask rules:** ECC writes assert `wmask` all-ones, stored word replaced
  whole. Parity writes are byte-granular: each byte mask must be `8'h00`
  or `8'hFF`; a written byte's odd-parity bit is stored with it (9-bit
  groups), unwritten bytes keep data and parity. Parity read errors are
  always uncorrectable (`2'b10`, data passthrough).
- **Idle outputs:** while `!rvalid`, `rdata` and `rerror` read zero here.
  Prim `rerror_o` is likewise zero idle, but prim `rdata_o` is the decode
  of the zero word (`32'h40` for W=32 Hsiao ECC, verified by replay; zero
  for parity) — masked by `!rvalid`. The 2p/1r1w_adv forms, which hold
  `rdata`, are not translated.
- **Init:** storage zero-initialises (all-zero stored word = data zero, no
  error for ECC; a zero-initialised parity word reads back `rerror =
  2'b10` until written, since prim-form parity of a zero byte is stored 1).
  `construct_with(contents)` preloads data words, encoded on construct.
  Prim X contents without an init file are not offered.

Arbiter specifics (`SramArbiterCL`, prim `ArbiterImpl = "PPC"`, the upstream
default; `"BINTREE"` grant order differs and is not translated):

- Round-robin by the PPC mask register: lowest requesting index inside the
  mask, else lowest requesting index; on a grant the mask becomes "indices
  above the winner", on a downstream stall "indices at-or-above the
  winner", locking the winner against later arrivals. Read grants push the
  winner index into the response-steering FIFO; the downstream response
  pulse is steered to that requester (`rsp(idx)`, plus broadcast
  `rsp_rvalid()` / `rsp_rdata()` / `rsp_error()` queries). Writes get no
  response. `EN_MASK = false` forces the forwarded `wmask` all-ones.
- **P class (masked ready), as the other arbiters in this crate.** Prim
  `gnt_o` is combinational in the request cycle. Here `recv[idx](req)`
  acceptance is hand-off into a one-deep holding slot per requester
  (visible to arbitration the same cycle); the grant is the downstream
  `sram_req` transfer in that or a later cycle. A requester may present
  its next request the cycle after its slot is granted; while its slot is
  occupied `recv` is not ready even in a cycle prim would grant it.
  `grant_idx()` / `sram_valid()` expose the presented winner / any-request
  combinationally for the whole cycle — presentation, not the `gnt_o`
  waveform (no downstream ready). Under valid-hold producers the grant
  sequence and response steering match prim cycle-for-cycle, including
  winner lock under downstream stall.
- **Steering FIFO overflow is fixed, not replicated.** Prim hard-codes
  depth 4 with `wready_o` unconnected: more than 4 outstanding reads
  silently corrupts steering. Here `STEER_DEPTH` is a parameter and a read
  grant is backpressured while the FIFO is full (head-of-line, preserving
  prim grant order up to the point prim would corrupt); the full check
  uses cycle-start occupancy, conservative by the response captured in the
  grant cycle itself.
- The downstream response is polled every cycle through `sram_rsp` (bound
  to the RAM's `rsp()` callee); the steered response is a one-cycle pulse
  in the downstream pulse cycle, consumed via `rsp(idx)` or expired. A
  downstream response with no outstanding read faults by assertion (prim
  leaves this as a TODO). The arbiter composes with a downstream RAM only
  through the generic caller pair (`sram_req: Caller<RamReq<W>, ()>` +
  `sram_rsp: Caller<(), RamRsp<W>>`), which `EccRamCL` / `ParityRamCL`
  satisfy directly; no `ram` (items 1–3) type is named or composed.

## Items 7–10: banked / tiled / replicated / macro shells (`ram_banked`)

Authored CL compositions; storage is a partitioned `#[state]` array inside
each wrapper (the partition a sub-RAM composition would have), not a
caller-interface composition over the items 1–3 primitive. Re-expressing
the partitions as subcomponents would not change the contracts below.

Common contract (items 7, 8, 10; item 9 differs): one request is
`ram_banked::RamReq { addr, we, wdata, wmask }` — word-addressed, fixed
64-bit word, byte-enable mask (bit i gates byte lane i). `req` is req/gnt:
returns `true` iff granted this cycle; not granted (bank conflict, response
slot occupied, second request on the same port in one cycle) means retry
next cycle, nothing is queued. Latency 1: granted cycle N → response cycle
N+1. `rsp(..) -> Option<u64>` peeks the response slot (`Some(data)` read,
`Some(0)` write ack, `None` empty); `rsp_take(..)` frees it at the cycle
edge, so a new request may be granted in the take cycle. Responses hold
until taken (no silent overwrite — unlike the item 4–6 expiring pulse).
Read-during-write is read-first (old data) everywhere, including cross-port
same-address on the 1RW1R shell. Addresses **wrap modulo `DEPTH`**
(documented deviation from upstream asserts; callers pass in-range
addresses — unlike items 1–6, which panic). Contents reset to zero.

| Component | Parameters | Contract |
|---|---|---|
| `BankedRamCL<BANKS, DEPTH>` (7a) | `BANKS` pow2 `>= 2`, `DEPTH` multiple of `BANKS` | two RW ports over address-interleaved banks (bank = low word-address bits); parallel grants iff different banks; same-bank conflict: port 0 fixed priority, port 1 not granted |
| `WidthSplitRamCL<LANES, DEPTH>` (7b) | `1 <= LANES <= 8` | one RW port split by width over byte-lane banks (lane i holds byte i); a write touches exactly the mask-selected lane banks; bytes at/above `LANES` read zero and ignore writes; response is the reassembled word |
| `TiledRamCL<TILE_DEPTH, DEPTH>` (8) | `TILE_DEPTH` divides `DEPTH`, at least two tiles | one RW port over depth tiles (tile = high address bits); tile select flopped with the response — `rsp_tile()` reports the tile that produced the current response, so back-to-back reads mux by the registered select, never the live address |
| `ReplicatedRamCL<DEPTH, ZERO_REG>` (9) | `DEPTH >= 2` | regfile shape: one storage copy per write port (A/B), per-entry live-value selector (LVT), two async read ports muxing by the selector; see below |
| `MacroRam1rwCL<DEPTH>` / `MacroRam1rw1rCL<DEPTH>` (10) | `construct(impl_key)` | blackbox-marked macro shells, 1RW resp. 1RW+1R only (physical-macro port reality, not 1R1W/2R1W), byte write granularity, latency 1, read-first |
| `MacroRam1rwTwinCL<DEPTH>` / `MacroRam1rw1rTwinCL<DEPTH>` (10) | `construct(impl_key)` | identical contract as synth components; stand in for the shells in formal/synth flows |

Item 9 (`ReplicatedRamCL`) differs: asynchronous (combinational) reads of
registered state, synchronous full-word writes (no mask; `we`/`wmask`
ignored). A write in cycle N is visible to reads from cycle N+1; a read in
the write cycle returns the old value. Each write flips the entry's
selector to the writing port (`live_copy(addr)` exposes it); same-cycle
same-address writes on both ports: port B (higher) wins, selector = B — the
one same-cycle write-write case in items 7–10, impossible elsewhere by
construction (bank conflict / single RW port). `ZERO_REG` hardwires entry 0
to zero, writes dropped (still granted). A second write on the same port in
one cycle returns `false`.

Item 10 shells: the blackbox body is the functional twin used in
simulation; synthesis replaces it with the macro named by the opaque
`impl_key` sideband (tc_sram `ImplKey` / prim `cfg` analogue). The 1RW1R
form has separate response slots for the RW port (slot 0) and the read-only
port (`RamReadReq`, slot 1).

## Quirks / exclusions (whole tranche)

- No async dual-clock variant (collision undefined in the originals;
  blackbox territory).
- tc_sram's idle re-read of the last read address is not replicated
  (items 1–3); `rdata()` holds and is masked by `rvalid()`.
- Register files (items 1–3, 9) are full-word writes only (no mask); FP
  bank-bit addressing is the caller's address bit, not a parameter.
- `LATENCY = 0` is asserted against (items 1–3); use `AsyncRamCL` /
  register files. Items 7/8/10 are latency-1 only, fixed 64-bit words.
- Address handling differs by module and must not be assumed uniform:
  items 1–6 panic out of range, items 7–10 wrap modulo `DEPTH`.
- Response lifetime differs: items 1–3 present exactly one cycle
  (`rdata()` holds), items 4–6 pulse and expire, items 7/8/10 hold until
  `rsp_take`.
- Not translated: prim `BINTREE` arbiter, 2p/1r1w_adv ECC forms, mubi/alert
  hardening, `cfg` sideband, ECC scrub/writeback, X/Poison contents in
  items 4–10 (zero/construct contents instead).

## Equivalence

Judge and result per stream, as recorded in the module headers:

- **Items 1–3 — formal miter plus golden-model tests.** Behavioral SV twins
  of `SyncRam1rwCL` / `Ram2rwCL` semantics (W=8, DEPTH=4, LANES=2,
  LATENCY=1, `Old`, `HighWins`) against the unmodified prim_ram_1p and
  tc_sram (NumPorts=1/2, Latency=1, ByteWidth=4) under yosys
  `sat -seq 20 -prove-asserts` (read_slang elaboration; harness in
  `tests/ram_formal/`, originals read from a checkout, not vendored).
  Contents equalized by a forced write-all prefix; tc rdata compared only
  on response-valid cycles (idle re-read masked), prim rdata every cycle
  after first response (hold included). Result (2026-12-22): PASS both
  miters (no model found); negative control (twin mutated to write-first)
  FAILs as expected. The 2RW miter covers the 1R1W read/write pattern,
  cross-port RDW-old, and WW high-port-wins per lane. CL blocks: directed
  tests (collisions, byte masks, init flavors, per-lane poison, latency
  pipeline, zero register, geometry asserts) plus randomized tests against
  independent golden models in `tests/ram.rs` (29 tests), pinning the CL
  semantics to the same contract the SV twins formalize, including
  `New`/`NoChange`/`LowWins`/`AssertNever` modes the miter does not cover.
- **Items 4–6 — stimulus replay against the original prim SV under
  Verilator, plus golden-model tests** (`tests/ram_rom_ecc.rs`, 18 tests).
  No formal miter: no SV-corpus form yet, and the stored ECC encoding
  deliberately differs. `prim_rom` (Depth 6, Width 32, 200 randomized
  cycles): PASS, exact `rvalid`/`rdata` including hold-while-idle.
  `prim_sram_arbiter` PPC (N=4, latency-1 mock SRAM, 200 cycles, staggered
  beat queues): PASS, exact grant sequence, SRAM port, steered response
  mask/data; one prim quirk observed and **not** replicated — a read
  granted in the first cycle after reset release loses its steering entry
  (response never steered); with one idle cycle after reset the replay is
  exact, and the CL arbiter steers correctly from the first cycle.
  `prim_ram_1p_adv` ECC/parity: replay against unpatched upstream
  **fails** — upstream bug: `inst_rdata` declared `[Width-1:0]` while the
  inner RAM is `TotalWidth` wide, truncating ECC check bits / upper parity
  groups (clean ECC reads report spurious errors and occasional data
  flips, parity top byte mangled; no upstream DV covers `prim_ram_*_adv`).
  With that one declaration patched to `[TotalWidth-1:0]` in a scratch
  copy, replay PASSes for ECC and parity at input/output pipeline (0,0)
  and (1,1): 300 randomized cycles each (exact `rvalid`, `rdata`, `rerror`,
  idle form as above), every single-bit stored flip (39 ECC / 36 parity
  positions) and 27 sampled ECC double-bit flips. This translation
  implements the intended (patched) semantics, not the truncation bug.
  Golden tests: independent cycle models, ECC flip injection at every
  stored position (W=16 singles+pairs, W=32 singles + sampled pairs),
  arbiter contention/fairness/stall-lock/overflow cases.
- **Items 7–10 — golden-model judge** (`tests/ram_banked.rs`, 7 tests):
  directed tests for bank-conflict grant/deny, parallel different-bank
  access, width-split lane masking, tile select across back-to-back reads,
  LVT write visibility / selector flip / WW priority, and macro shell vs
  synth twin trace equivalence, plus seeded-randomized golden cross-checks
  for every component. No SV replay: upstream forms are bus adapters /
  FPGA regfile / macro shells whose wire protocols do not map
  cycle-for-cycle onto the req/gnt + response-slot contract; the census
  mapping notes are the spec. A formal small-depth miter against a flat
  golden RAM is the recorded follow-up.

## Source, license, attribution (SPDX per file)

File headers win over this table. No MIT grant is claimed for any of the
three files.

| File | Origin | SPDX (file level) |
|---|---|---|
| `src/ram.rs` | authored; contracts adapted from OpenTitan `prim_ram_1p`/`1r1w`/`2p` (lowRISC), PULP `tc_sram` (ETH Zurich / University of Bologna), cv32e40p FF register file, Ibex register file (lowRISC); Amaranth `lib.memory` transparency; `Rdw` naming after Chisel `SyncReadMem` (`Undefined` deliberately not offered) | Apache-2.0 (SHL-0.51 election for the PULP/cv32e40p parts; SPDX Apache-2.0 for prim/Ibex) + BSD-2-Clause notice retained (Amaranth) |
| `src/ram_rom_ecc.rs` | translated from OpenTitan `prim_rom`, `prim_ram_1p_adv`, `prim_sram_arbiter` + PPC arbiter (lowRISC); `RomAsyncCL` authored under the same notice; SECDED reused from `crc_ecc::pure` (PULP `common_cells` `cc_ecc_*`, SHL-0.51 Apache-2.0 election — see that module) | Apache-2.0 |
| `src/ram_banked.rs` | authored compositions informed by PULP `axi_to_mem_banked` and common_cells `cc_mem_to_banks{,_detailed}` (SHL-0.51, Apache-2.0 election), OpenTitan `prim_ram_1p_adv` tiling (Apache-2.0), CVA6 `ariane_regfile_fpga` (SHL-0.51 / Berkeley-SiFive notices), OpenRAM/sky130 macro reality (BSD-3-Clause compiler; Apache-2.0 PDK macros) and `tc_sram_blackbox` / prim `cfg` pattern (SHL-0.51 / Apache-2.0); no upstream code transliterated line for line | no explicit SPDX line in the file header — sources and their licenses are listed there; treat as Apache-2.0-election / BSD-notice material per those sources, not MIT, until the header states an election |

Revisions are recorded in each module header.

## Usage

Illustrative, adapted from the harness in `tests/ram.rs` (external
callers driven via `tick_parts`; in a model, bind the producer/consumer
components' callers the same way). Items 4–6 bind the same way over
`RamReq<W>`/`RamRsp<W>` (arbiter downstream pair as above); items 7–10
call `req`/`rsp`/`rsp_take` (or `write`/`read_a`/`read_b` for item 9)
through bound callers, retrying ungranted requests next cycle:

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::ram::{RamAccess, RamInit, Rdw, SyncRam1rwCL};

let mut sim = Sim::new();
let comp = sim.add(SyncRam1rwCL::<32, 1024, 4, 1>::construct_with(
    Rdw::Old,
    RamInit::Poison,
));
let mut access = Caller::unbound();
let mut resp = Caller::unbound();
bind(&mut access, &comp, SyncRam1rwCL::<32, 1024, 4, 1>::access_ref());
bind(&mut resp, &comp, SyncRam1rwCL::<32, 1024, 4, 1>::resp_ref());
let access_id = sim.declare_external(&access);
let resp_id = sim.declare_external(&resp);
sim.elaborate().expect("elaborate");
// Per cycle: access.try_call(RamAccess::read(addr)) or
// RamAccess::write(addr, data, byte_mask); the response is
// resp.try_call(()) one cycle after a read access.
let _ = Bits::<32>::ZERO;
```
