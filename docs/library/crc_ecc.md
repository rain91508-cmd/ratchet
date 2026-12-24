# CRC and ECC — `ratchet_stdlib::crc_ecc`

Source: `crates/ratchet-stdlib/src/crc_ecc.rs`; tests:
`crates/ratchet-stdlib/tests/crc_ecc.rs`.

## Components and helpers

| Name | Parameters | Interface |
|---|---|---|
| `CrcProcessorCL<W, POLY, INIT, REFLECT_IN, REFLECT_OUT, XOR_OUT, RESIDUE>` | `W` = CRC width (`<= 32`); `POLY`/`INIT`/`XOR_OUT`/`RESIDUE: u32`; reflect flags `bool` | `construct()`; `step(CrcInputs)`; queries `crc() -> Bits<W>`, `match_detected() -> bool` |
| `Crc32IsoHdlcCL` | alias: `W=32`, poly `0x04c11db7`, init/xor all-ones, reflect in/out, residue `0xdebb20e3` | as above |
| `Crc32Bzip2CL` | alias: `W=32`, same poly/init/xor, no reflection, residue `0xc704dd7b` | as above |
| `Crc16X25CL` | alias: `W=16`, poly `0x1021`, init/xor `0xffff`, reflect in/out, residue `0xf0b8` | as above |
| `Crc16XmodemCL` | alias: `W=16`, poly `0x1021`, init/xor 0, no reflection, residue 0 | as above |
| `Crc16CcittFalseCL` | alias: `W=16`, poly `0x1021`, init `0xffff`, xor 0, no reflection, residue 0 | as above |
| `Algorithm` + consts `CRC32_ISO_HDLC`, `CRC32_BZIP2`, `CRC16_X25`, `CRC16_XMODEM`, `CRC16_CCITT_FALSE` | fields `crc_width`, `polynomial` (implicit top term omitted), `initial_crc`, `reflect_input`, `reflect_output`, `xor_output`, `check`, `residue` | parameter-set values (Williams model); `check` = CRC of `"123456789"` |
| `CrcInputs` | — | `{ start: bool, valid: bool, data: u8 }` |
| `pure::crc_reflect(word: u32, width: u32) -> u32` | — | combinational bit-reflect of low `width` bits |
| `pure::crc_next_raw(crc: u32, data: u8, width: u32, poly: u32, reflect_input: bool) -> u32` | — | combinational register next state for one 8-bit word (MSB-first orientation; output reflection/xor not fed back) |
| `pure::crc_output(raw: u32, width: u32, reflect_output: bool, xor_output: u32) -> u32` | — | combinational output value from raw register |
| `pure::ecc_encode::<DW, PW, CW>(data: Bits<DW>) -> EccEncoded<CW>` | `CW = DW + PW`, `PW = ecc_parity_width(DW)` (asserted) | combinational SECDED encode |
| `pure::ecc_decode::<DW, PW, CW>(encoded: EccEncoded<CW>) -> EccDecoded<DW, PW>` | same relations (asserted) | combinational SECDED decode + correction |
| `ecc_parity_width(data_width: usize) -> usize` | const fn | smallest `p >= 2` with `2^p >= p + DW + 1` |
| `ecc_codeword_width(data_width: usize) -> usize` | const fn | `DW + ecc_parity_width(DW)` |
| `EccEncoded<CW>` | — | `{ parity: bool, code_word: Bits<CW> }` (overall parity separate; MSB when flattened) |
| `EccDecoded<DW, PW>` | — | `{ data: Bits<DW>, syndrome: Bits<PW>, single_error, parity_error, double_error: bool }` |

## Contract

- CRC component is registered: `valid` accepts one 8-bit data word per cycle and the
  updated CRC is visible the next cycle; `start` re-initialises the register, and
  `start`+`valid` in the same cycle starts a new computation with the current word.
  One `step` call per cycle (a second call is not ready); `crc()` and
  `match_detected()` are queries reading registered state, returning the pre-step
  value in the `step` cycle. No `step` call = `valid`/`start` both low (hold).
  Ready class **E** under this mapping (aliases inherit it): there is no ready
  signal upstream to mask — `step` is always accepted once per cycle and outputs
  are registered, cycle-exact against the source-read Amaranth semantics (see
  Equivalence; no Amaranth simulation was run). ECC helpers are pure
  combinational, so ready is n/a for them.
- `match_detected()` reports the register holding the algorithm's residue, i.e. the
  words fed since `start` end with a valid trailing CRC.
- ECC helpers are pure combinational (zero latency), generic over data width `DW`,
  parity width `PW`, and codeword width `CW` as separate const generics; derive
  consistent values with `ecc_parity_width`/`ecc_codeword_width`. SECDED Hamming code:
  parity bits interleaved at power-of-two codeword positions, plus an overall parity
  bit carried separately. Decode flags: `single_error` = correctable codeword-bit
  error, `parity_error` = overall parity bit in error, `double_error` = detected
  uncorrectable; all clear = no error.

## Quirks / exclusions

- CRC data width is fixed at 8 bits per cycle; CRC width is at most 32. The full
  reveng catalog is not translated; five entries are provided and any other entry is
  one `Algorithm` constant + type alias away.
- ECC decode applies the syndrome bit-flip whenever the syndrome is non-zero — also in
  the double-error case, where the flags (not the data) carry the verdict. A syndrome
  pointing past the codeword (possible only under double error when the codeword is
  shorter than `2^PW - 1`) flips nothing.

## Equivalence

- ECC: original `cc_ecc_encode.sv`/`cc_ecc_decode.sv` simulated under Verilator (Icarus
  Verilog cannot elaborate the decode module's packed-struct bit selects, and the full
  `cc_pkg.sv` does not parse under Icarus, so the two `ecc_get_*_width` functions were
  extracted verbatim into a stub package; the encode/decode modules are unmodified).
  Vectors: DataWidth=8 encode for all 256 data words; decode for 3 data words under
  every 0/1/2-bit flip of the 13-bit encoded word (273 cases, including 45
  syndrome-past-codeword double errors); DataWidth=64 directed encode/decode. Embedded
  in `tests/crc_ecc.rs`. Result: exact match.
- CRC: known check values for `"123456789"` and residue values from the reveng
  catalogue (via Amaranth's test table), plus an independent bit-serial Williams-model
  golden in the test file cross-checked on seeded-random data for every catalog entry,
  and residue/`match_detected` verified by appending the computed CRC as a trailing
  codeword. No Amaranth simulation was run; semantics are from a source read of
  `amaranth/lib/crc/__init__.py`, whose `Parameters.compute()` the pure next-state
  helper transcribes word-at-a-time.

## Source and attribution (from the file header, mixed)

- CRC: translated from Amaranth `amaranth.lib.crc` (`Algorithm` / `Parameters` /
  `Processor` and the `catalog` parameter sets; Amaranth is BSD-2-Clause). The
  parameterisation is the Williams model: width, polynomial (implicit top term
  omitted), initial register value, reflect input/output, xor output. The catalog
  subset is CRC-32/ISO-HDLC, CRC-32/BZIP2, CRC-16/X-25, CRC-16/XMODEM and
  CRC-16/CCITT-FALSE, with check and residue values from the reveng catalogue as
  recorded in Amaranth's `tests/test_lib_crc.py`.
- ECC: translated from PULP common_cells `cc_ecc_encode` / `cc_ecc_decode` (ETH Zurich
  / University of Bologna, Solderpad Hardware License v0.51).

## Usage (signatures as in `tests/crc_ecc.rs`)

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::crc_ecc::pure::{ecc_decode, ecc_encode};
use ratchet_stdlib::crc_ecc::{Crc32IsoHdlcCL, CrcInputs, EccEncoded};

let mut sim = Sim::new();
let crc = sim.add(Crc32IsoHdlcCL::construct());
let mut step = Caller::unbound();
bind(&mut step, &crc, Crc32IsoHdlcCL::step_ref());
// per cycle: step.try_call(CrcInputs { start, valid, data });

let enc = ecc_encode::<8, 4, 12>(Bits::<8>::from_u64(data as u64));
let dec = ecc_decode::<8, 4, 12>(EccEncoded { parity: enc.parity, code_word: enc.code_word });
let enc64 = ecc_encode::<64, 7, 71>(data64);
```
