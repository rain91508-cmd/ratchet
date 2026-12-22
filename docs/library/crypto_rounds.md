# AES and SHA-2 rounds — `ratchet_stdlib::crypto_rounds`

Source: `crates/ratchet-stdlib/src/crypto_rounds.rs`; tests:
`crates/ratchet-stdlib/tests/crypto_rounds.rs`.

All entries are `#[cl_pure]` pure helpers: combinational, zero latency, no state, no
ready, fixed-width (`u8`/`u32`/`u64`). Call as `pure::aes_sbox(a)` after
`use ratchet_stdlib::crypto_rounds::pure;`; plain Rust may also use the module-top
re-exports.

## Helpers

| Name | Signature | Meaning |
|---|---|---|
| `pure::gf_xtime` | `(u8) -> u8` | GF(2^8) multiply-by-x modulo `x^8 + x^4 + x^3 + x + 1` |
| `pure::gf_mul8` | `(u8, u8) -> u8` | GF(2^8) multiplication in the AES field |
| `pure::aes_sbox` / `pure::aes_inv_sbox` | `(u8) -> u8` | AES forward/inverse S-box |
| `pure::aes_sub_bytes64` / `pure::aes_inv_sub_bytes64` | `(u64) -> u64` | S-box / inverse S-box on each byte of a 64-bit half |
| `pure::aes_mixcolumn32` / `pure::aes_inv_mixcolumn32` | `(u32) -> u32` | MixColumns / inverse on one column (row 0 in low byte) |
| `pure::aes_mixcolumns64` / `pure::aes_inv_mixcolumns64` | `(u64) -> u64` | MixColumns / inverse on both columns of a half |
| `pure::aes_shiftrows_fwd64` / `pure::aes_shiftrows_inv64` | `(rs1: u64, rs2: u64) -> u64` | ShiftRows / inverse half-selection: produces the half belonging to `rs1` from the full state `(rs1, rs2)` |
| `pure::aes64es` | `(rs1: u64, rs2: u64) -> u64` | final-round encryption half (ShiftRows + SubBytes) |
| `pure::aes64esm` | `(rs1: u64, rs2: u64) -> u64` | middle-round encryption half (ShiftRows + SubBytes + MixColumns) |
| `pure::aes64ds` | `(rs1: u64, rs2: u64) -> u64` | final-round decryption half (inverse ShiftRows + inverse SubBytes) |
| `pure::aes64dsm` | `(rs1: u64, rs2: u64) -> u64` | middle-round decryption half (inverse ShiftRows + inverse SubBytes + inverse MixColumns) |
| `pure::aes64im` | `(u64) -> u64` | inverse MixColumns of a half, for decryption key-schedule preparation |
| `pure::aes_rcon` | `(rnum: u32) -> u32` | round-constant word for `rnum` in `0..=9` (asserted); constant in low byte |
| `pure::aes64ks1i` | `(rs1: u64, rnum: u32) -> u64` | key-schedule step 1 (asserts `rnum <= 10`) |
| `pure::aes64ks2` | `(rs1: u64, rs2: u64) -> u64` | key-schedule step 2 (word XOR chain) |
| `pure::sha256_ch` / `pure::sha256_maj` | `(u32, u32, u32) -> u32` | Ch `(x & y) ^ (!x & z)`, Maj `(x & y) ^ (x & z) ^ (y & z)` |
| `pure::sha256_sig0` / `pure::sha256_sig1` | `(u32) -> u32` | message-schedule sigmas: `rotr7 ^ rotr18 ^ shr3`, `rotr17 ^ rotr19 ^ shr10` |
| `pure::sha256_sum0` / `pure::sha256_sum1` | `(u32) -> u32` | compression sums: `rotr2 ^ rotr13 ^ rotr22`, `rotr6 ^ rotr11 ^ rotr25` |
| `pure::sha256_round` | `(state: [u32; 8], k: u32, w: u32) -> [u32; 8]` | one compression round, state `[a..h]` |
| `pure::sha256_schedule_word` | `(w16, w15, w7, w2: u32) -> u32` | message-schedule word `W[t]` from `W[t-16], W[t-15], W[t-7], W[t-2]` |
| `pure::sha512_ch` / `pure::sha512_maj` | `(u64, u64, u64) -> u64` | SHA-512 Ch/Maj |
| `pure::sha512_sig0` / `pure::sha512_sig1` | `(u64) -> u64` | `rotr1 ^ rotr8 ^ shr7`, `rotr19 ^ rotr61 ^ shr6` |
| `pure::sha512_sum0` / `pure::sha512_sum1` | `(u64) -> u64` | `rotr28 ^ rotr34 ^ rotr39`, `rotr14 ^ rotr18 ^ rotr41` |
| `pure::sha512_round` | `(state: [u64; 8], k: u64, w: u64) -> [u64; 8]` | one compression round |
| `pure::sha512_schedule_word` | `(w16, w15, w7, w2: u64) -> u64` | message-schedule word `W[t]` |

## Contract / byte order

- AES state halves are little-endian byte packed: byte `i` of a `u64` half is state
  byte `i` (columns 0-1 in the first half, columns 2-3 in the second), matching the
  RISC-V `aes64*` register convention. A MixColumns column word packs row 0 in the
  least-significant byte.
- `aes64es`/`aes64esm`/`aes64ds`/`aes64dsm` apply ShiftRows (resp. inverse) across
  both source halves and SubBytes (resp. inverse), plus MixColumns (resp. inverse)
  for the `m` forms; they do **not** add the round key — the caller XORs it, exactly
  as the ISA defines. Two calls with swapped operands complete a round.
  Equivalent-inverse-cipher round keys are prepared with `aes64im`.
- `aes64ks1i` takes the high word of `rs1`, rotates it right by one byte (except
  `rnum == 10`, the AES-256 SubWord-only step with no rotation or rcon), applies
  SubWord, XORs the round constant, and duplicates the word into both halves. It
  asserts `rnum <= 10` (the ISA reserves 11..=15); `aes_rcon` asserts `rnum <= 9`.
- The S-box is computed algebraically (GF(2^8) inverse by exponentiation plus the
  affine transform), not by table lookup; the inverse S-box is computed as the
  preimage of `aes_sbox` (exhaustive search). Semantics are identical to the FIPS-197
  tables; a hardware design would substitute a table or Canright network.
- SHA helpers are single-round / single-word steps only: no full compression function,
  padding, or K tables are provided — the caller supplies round constants `k` and
  message words `w` and iterates.

## Equivalence

Known-answer tests (`tests/crypto_rounds.rs`): S-box spot values and exhaustive
inverse round-trip, FIPS-197 MixColumns example column, full AES-128 encrypt/decrypt
composed from `aes64esm`/`aes64es`/`aes64dsm`/`aes64ds` + `aes64ks1i`/`aes64ks2`/
`aes64im` against the FIPS-197 Appendix C vector, and full SHA-256/SHA-512 of `"abc"`
composed from the round/schedule helpers against the FIPS 180-4 examples. The header
states no separate pass/fail result line beyond the judge description.

## Source and attribution (from the file header)

Clean-room implementation from the public specifications: FIPS-197 (AES), FIPS 180-4
(SHA-2), and the RISC-V scalar cryptography specification (Zkne/Zknd/Zknh instruction
semantics, including its Sail `aes_rv64_shiftrows_*`, `aes_decode_rcon`, and
key-schedule definitions; manual CC-BY-4.0). The round-helper decomposition follows
the censused secworks shape (BSD-2-Clause) without translating its RTL. File-level
license: Apache-2.0; not covered by a blanket MIT grant.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this
file except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0 — Unless required by applicable law or
agreed to in writing, software distributed under the License is distributed on an
"AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and
limitations under the License.

## Usage (signatures as in `tests/crypto_rounds.rs`)

```rust
use ratchet_stdlib::crypto_rounds::pure;

assert_eq!(pure::aes_sbox(0x53), 0xed);
assert_eq!(pure::gf_mul8(0x57, 0x83), 0xc1);
assert_eq!(pure::aes_mixcolumn32(0x4553_13db), 0xbca1_4d8e);
let t0 = pure::aes_shiftrows_fwd64(s0, s1);
let t1 = pure::aes_shiftrows_fwd64(s1, s0);
let half = pure::aes64esm(s0, s1); // caller XORs the round key
let ks = pure::aes64ks1i(k1, r as u32);
let state = pure::sha256_round(state, k, w);
let wt = pure::sha512_schedule_word(w16, w15, w7, w2);
```
