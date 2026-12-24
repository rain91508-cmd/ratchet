# Iterative AES and SHA-2 cores — `ratchet_stdlib::crypto_cores`

Source: `crates/ratchet-stdlib/src/crypto_cores.rs`; golden tests:
`crates/ratchet-stdlib/tests/crypto_cores.rs`; emitted-SystemVerilog corpus:
`crates/ratchet-sv/tests/corpus_tranche.rs`.

These are stateful, synthesizable block cores, separate from the combinational
round helpers in [`crypto_rounds.md`](crypto_rounds.md). They accept block-level
commands and expose cycle-level ready/valid status.

## Interfaces

| Component | Commands and data | Output / contract |
|---|---|---|
| `AesCoreCL` | `init_key([u32; 8], keylen_256)` then `start(AesBlockRequest { block: [u32; 4], encrypt })`. Words are big-endian; word 0 is the most-significant 32 bits. AES-128 uses the first four key words. | `ready()` indicates idle status; the `init_key` and `start` port-ready signals determine acceptance (a simultaneous offer gives `init_key` priority). `result_valid()` and `result()` hold the completed 128-bit block until the next accepted command. Supports AES-128/256 encrypt and decrypt. The key schedule expands one round at a time; cipher rounds substitute one 32-bit word per microcycle before the round operation. |
| `Sha256CoreCL` | `init(mode_sha256, block)` starts a fresh SHA-256 (`true`) or SHA-224 (`false`) chain. `next(block)` compresses another block. A block is sixteen big-endian words and must already include FIPS padding and length encoding when appropriate. | `ready()` is high while idle. `digest_valid()` and `digest()` expose the accumulated digest after a block; SHA-224 uses the first seven of eight words. The engine performs one compression round per cycle and a separate digest-accumulation update. |

Padding, message-length encoding, byte-stream wrappers, and multi-block message
framing are outside these cores. `init_key` must finish before the first AES
block. If `init_key` and `start` are offered in the same cycle, key initialization
has priority and `start` is backpressured (not accepted); retry it after
`ready()` returns high. Commands are accepted only while their readiness is high.

## Validation

The golden suite checks FIPS AES-128/AES-256 and SHA-224/SHA-256 known answers,
AES encrypt/decrypt, a two-block SHA-256 chain, and deterministic comparisons
against software models. It also offers AES `init_key` and `start` together,
checks that only initialization is accepted, waits for readiness, and verifies an
AES-128 known-answer block. The emitted-SystemVerilog corpus compares
cycle-level ready, valid, and result/digest outputs for AES-128 and AES-256 in
both operations, SHA-224/SHA-256 including a chained block, and the same-cycle
AES init-priority guard. The simulator run is cycle-exact CL versus emitted
SystemVerilog; it does not establish cycle-equivalence to upstream secworks RTL.
No formal proof is included.

## Source and attribution

The state machines were independently written from FIPS-197 and FIPS 180-4,
using the control organization of secworks/aes revision
`2d6fdaad2ddc01ad9c4d6f9adf708306ec88620b` and secworks/sha256 revision
`6b16a9c08aa81d9383c8ea3ca76ac98b1c8889f9` as behavioral references. No RTL
text was copied. The file is licensed Apache-2.0 and retains the secworks
BSD-2-Clause copyright, terms, and disclaimer in
[`licenses/secworks-AES-BSD-2-Clause.txt`](licenses/secworks-AES-BSD-2-Clause.txt)
and [`licenses/secworks-SHA256-BSD-2-Clause.txt`](licenses/secworks-SHA256-BSD-2-Clause.txt).
No MIT grant is claimed for these source-derived components.
