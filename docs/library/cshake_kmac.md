# cSHAKE and KMAC

`cshake_kmac` provides byte-oriented `cshake128` / `cshake256`, `kmac128` / `kmac256`, and the XOF variants `kmacxof128` / `kmacxof256`, following [NIST SP 800-185](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-185.pdf). The sponge uses Ratchet’s existing `keccak::pure::keccak_f1600` implementation.

## Functions and framing

Each wrapper takes byte slices for its inputs and customization string and fills a caller-sized output buffer. The byte-oriented API intentionally does not accept partial bytes.

- **cSHAKE**: with empty function name and customization, it is exactly SHAKE. Otherwise it absorbs `bytepad(encode_string(name) || encode_string(customization), rate) || message`, with the cSHAKE suffix. Rates are 168 bytes for the 128 variant and 136 bytes for the 256 variant.
- **KMAC**: it absorbs `bytepad(encode_string(key), rate) || message || right_encode(output_bits)`, then applies cSHAKE with function name `KMAC` and the supplied customization.
- **KMACXOF**: same keyed framing, but appends `right_encode(0)` so the output is extendable and requested truncations are prefixes of the same output stream.

`Sp800185EncodeCL` is the synth-marked hardware helper for `left_encode` and `right_encode` over `u64`. Its `EncodedInteger` result contains the encoded bytes right-aligned in a `u128` and the number of meaningful bytes in `len`. The full cSHAKE/KMAC convenience wrappers use byte slices and heap-backed framing, so they are software APIs rather than synth-marked CL blocks.

The implementation’s integer-encoding helper accepts `u64`; wrapper string and output bit lengths must fit that encoding and the host’s available memory. The wrappers do not implement arbitrary partial-bit strings.

## Validation

Golden coverage includes both cSHAKE strengths, the SP 800-185 cSHAKE128 Email Signature example, empty-name/customization SHAKE fallback, input lengths at and around both sponge rates plus multi-block inputs, `left_encode`/`right_encode` boundaries, KMAC128/256 outputs, and KMACXOF128/256 outputs and prefix behavior. The cSHAKE boundary vectors were cross-checked with PyCryptodome; the KMAC and KMACXOF vectors with OpenSSL 3.0.13.

The synth-marked `Sp800185EncodeCL` is checked cycle-by-cycle against emitted SystemVerilog using Verilator and Icarus. This establishes CL versus emitted SV for that fixed-width encoding block; it is not an upstream RTL replay. The wrappers are checked against embedded golden vectors. No formal proof is included.

## Source and license

Authored clean-room from SP 800-185 and FIPS 202; Ratchet’s Keccak implementation is reused. No XKCP source was adapted. File-level license: MIT OR Apache-2.0, at the licensee’s option.
