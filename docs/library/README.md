# Ratchet Standard Library

Reusable CL components and pure helpers in `ratchet_stdlib`. Selection guidance for
agents: `skills/ratchet-library/SKILL.md`. Each family doc records components,
parameters, interface contract (latency/throughput/ready class), quirks/exclusions,
equivalence judge and result, and source/license.

Ready class: **E** = ready from registered state, cycle-exact vs original including
ready. **P** = original ready combinational through the block; Ratchet slot acceptance
can precede the original ready waveform, grant/data/valid exact, ready masked in
equivalence. Pure helpers are combinational (zero latency); stage with pending slots.

| Family | Contents | Doc |
|---|---|---|
| core | Bypass/Pipe/Normal queues, delay pipes, ArbiterCL, IncrStage, Source/Sink/Top | [core.md](core.md) |
| pipeline | 3-stage reference pipeline | [pipeline.md](pipeline.md) |
| elastic | spill/stream/fall-through registers, PULP stream fork/static join, LiteX pipes/skid/delay | [elastic.md](elastic.md) |
| sync_fifo | Amaranth SyncFIFO FWFT + buffered | [sync_fifo.md](sync_fifo.md) |
| fifo_flagship | PULP cc_fifo/stream_fifo, OpenTitan prim_fifo_sync | [fifo_flagship.md](fifo_flagship.md) |
| arbiters | Chisel/PULP/OpenTitan arbiters incl. locking | [arbiters.md](arbiters.md) |
| packet | LiteX packet arbiter/dispatcher/FIFO/Packetizer/Depacketizer | [packet.md](packet.md) |
| gearbox | LiteX gearbox, pack, up-converter | [gearbox.md](gearbox.md) |
| counters | PULP counters/trip counter, Chisel wrap counter | [counters.md](counters.md) |
| lfsr | OpenTitan prim_lfsr widths 3..=168 | [lfsr.md](lfsr.md) |
| replacement | PLRU/TrueLRU, ReorderQueue CAM | [replacement.md](replacement.md) |
| helpers | popcount, priority encoder, one-hot mux | [helpers.md](helpers.md) |
| crc_ecc | CRC processor + catalog, SECDED ECC | [crc_ecc.md](crc_ecc.md) |
| bitmanip | Zbb/Zbkb/Zbc/Zbs helpers | [bitmanip.md](bitmanip.md) |
| saturating | saturating/rounding/Q-resize helpers | [saturating.md](saturating.md) |
| crypto_rounds | AES Zk + SHA-2 round helpers | [crypto_rounds.md](crypto_rounds.md) |
| crypto_cores | iterative secworks-style AES-128/256 + SHA-224/256 block cores | [crypto_cores.md](crypto_cores.md) |
| m_unit | CVA6 multiplier + serial divider | [m_unit.md](m_unit.md) |
| fp_foundation | FP classify/sgnj/min/max/cmp/fmv/fcvt | [fp_foundation.md](fp_foundation.md) |
| fp_addmul | FP add/sub/mul/FMA | [fp_addmul.md](fp_addmul.md) |
| fp_divsqrt | FP div/sqrt components | [fp_divsqrt.md](fp_divsqrt.md) |
| ram | async/sync RAM, regfiles, 1R1W/2RW transparency | [ram.md](ram.md) |
| ram_rom_ecc | ROM, SECDED/parity ECC RAM, N:1 SRAM arbiter (P-class) | [ram.md](ram.md) |
| ram_banked | banked/width-split/tiled/LVT-replicated RAM, macro blackbox shells + synth twins | [ram.md](ram.md) |
| csa_prefix | CSA/Wallace/Dadda trees, KS/BK/Han-Carlson/Sklansky prefix adders | [csa_prefix.md](csa_prefix.md) |
| booth | Booth-4 recoding/partials/product, exact+approx truncated mulh, BoothMulCL | [booth.md](booth.md) |
| chunked_mul | chunked/truncated multiply helpers, DigitSerialMulCL | [chunked_mul.md](chunked_mul.md) |
| rocket_alu | Rocket ALU + AMOALU + LoadGen/StoreGen pure helpers | [rocket_alu.md](rocket_alu.md) |
| cordic | CORDIC rotation/vectoring, iterative + pipelined | [cordic.md](cordic.md) |
| fir | FIR sequential-MAC + parallel-tap | [fir.md](fir.md) |
| keccak | Keccak-f1600 round/permutation, SHA3-256/SHAKE128 | [keccak.md](keccak.md) |
| cshake_kmac | cSHAKE128/256, KMAC128/256 and KMACXOF128/256 | [cshake_kmac.md](cshake_kmac.md) |
| const_arith | CSD const-multiply, magic const-divide | [const_arith.md](const_arith.md) |
| lowprec_fp | FP16/BF16/E5M2/E4M3-OCP/FNUZ classifier, noncomp, cast funnel, widening FMA, stochastic rounding | [lowprec_fp.md](lowprec_fp.md) |
| dotprod | int dot4/dot2 ss/uu/su, fused E4M3->FP32 dot | [dotprod.md](dotprod.md) |
| systolic | weight-stationary and output-stationary int8 tiles, valid-only | [systolic.md](systolic.md) |
| gf | GF(2^m) mul/inv, AES S-box, GHASH | [gf.md](gf.md) |
| ntt | Kyber/Dilithium NTT, Montgomery/Barrett | [ntt.md](ntt.md) |
| rs | Reed-Solomon encode/decode, erasure matrix codec | [rs.md](rs.md) |
| bcd_complex | BCD double-dabble/add/sub, complex Q arithmetic | [bcd_complex.md](bcd_complex.md) |
| posit | posit8/16/32 + quire | [posit.md](posit.md) |

## License table

Crate default: dual MIT OR Apache-2.0. Translated files stay under their original
license at file level with attribution retained; the blanket crate license does not
overclaim them, and no MIT grant is claimed for translated files. Copying a file
copies its header obligations. The file header wins over this table.

| Source file | Origin | SPDX (file level) |
|---|---|---|
| `src/lib.rs` (core), `src/pipeline.rs` | authored | MIT OR Apache-2.0 |
| `src/elastic.rs` | PULP common_cells registers, stream fork and static join; LiteX stream pipes | Apache-2.0 (SHL-0.51 election) for PULP parts; BSD-2-Clause for LiteX part |
| `src/sync_fifo.rs` | Amaranth SyncFIFO | BSD-2-Clause |
| `src/fifo_flagship.rs` | PULP common_cells FIFO; OpenTitan prim | Apache-2.0 (SHL-0.51 election / SPDX) |
| `src/arbiters.rs` | Chisel util; PULP common_cells; OpenTitan prim | Apache-2.0 (SHL-0.51 election for PULP part) |
| `src/packet.rs`, `src/gearbox.rs` | LiteX stream | BSD-2-Clause |
| `src/counters.rs` | PULP common_cells counters/trip counter; Chisel util Counter | Apache-2.0 (SHL-0.51 election for PULP part) |
| `src/lfsr.rs` | OpenTitan prim_lfsr | Apache-2.0 |
| `src/replacement.rs` | Rocket Chip replacement/ReorderQueue | BSD-3-Clause (Berkeley) + Apache-2.0 (SiFive), both notices retained |
| `src/helpers.rs` | Chisel util; Migen genlib; OpenTitan prim | Apache-2.0 / BSD-2-Clause (mixed, split in doc) |
| `src/crc_ecc.rs` | Amaranth CRC; PULP common_cells ECC | BSD-2-Clause (CRC) + Apache-2.0 via SHL-0.51 election (ECC) |
| `src/bitmanip.rs` | RISC-V Zbb/Zbkb/Zbc/Zbs semantics; PULP cc_lzc; Chisel Log2 | Apache-2.0 (SHL-0.51 election) |
| `src/saturating.rs` | authored from censused shapes | Apache-2.0 |
| `src/crypto_rounds.rs` | RISC-V Zk semantics, authored | Apache-2.0 |
| `src/crypto_cores.rs` | FIPS-197 / FIPS 180-4, secworks AES and SHA-256 controller behavior (no RTL copied) | Apache-2.0; BSD-2-Clause notices retained for both references |
| `src/m_unit.rs` | CVA6 multiplier/serdiv | SHL-0.51 with Apache-2.0 election; redistributed Apache-2.0, no MIT |
| `src/fp_foundation.rs`, `src/fp_addmul.rs` | FPnew | Apache-2.0 via SHL-0.51 election, no MIT |
| `src/fp_divsqrt.rs` | authored recurrence, FPnew wrapper contract shape | MIT OR Apache-2.0 |
| `src/ram.rs` | prim_ram / tc_sram contracts; Amaranth transparency; cv32e40p/Ibex regfile | Apache-2.0 (SHL-0.51 election / SPDX) + BSD-2-Clause notice |
| `src/ram_rom_ecc.rs` | OpenTitan prim_rom / prim_ram_1p_adv / prim_sram_arbiter (PPC); SECDED reused from crc_ecc | Apache-2.0, no MIT |
| `src/csa_prefix.rs` | Chisel CarrySaveAdder semantics; Zaozi BrentKung interface; textbook prefix/Wallace/Dadda | Apache-2.0, no MIT |
| `src/booth.rs` | authored textbook Booth-4 | MIT OR Apache-2.0 |
| `src/chunked_mul.rs` | clean-room authored, Spinal chunked shapes only | MIT OR Apache-2.0 |
| `src/cshake_kmac.rs` | authored clean-room from NIST SP 800-185 and FIPS 202; Ratchet Keccak permutation reused | MIT OR Apache-2.0 |
| `src/rocket_alu.rs` | Rocket Chip ALU/AMOALU | Apache-2.0 (SiFive Apache / Berkeley BSD-3 dual upstream), no MIT |
| `src/cordic.rs` | authored textbook CORDIC | MIT OR Apache-2.0 |
| `src/fir.rs` | authored textbook FIR | MIT OR Apache-2.0 |
| `src/keccak.rs` | authored from FIPS 202 | MIT OR Apache-2.0 |
| `src/const_arith.rs` | authored textbook CSD/magic division, clean-room | MIT OR Apache-2.0 |
| `src/lowprec_fp.rs` | FPnew structure SHL-0.51 Apache election; E4M3/FNUZ policy + stochastic authored | Apache-2.0, no MIT |
| `src/dotprod.rs` | PULP CV32E40P dotp, pulp-cvfpu sdotp shape, SHL-0.51 Apache election | Apache-2.0, no MIT |
| `src/systolic.rs` | Gemmini WS dataflow re-derived | BSD-3-Clause |
| `src/gf.rs` | authored FIPS-197/SP 800-38D | MIT OR Apache-2.0 |
| `src/ntt.rs` | pq-crystals kyber/dilithium ref, CC0-or-Apache | Apache-2.0 elected, no MIT |
| `src/rs.rs` | ISA-L erasure form BSD-3; decoder textbook | MIT OR Apache-2.0 |
| `src/bcd_complex.rs` | clean-room textbook | Apache-2.0 |
| `src/posit.rs` | posit standard / SoftPosit reference | BSD-3-Clause |
| `src/ram_banked.rs` | authored compositions after PULP axi/common_cells banking, prim tiling, CVA6 FPGA regfile, OpenRAM/sky130 macro shape | no explicit SPDX line in header; SHL-0.51 Apache-2.0-election / Apache-2.0 / BSD-3-Clause sources listed there, no MIT claimed |

Obligations when copying: Apache-2.0 — retain license/attribution notices, state
changes; BSD-2/3-Clause — retain copyright, conditions, disclaimer (BSD-3 also
non-endorsement); SHL-0.51 election files are redistributed under Apache-2.0 terms
as elected in their headers.
