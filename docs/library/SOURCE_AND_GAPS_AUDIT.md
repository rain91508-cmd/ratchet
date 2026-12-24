# Ratchet stdlib provenance and gap audit

## Main conclusion

The audit covers all 39 requested Ratchet stdlib families; no family audit failed. Ratchet is a deliberately mixed-source library: some modules are direct semantic ports of upstream RTL/HDL, some are adapted decompositions or interface-preserving re-expressions, and many are clean-room/authored implementations guided by standards, papers, or catalog shape references. Recent additions include PULP stream fork/static join, LiteX packetizer/depacketizer, secworks-style iterative AES/SHA-224/256 cores, cSHAKE/KMAC, a programmable trip counter, and a focused output-stationary systolic tile. Remaining candidates include selected arithmetic/crypto extensions and—newly compared against GRLIB and PULP AXI—memory-mapped bus and peripheral components. Ratchet has no AHB, APB, AXI, or AXI-Lite fabric or bus-attached peripheral layer; it already covers many lower-level FIFOs, buffers, gearboxes, memories, counters, and datapaths. Many apparent gaps are already covered, tied to multi-clock or technology-specific semantics, or duplicative.

## Source landscape

**Direct translations.** The clearest direct ports are `sync_fifo` from Amaranth `SyncFIFO`/`SyncFIFOBuffered` [1], `fifo_flagship` from PULP `cc_fifo`/`cc_stream_fifo` and OpenTitan synchronous FIFO primitives [2][3], `packet` from LiteX packet and Migen FIFO/round-robin units [4][5], `gearbox` from LiteX stream conversion blocks [4], `lfsr` from OpenTitan `prim_lfsr` [6], `replacement` from Rocket Chip replacement/CAM structures [7][8], `ntt` from Kyber and Dilithium reference NTT/reduction code [9][10], and selected arithmetic/control portions of `arbiters`, `counters`, `m_unit`, `rocket_alu`, and `ram_rom_ecc`. These files retain or document upstream license boundaries rather than being treated as automatically covered by the crate-wide default.

**Adapted translations and structural decompositions.** `elastic` re-expresses PULP common_cells and LiteX stream registers/pipes [11][12]. `helpers`, `bitmanip`, `crc_ecc`, `ram`, `ram_rom_ecc`, `fp_foundation`, `fp_addmul`, `lowprec_fp`, `dotprod`, `m_unit`, and related families adapt contracts, algorithms, or structural shapes to Ratchet’s call/clock model. The adaptation is material where Ratchet changes ready-waveform behavior, removes CDC or vendor-specific interfaces, replaces a pipeline with pure helpers, or corrects/defines behavior beyond the upstream contract. Such files still require source-specific license review when the implementation is derivative of upstream code.

**Clean-room/authored work and standards/reference-only use.** `core`, `pipeline`, `fir`, `keccak`, `cordic`, `booth`, `chunked_mul`, `const_arith`, `saturating`, `posit`, `systolic`, `gf`, `bcd_complex`, `fp_divsqrt`, `csa_prefix`, and substantial portions of `crypto_rounds`, `rs`, `ram_banked`, and `bitmanip` are described as authored or clean-room. Standards, papers, independent golden models, and external implementations used for validation are not additional implementation provenance. Examples include NIST FIPS 197/180-4/202 [13][14][15], RISC-V specifications [16], the Posit Standard [17], and independent Python/hash or mathematical goldens. This distinction matters: a behavioral reference does not by itself import an upstream source-code license, while a translated or adapted file does.

## Block availability across the audited sources

This table summarizes the kinds of reusable blocks present in each source project examined, then compares them with Ratchet’s current library. “Covered” means Ratchet has a documented counterpart; it does not imply identical interface or timing. GRLIB availability refers to the official GPL distribution catalogue for version 2026.3, not to every optional processor bundle [31][32][33].

| Source | Block types available there | Ratchet availability / gap |
|---|---|---|
| **Ratchet stdlib** ([catalog](README.md)) | Queues, FIFOs, elastic stages including stream fork/static join, arbiters, packet FIFO/dispatcher/Packetizer/Depacketizer, gearbox; counters including trip counter; LFSR, replacement/CAM; CRC/ECC; RAM/ROM; integer and FP arithmetic, DSP, crypto rounds and iterative AES/SHA-224/256, Keccak/cSHAKE/KMAC, GF/NTT/RS, WS/OS systolic tiles, posit. | Baseline: broad datapath and single-clock stream coverage; no AMBA/AXI bus fabric or general bus-attached UART/timer/interrupt layer. |
| **GRLIB GPL** [31][32][33] | LEON3, LEON5, NOEL-V; AHB/APB controllers and bridges; AXI bridges and AXI-Stream buffer/gearbox; RAM/ROM/memory controllers; timers, interrupt controller, DMA, UART, I2C, SPI, CAN and other selected peripherals. | No processor cores, AMBA buses, AXI endpoints, or mapped peripherals. Existing RAM, counter, buffer, and gearbox families cover underlying mechanisms, not GRLIB-style bus interfaces. |
| **PULP common_cells** [2][11][18][38] | Synchronous FIFOs and stream FIFOs, elastic registers, arbiters, counters, ECC and stream fork/join primitives. | `StreamForkCL` and static `StreamJoinCL` are implemented; dynamic join and some family-specific details remain distinct gaps. |
| **PULP AXI** [34][35][36] | AXI4 and AXI4-Lite fabrics, mux/demux/crossbar, channel FIFOs, width/ID converters, protocol bridges, clock-domain crossing, and AXI-Lite registers. | No memory-mapped bus or AXI channel types today. The register bank is a contained first endpoint; full crossbars and CDC are larger additions. |
| **OpenTitan** [3][6][30] | Synchronous FIFO, arbiters, LFSR, ROM/RAM and ECC, GF multiplier, plus security-oriented memory primitives. | FIFO, arbiter, LFSR, ECC/RAM, and GF coverage exists; a secure scrambling RAM remains a specialized gap. |
| **LiteX** [4][12] | Ready/valid stream pipelines, packet FIFO/arbitration, packetizer/depacketizer, and stream width conversion/gearboxes. | Packetizer/depacketizer, buffers, packet FIFO/arbitration, and pack/up-convert are covered; down-convert/`Unpack` remains absent. |
| **Migen** [5] | FIFO generators, round-robin arbitration, and HDL-generation helpers. | The useful FIFO/arbitration/helper classes are already represented; no clear non-overlapping block was selected. |
| **Chisel util** ([family notes](arbiters.md), [counters](counters.md), [CSA](csa_prefix.md)) | Fixed/round-robin and locking arbiters, counters, carry-save arithmetic, and common bit/selection helpers. | Most audited units are covered; `MuxLookup`-style selection is a smaller possible helper gap. |
| **Rocket Chip** [7][8] | RISC-V ALU/AMO/load-store generation, replacement policies, and reorder-queue/CAM structures. | ALU, AMO, load/store helpers, PLRU/LRU and CAM are covered; random replacement remains a small gap. |
| **Amaranth** [1] | Synchronous FIFOs and a parameterized CRC catalogue. | FIFO and generic CRC processing are present; a named CRC-32C/Castagnoli alias is a small catalog gap. |
| **CVA6 / CV32E40P** ([M unit](m_unit.md), [RAM](ram.md), [dot product](dotprod.md)) | Multiplier/divider units, register-file/memory shapes, and packed integer dot-product operations. | The main M-unit and memory forms plus several dot products are covered; packed complex-halfword dot mode is a possible extension. |
| **FPnew / CVFPU** [24] | Multi-format floating-point classify/convert and add/multiply/FMA datapaths, including low-precision formats. | Foundation, FP add/mul/FMA, div/sqrt, and low-precision conversions exist; same-format FP8 arithmetic remains a gap. |
| **Gemmini** [25] | Systolic PE/tile/mesh dataflows, including output-stationary support, plus transposer and accelerator integration. | Ratchet has weight-stationary and focused signed-int8 output-stationary tiles; dual-dataflow control, transposer and accumulator-memory components are not covered. |
| **secworks** [19][20][21][29] | Clocked AES, SHA-256/SHA-512, and GCM/GHASH-oriented blocks. | Ratchet has iterative AES-128/256 and SHA-224/256 block cores plus pure GHASH; SHA-512 and GCM-specific blocks remain outside the current scope. |
| **Intel ISA-L** [26] | Reed–Solomon erasure-code and parity APIs optimized for blocks/vectors. | Pure symbol-level RS and matrix recovery exist; a streaming/block-vector API is absent. |
| **Kyber / Dilithium references** [9][10] | NTT/reduction, CBD sampling, and scheme-specific rounding/hint operations. | NTT is covered; CBD sampling and Dilithium rounding/hints are not. |
| **FloPoCo** ([CORDIC notes](cordic.md), [constant arithmetic](const_arith.md)) | Generated arithmetic operators, including CORDIC and fixed-point/FP operations. | CORDIC and constant multiply/divide are covered; `Fix3DNorm` remains a lower-confidence candidate because the current source path was not confirmed. |
| **SoftPosit** [27] | Posit encode/decode and arithmetic including division, square root, FMA and quire-related operations. | Ratchet has clean-room posit add/sub/mul and quire support; division, square root, and FMA are gaps. |
| **NIST, RISC-V, OCP and Posit standards** [13][14][15][16][17][37] | Normative semantics and format definitions, not an IP-block catalogue. | Used as behavioral references; they are not implementation-source repositories. |

## GRLIB GPL availability and fit

The current official manuals identify the GPL distribution as the open-source GRLIB version under GNU GPL. Its 2026.3 catalogue includes LEON3, LEON5 and NOEL-V plus selected peripherals; FT variants and several advanced IP blocks are not in that tier. A “GPL: Yes” catalogue entry means the IP is available in that distribution, not necessarily included in every processor configuration: the selected distribution, processor configuration, and add-ons determine the delivered set [31][32][33].

| GRLIB block type | Examples marked GPL-available in the 2026.3 core catalogue | Ratchet comparison |
|---|---|---|
| Processor cores | LEON3, LEON5, NOEL-V; selected debug/subsystem support. | No processor core in Ratchet stdlib. Fault-tolerant variants are not part of the GPL tier. |
| Bus and bridges | `AHBCTRL`, `APBCTRL`, `AHB2AXIB`, `AXI2AHB`, `AHBM2AXI`, `AXI4_RESIZE`, `AXIS_BUFFER`, `AXIS_GEARBOX`. | No AHB/APB/AXI bus or bridge. `AXIS_BUFFER` and `AXIS_GEARBOX` overlap existing elastic-buffer and gearbox capabilities. |
| Memories and controllers | `AHBRAM`, `AHBDPRAM`, `AHBROM`, `REGFILE_3P`, `SYNCRAM` variants, `MCTRL`, `SDCTRL`, `SRCTRL`, `DDRSPA`, `DDR2SPA`, `SPIMCTRL`. | Generic RAM/ROM/regfile and banked-memory models exist; no GRLIB-compatible bus wrapper. Several FT/EDAC memory cores are outside GPL. |
| Timers, interrupts and control | `GPTIMER`, `IRQMP`, `GRDMAC2`, `AHBSTAT`. | Counters exist, but no memory-mapped timer, interrupt controller or DMA controller. Some specialized/deprecated timers and watchdog functions are not GPL-listed. |
| Serial and I/O peripherals | `AHBUART`, `APBUART`, `I2C2AHB`, `I2CMST`, `I2CSLV`, `APBPS2`, `CAN_OC`. | No UART/I2C/SPI/CAN or bus-connected peripheral models. Several high-speed/fault-tolerant interfaces are not GPL-listed. |

### Bus and peripheral candidates, ranked

The ranking favors a useful, single-clock component with a bounded interface, then the infrastructure needed to compose larger systems. GRLIB source files are GPL-licensed; do not copy or translate them into Ratchet’s dual MIT/Apache-2.0 library as if the crate license covered them. A GRLIB-inspired implementation would need a deliberate licensing decision or a clean-room implementation from the applicable protocol contract [31][32][33].

| Rank | Candidate | Why it adds value | Portability, overlap and license |
|---|---|---|---|
| 1 | **AXI4-Lite register bank** (`axi_lite_regs`, PULP AXI) | A compact, widely useful control/status endpoint; supports byte strobes, read-only bytes, reset values, and access protection. Ratchet has no memory-mapped bus endpoint. | Moderate: preserve independent AW/W arrival, read/write independence, response backpressure and register-write conflicts. Upstream is SHL-0.51; retain the source notice and verify the exact election/file terms [34][35][36]. |
| 2 | **APB register peripheral plus a timer** (GRLIB `GPTIMER` as behavior reference) | Establishes a simple low-speed peripheral pattern that can be reused for counters, UART configuration and interrupt status. Ratchet has counters but no register-mapped peripherals. | Moderate: model APB setup/access phases and wait states. GRLIB implementation is GPL; implement independently or isolate/relicense deliberately [31][32]. |
| 3 | **AHB-to-APB bridge / APB controller** (`APBCTRL`) | Connects many low-speed peripherals behind a standard bus and fills a system-level gap rather than adding another isolated datapath. | Medium-high: address decode, select vectors, response muxing, wait states and GRLIB Plug&Play sideband behavior. GRLIB source is GPL; Ratchet arbiters alone do not implement this contract [31][32]. |
| 4 | **AHB controller** (`AHBCTRL`) | Adds multi-master arbitration, bus multiplexing, decode and error responses; useful for SoC-level models. | High: burst timing, fixed/RR arbitration and Plug&Play sidebands. GRLIB’s GPL source should not be directly folded into the default-licensed stdlib [31][32]. |
| 5 | **UART and interrupt-controller peripherals** (`APBUART`/`AHBUART`, `IRQMP`) | Valuable reusable I/O and interrupt models once a bus/register contract exists. | Medium-high: serial timing, interrupt priority/routing, register semantics and reset behavior. Keep bus-independent core behavior separable; GRLIB source is GPL [31][32]. |

Do not port GRLIB `AXIS_BUFFER` or `AXIS_GEARBOX` as new families without finding a missing contract: Ratchet already has elastic buffer variants and arbitrary-ratio width conversion. The strongest immediate choice for a direct upstream-derived block remains the PULP AXI-Lite register bank; for a GRLIB-focused line, start with an independently implemented APB peripheral contract and a small timer rather than copying GPL RTL.

## Compact provenance inventory

| Family | Provenance summary | Defensible gap status |
|---|---|---|
| `core` | Ratchet-authored queues, pipes, arbiter, stages, and testbench helpers; no upstream waveform claimed. | None; existing primitives are complete for the documented contract. |
| `pipeline` | Clean-room/authored end-to-end 3-stage example; LiteX stream was only a nearby catalog comparison. | None; generic overlaps are already in `core`/`elastic`/`packet`. |
| `elastic` | Adapted PULP common_cells and LiteX stream registers/pipes. | Dynamic join remains distinct; lower: `StreamFilterCL`, `StreamThrottleCL`. Static `StreamJoinCL` is not the dynamic form. |
| `sync_fifo` | Direct Amaranth `SyncFIFO` and `SyncFIFOBuffered`; authored golden validation. | Low: `AsyncFIFO`, `AsyncFIFOBuffered` because Ratchet lacks a multi-clock model. |
| `fifo_flagship` | Direct PULP FIFO and OpenTitan synchronous FIFO translations. | Low: optimal depth wrapper; CDC FIFO families are catalog gaps but poor current CL fits. |
| `arbiters` | Direct/adapted Chisel, PULP, and OpenTitan arbiter semantics. | None; remaining catalog variants overlap covered arbitration. |
| `packet` | Direct/adapted LiteX and Migen packet/FIFO/round-robin semantics plus authored CL machinery. | Packetizer/Depacketizer are implemented; medium: ordinary stream mux/demux/crossbar. |
| `gearbox` | Direct LiteX `Gearbox`, `Pack`, and up-converter translation. | Medium: LiteX down-converter/`Unpack`. |
| `counters` | Direct/adapted PULP counters and Chisel `Counter`; `TripCounterCL` now implements the PULP trip-counter gap. | Medium: credit/backoff; low: maximum tracker. |
| `lfsr` | Direct/adapted OpenTitan `prim_lfsr`; XAPP052 table is reference/generated data. | Medium: PRINCE scrambler/nonlinear output component. |
| `replacement` | Direct Rocket Chip replacement policies; adapted CAM branch. | Medium: `RandomReplacement`/`SeqRandom`. |
| `helpers` | Direct/adapted Chisel and Migen helpers; authored generic extensions. | Medium: `MuxLookup`; low: `Fill`/`FillInterleaved`, generic `Reverse`. |
| `crc_ecc` | Adapted Amaranth CRC and PULP ECC; authored integration/goldens. | High: CRC-32C alias; medium: CRC-64/ECMA and variants. |
| `bitmanip` | Clean-room RISC-V semantics, guided by PULP/Chisel contracts. | None; reviewed catalog items overlap helpers/bitmanip. |
| `saturating` | Clean-room fixed-point/saturation formulas; fplib, IEEE, and AFix are references. | Medium: metadata-bearing binary-point fixed-point package. |
| `crypto_rounds` | Clean-room NIST/RISC-V round semantics; secworks is structural/catalog reference. | Iterative AES-128/256 and SHA-224/256 cores are in `crypto_cores`; medium: SHA-384/512 family core. |
| `m_unit` | Direct/adapted CVA6 multiplier/divider units; independent ISA goldens. | None; catalog is covered for the stated M-unit scope. |
| `fp_foundation` | Adapted/decomposed FPnew foundation blocks plus RISC-V semantics. | Medium: packed-SIMD/multi-format foundation wrapper. |
| `fp_addmul` | Adapted/decomposed FPnew FMA shape plus authored arithmetic. | Medium: general multi-format/packed-SIMD FMA slice. |
| `fp_divsqrt` | Clean-room authored iterative IEEE datapath; FPnew/HardFloat provide shape references only. | None; adjacent catalog units are intentionally replaced/covered. |
| `rocket_alu` | Direct/adapted Rocket ALU, AMOALU, and constants; RISC-V is semantic reference. | None; neighboring Rocket subsystems are integration-specific. |
| `ram` | Clean-room RAMs with adapted OpenTitan/tc_sram/register-file contracts. | Medium: OpenTitan `prim_ram_1p_scr`. |
| `ram_rom_ecc` | Direct/adapted OpenTitan ROM/ECC/SRAM-arbiter units plus authored ROM form and reused ECC. | Medium: secure scrambling RAM. |
| `ram_banked` | Authored compositions informed by PULP, OpenTitan, CVA6, OpenRAM, and tc_sram catalogs. | None; remaining items are already covered or technology/integration-specific. |
| `csa_prefix` | Adapted Chisel/Zaozi contracts plus authored textbook compressor/prefix networks. | None; the checked reusable arithmetic catalog is covered. |
| `booth` | Clean-room/authored radix-4 Booth implementation and truncation correction. | None; no non-overlapping upstream Booth catalog item. |
| `chunked_mul` | Clean-room/authored generalized chunked multiplication; Spinal is shape census only. | None; candidate multiplication/division units overlap existing families. |
| `cordic` | Clean-room/authored Volder/Walther algorithmic implementation. | Medium: FloPoCo `Fix3DNorm`; catalog source path was not independently confirmed current. |
| `fir` | Clean-room/authored textbook FIR with independent formal twin. | None; no named upstream reusable catalog was claimed. |
| `keccak` | Clean-room FIPS 202 implementation; XKCP/Python/OpenSSL are catalog/golden references. | cSHAKE/KMAC are implemented in `cshake_kmac`; medium: TupleHash, ParallelHash, TurboSHAKE; low: KangarooTwelve. |
| `const_arith` | Clean-room textbook CSD and magic-division implementation; FloPoCo is idea/catalog reference. | Medium: `FPConstMult`; low: `FPConstDiv`. |
| `lowprec_fp` | Adapted/decomposed FPnew plus authored OCP/FNUZ/PTX-shaped policies. | High: same-format FP8 arithmetic; medium: configurable multi-format/vector wrapper. |
| `dotprod` | Adapted PULP/CV32 dot-product shape, FPnew shape reference, and authored E4M3 arithmetic. | Medium: CV32 packed complex halfword dot mode. |
| `systolic` | Gemmini-shape weight-stationary and fixed signed-int8 output-stationary tiles. | Dual-dataflow control remains absent; medium: transposer and accumulator memory. |
| `gf` | Clean-room AES/GHASH arithmetic; OpenTitan/secworks/ISA-L are shape references. | Medium: registered configurable GF multiplier; low: iterative GHASH accumulator. |
| `ntt` | Direct Kyber and Dilithium NTT/reduction translations; FIPS 203/204 are references. | Medium: Kyber CBD sampler; low: Dilithium rounding/hints. |
| `rs` | Authored decoder and adapted ISA-L matrix shape; LogikBench is a sequential reference. | High: block/vector erasure API; medium: sequential KP4 GF(2^10) codec. |
| `bcd_complex` | Clean-room/authored BCD and complex arithmetic; CMSIS/KISS FFT/Spinal are comparisons. | Medium: Q-format magnitude and complex-by-real multiply; low: vector complex dot product. |
| `posit` | Clean-room standard-derived posit arithmetic; SoftPosit is golden/reference only. | High: posit division; medium: posit sqrt and FMA; low: comparisons/conversions. |

## Strongest remaining missing reusable components

### High-value additions

1. **CRC-32C alias.** Amaranth’s `amaranth/lib/crc/catalog.py` supplies `CRC32_ISCSI`/Castagnoli [1]. Ratchet has a generic CRC engine, so this is a small catalog addition rather than a missing CRC datapath. Amaranth is BSD-2-Clause; retain its notice if adapting catalog constants.

2. **Iterative SHA-384/512 core.** secworks provides `src/rtl/sha512_core.v` [21]. Ratchet now has iterative AES-128/256 and SHA-224/256 cores; SHA-384/512 remains a separate, useful single-clock extension. Preserve BSD-2-Clause obligations if translating or copying. Keep padding and bus wrappers separate.

3. **Same-format FP8 arithmetic.** FPnew/CVFPU’s `fpnew_pkg.sv` and `fpnew_fma_multi.sv` [24] expose ADD/MUL/FMA across FP8 policies. Ratchet’s low-precision family has classification, casts, and widening FMA, but no same-format E4M3/E5M2 OCP/FNUZ arithmetic. Special-value policy and flags must be explicit. FPnew is SHL-0.51 with Apache election; no MIT grant should be inferred.

4. **Output-stationary systolic extensions.** Ratchet now has a focused fixed signed-int8 OS tile as well as WS. Gemmini’s dual-dataflow controls, transposer, accumulator memory, and accelerator integration remain distinct larger components [25]; do not imply full Gemmini coverage. Gemmini is BSD-3-Clause.

5. **Block/vector Reed–Solomon API.** ISA-L `include/erasure_code.h` and `erasure_code/ec_base.c` [26] define whole-block, multi-output, coefficient-table, and incremental parity APIs absent from Ratchet’s `[u8; K]` symbol helpers. The mathematics is portable, but practical implementations need staged/iterative processing. ISA-L is BSD-3-Clause.

### Medium-value additions

* **Down-converter/`Unpack`** from LiteX `stream.py`: the inverse of the currently covered up-converter, with packet ordering and backpressure [4].
* **RandomReplacement/SeqRandom** from Rocket Chip `Replacement.scala`: a miss-gated random victim policy, distinct from LRU/PLRU [7]. The file carries Berkeley BSD-3-Clause-style and SiFive Apache notices.
* **Posit division, sqrt, and FMA** from SoftPosit `src/p16_div.c`, `src/p16_sqrt.c`, and `src/p16_mulAdd.c` [27]. These are clear arithmetic omissions, but source reuse also raises SoftFloat-derived notice obligations.
* **Kyber CBD sampler and Dilithium rounding/hints** from `ref/cbd.c` and `ref/rounding.c` [9][10]. These are useful adjacent pure helpers, but scheme-specific and lower priority than core NTT functionality.
* **Registered GF multiplier** from OpenTitan `prim_gf_mult.sv` and iterative GHASH from secworks `gcm_ghash.v` [28][29]. Both are genuine stateful gaps; GHASH is lower priority because pure GHASH already exists and the upstream project warns its implementation is incomplete.
* **Secure scrambling RAM** from OpenTitan `prim_ram_1p_scr.sv` [30]. It is meaningful but security-sensitive and should not be presented as security-equivalent without dedicated review.

## Poor fits, duplicates, and intentionally unclaimed gaps

The audit intentionally does **not** turn every upstream catalog entry into a recommendation. Async FIFOs and CDC FIFOs are real gaps, but Ratchet currently has no independent-clock/CDC contract; a synchronous approximation would not be faithful. LiteX transformers and generic pipeline helpers overlap `core`, `elastic`, `packet`, and `gearbox`. Arbiter variants in Chisel, PULP, and OpenTitan are already covered or materially overlap. The same exclusion applies to ordinary FP add/mul/FMA, division/sqrt, RAM banking/tiling, ECC/parity, integer constant multiply/divide, and generic bit/one-hot utilities.

Technology- and integration-specific units are also poor stdlib candidates without a larger contract: Gemmini DMA and TileLink-facing infrastructure, Rocket frontend/CSR/TLB/cache subsystems, physical SRAM macro implementations, and vendor-specific FPnew pipeline/NaN-boxing wrappers. They may be valuable in an integration repository, but they are not defensible single-clock Ratchet stdlib additions based on the verified evidence.

Two evidence caveats should remain visible. The `cordic` Fix3DNorm recommendation comes from the official FloPoCo catalog, but the checked current GitLab path did not expose the named source file; it is catalog evidence rather than confirmed current implementation evidence. The `dotprod` FPnew SDOTP provenance cites a historical `fpnew_sdotp_multi.sv` shape that was not present in the current CVFPU develop tree; it supports the documented shape comparison, not a claim about a current file.

## Source-license review flags

1. **Do not apply the crate-wide MIT OR Apache-2.0 license to translated files automatically.** The audit identifies BSD-2-Clause (Amaranth, LiteX, Migen, secworks, CMSIS, ISA-L), BSD-3-Clause (Gemmini, Rocket Berkeley notices, SoftPosit portions), Apache-2.0 (OpenTitan, Chisel), SHL-0.51 with Apache election (PULP, FPnew, CVA6, CV32E40P), and mixed Rocket notices. Retain copyright, license, conditions, disclaimers, non-endorsement language, and modified-file notices as applicable.

2. **Mixed-source files need component/file-level review.** `helpers`, `lowprec_fp`, `dotprod`, `crc_ecc`, `ram_rom_ecc`, `m_unit`, and related files combine translated/adapted material with authored additions. The strictest verified source obligation governs copied/derived portions; authored code does not erase it.

3. **SHL-0.51 election language must be recorded accurately.** PULP/FPnew/CVA6-derived records document an Apache-2.0 election, not an original MIT grant. Future source-derived additions should retain upstream attribution and state the election/change boundary.

4. **Reference standards are not source-code grants.** NIST, RISC-V, IEEE, OCP, and Posit documents are cited as semantic references. Do not copy substantial specification text or tables without reviewing the applicable attribution/open-license terms. XAPP052-derived LFSR coefficient data and FloPoCo generated-code terms deserve separate legal review if redistributed verbatim.

5. **XKCP and SoftPosit require file-specific checks.** XKCP is generally CC0/public-domain oriented but explicitly has exceptions. SoftPosit files may include SoftFloat-derived notices in addition to BSD-3-Clause. Review the exact file header before copying.

## References

[1] Amaranth HDL, “FIFO and CRC library,” source/catalog: https://raw.githubusercontent.com/amaranth-lang/amaranth/main/amaranth/lib/fifo.py and https://raw.githubusercontent.com/amaranth-lang/amaranth/main/amaranth/lib/crc/catalog.py; license: https://raw.githubusercontent.com/amaranth-lang/amaranth/main/LICENSE.txt.

[2] PULP common_cells, “`cc_fifo.sv` / `cc_stream_fifo.sv`,” pinned sources: https://raw.githubusercontent.com/pulp-platform/common_cells/7bc4cf929b4140a340bc485cd39cb821e8fac9ed/src/cc_fifo.sv and https://raw.githubusercontent.com/pulp-platform/common_cells/7bc4cf929b4140a340bc485cd39cb821e8fac9ed/src/cc_stream_fifo.sv.

[3] lowRISC OpenTitan, “`prim_fifo_sync.sv`,” pinned source: https://raw.githubusercontent.com/lowRISC/opentitan/f23c56c786f4fa53ddcfa3e4bf976edbf3dcc7f7/hw/ip/prim/rtl/prim_fifo_sync.sv.

[4] LiteX, “Stream and packet interconnects,” pinned source: https://raw.githubusercontent.com/enjoy-digital/litex/0795032fce382837c6c8b27ab08e0ea2bf26ecea/litex/soc/interconnect/stream.py and https://raw.githubusercontent.com/enjoy-digital/litex/0795032fce382837c6c8b27ab08e0ea2bf26ecea/litex/soc/interconnect/packet.py.

[5] Migen, “Round-robin and FIFO generators,” pinned sources: https://raw.githubusercontent.com/m-labs/migen/e19524c963a8342952840983047557707fbe0b6a/migen/genlib/roundrobin.py and https://raw.githubusercontent.com/m-labs/migen/e19524c963a8342952840983047557707fbe0b6a/migen/genlib/fifo.py.

[6] lowRISC OpenTitan, “`prim_lfsr.sv`,” pinned source: https://raw.githubusercontent.com/lowRISC/opentitan/f23c56c786f4fa53ddcfa3e4bf976edbf3dcc7f7/hw/ip/prim/rtl/prim_lfsr.sv.

[7] Rocket Chip, “`Replacement.scala`,” pinned source: https://raw.githubusercontent.com/chipsalliance/rocket-chip/052ab7b5bfc43d21022399bdb3561874286a3eaa/src/main/scala/util/Replacement.scala.

[8] Rocket Chip, “`ReorderQueue.scala`,” pinned source: https://raw.githubusercontent.com/chipsalliance/rocket-chip/052ab7b5bfc43d21022399bdb3561874286a3eaa/src/main/scala/util/ReorderQueue.scala.

[9] pq-crystals Kyber, “Reference NTT and CBD implementation,” sources: https://raw.githubusercontent.com/pq-crystals/kyber/main/ref/ntt.c and https://raw.githubusercontent.com/pq-crystals/kyber/main/ref/cbd.c.

[10] pq-crystals Dilithium, “Reference NTT and rounding implementation,” sources: https://raw.githubusercontent.com/pq-crystals/dilithium/master/ref/ntt.c and https://raw.githubusercontent.com/pq-crystals/dilithium/master/ref/rounding.c.

[11] PULP common_cells, “Stream fork/join,” sources: https://raw.githubusercontent.com/pulp-platform/common_cells/7bc4cf929b4140a340bc485cd39cb821e8fac9ed/src/cc_stream_fork.sv and https://raw.githubusercontent.com/pulp-platform/common_cells/7bc4cf929b4140a340bc485cd39cb821e8fac9ed/src/cc_stream_join.sv.

[12] LiteX, “Streams wiki,” https://github.com/enjoy-digital/litex/wiki/Streams.

[13] NIST, “Advanced Encryption Standard (AES), FIPS 197,” https://csrc.nist.gov/pubs/fips/197/final.

[14] NIST, “Secure Hash Standard, FIPS 180-4,” https://csrc.nist.gov/pubs/fips/180-4/upd1/final.

[15] NIST, “SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions, FIPS 202,” https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf.

[16] RISC-V International, “Unprivileged ISA Manual, Bit Manipulation Extensions,” https://docs.riscv.org/reference/isa/v20260120/unpriv/b-st-ext.html.

[17] Posit Working Group, “Posit Standard 2022,” https://posithub.org/docs/posit_standard-2.pdf.

[18] PULP common_cells, “`cc_trip_counter.sv`,” https://raw.githubusercontent.com/pulp-platform/common_cells/master/src/cc_trip_counter.sv.

[19] secworks, “AES core,” sources: https://github.com/secworks/aes/blob/master/src/rtl/aes_core.v and license: https://github.com/secworks/aes/blob/master/LICENSE.

[20] secworks, “SHA-256 core,” source: https://github.com/secworks/sha256/blob/master/src/rtl/sha256_core.v and license: https://github.com/secworks/sha256/blob/master/LICENSE.

[21] secworks, “SHA-512 core,” source: https://github.com/secworks/sha512/blob/master/src/rtl/sha512_core.v and license: https://github.com/secworks/sha512/blob/master/LICENSE.

[22] NIST, “The SP 800-185 standard,” https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-185.pdf.

[23] XKCP, “SP800-185 implementation catalog/header,” https://raw.githubusercontent.com/XKCP/XKCP/master/lib/high/Keccak/SP800-185/SP800-185.h.

[24] CVFPU/FPnew, “Multi-format FMA and package catalog,” sources: https://github.com/openhwfoundation/cvfpu/blob/develop/src/fpnew_pkg.sv and https://github.com/openhwfoundation/cvfpu/blob/develop/src/fpnew_fma_multi.sv.

[25] Gemmini, “PE, Tile, Mesh, and Transposer,” sources: https://raw.githubusercontent.com/ucb-bar/gemmini/master/src/main/scala/gemmini/PE.scala, https://raw.githubusercontent.com/ucb-bar/gemmini/master/src/main/scala/gemmini/Tile.scala, https://raw.githubusercontent.com/ucb-bar/gemmini/master/src/main/scala/gemmini/Mesh.scala, and https://raw.githubusercontent.com/ucb-bar/gemmini/master/src/main/scala/gemmini/Transposer.scala.

[26] Intel ISA-L, “Erasure Code Functions,” header/source: https://github.com/intel/isa-l/blob/master/include/erasure_code.h and https://github.com/intel/isa-l/blob/master/erasure_code/ec_base.c.

[27] HPCC-UNUM SoftPosit, “Posit arithmetic sources,” representative files: https://github.com/HPCC-UNUM/SoftPosit/blob/master/src/p16_div.c, https://github.com/HPCC-UNUM/SoftPosit/blob/master/src/p16_sqrt.c, and https://github.com/HPCC-UNUM/SoftPosit/blob/master/src/p16_mulAdd.c.

[28] lowRISC OpenTitan, “`prim_gf_mult.sv`,” https://raw.githubusercontent.com/lowRISC/opentitan/master/hw/ip/prim/rtl/prim_gf_mult.sv.

[29] secworks, “`gcm_ghash.v`,” https://raw.githubusercontent.com/secworks/gcm/master/src/rtl/gcm_ghash.v.

[30] lowRISC OpenTitan, “`prim_ram_1p_scr.sv`,” https://raw.githubusercontent.com/lowRISC/opentitan/f23c56c786f4fa53ddcfa3e4bf976edbf3dcc7f7/hw/ip/prim/rtl/prim_ram_1p_scr.sv.

[31] Frontgrade Gaisler, “GRLIB IP Library User’s Manual,” version 2026.3 (October 2026), https://download.gaisler.com/products/GRLIB/doc/grlib.pdf.

[32] Frontgrade Gaisler, “GRLIB IP Core User’s Manual,” version 2026.3 (October 2026), https://download.gaisler.com/products/GRLIB/doc/grip.pdf.

[33] Frontgrade Gaisler, “Download GRLIB,” official GPL source distribution and license information, https://www.gaisler.com/grlib-ip-library.

[34] PULP Platform, “AXI SystemVerilog Modules for High-Performance On-Chip Communication,” project README and module list, https://github.com/pulp-platform/axi/blob/master/README.md.

[35] PULP Platform, “AXI module documentation,” AXI4 / AXI4-Lite component catalog, https://pulp-platform.github.io/axi/.

[36] PULP Platform, “`axi_lite_regs.sv`,” register-bank behavior and Solderpad license header, https://raw.githubusercontent.com/pulp-platform/axi/master/src/axi_lite_regs.sv.

[37] Open Compute Project, “OCP 8-bit Floating Point Specification (OFP8), Revision 1.0,” https://www.opencompute.org/documents/ocp-8-bit-floating-point-specification-ofp8-revision-1-0-2023-12-01-pdf-1.

[38] PULP common_cells, “Common Cells Repository,” module catalog and SHL-0.51 license, https://github.com/pulp-platform/common_cells/blob/master/README.md.
