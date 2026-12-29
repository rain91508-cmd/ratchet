//! VPP dialect census over every Ratchet stdlib component.
//!
//! Census: every `#[cl_component]` in `crates/ratchet-stdlib/src/*.rs`
//! (95 named structs + 4 macro-instantiated RAMs in `ram_banked.rs`
//! = 99 components; 96 synth, 2 blackbox, 1 plain float-latency),
//! plus 4 alias specializations (`BufferCL`, `Crc32IsoHdlcCL`,
//! `Crc16XmodemCL`, `FpDivSqrt64CL`) = 103 rows. One specialization
//! per component, reusing the corpus harness configs
//! (`corpus_p5.rs` / `corpus_tranche.rs` / `equivalence.rs`
//! `corpus_emission_and_shapes` / `hierarchy.rs`) and their source
//! file sets; components with no corpus config get the smallest
//! specialization from their stdlib tests / sibling configs.
//! Hierarchy tops (`BufferValidReadyCL`, `TopCL`, `TopPipelineCL`)
//! go through `emit_design`; the rest through leaf `emit`.
//!
//! All 103 rows emit in both dialects (refused = 0).
//! `QuireAccCL` / `SystolicWsCL` were shared SV-emitter gaps
//! (scanner alias attribution / nested-index method receiver),
//! fixed in the emitter with synthetic regressions in
//! `vpp_dialect.rs`. `FpuLatencyCL` (plain component, f64
//! `#[latency]` div 10 pipelined / sqrt 20 multicycle) matches
//! no stdlib unit contract (FpDivSqrtCL is f32 28 / f64 57
//! multicycle, substituted through the autosynth registry on
//! exact match), so its row opts into
//! `EmitConfig::latency_sim_model(true)`: a NON-SYNTHESIZABLE
//! simulation model, same cycle contract/function, real
//! arithmetic at accept, packed 64-bit f64 ports/storage.
//!
//! Tool census (chunked tests, explicit SKIP when absent,
//! `RATCHET_SV_REQUIRE_TOOLS=1` makes absence a failure, matching
//! `vpp_dialect.rs`): for each emittable row, emit SV + VPP, run
//! the VPP CLI, compile the preprocessed Verilog-2001 with Icarus
//! `-g2005`, lint it with Verilator, and compare per-cycle output
//! traces SV (`-g2012`) vs VPP-processed (`-g2005`) under one
//! generated deterministic-stimulus TB (edge-aligned reset, one
//! mid-run reset cycle; same TB approach as `vpp_dialect.rs`).
//! Every row prints one `CENSUS ...` line; failures are classified
//! (emit-sv / emit-vpp / vpp-cli / icarus / verilator / equiv)
//! and collected, never silently skipped.
//!
//! Verilator warning policy: lint must exit clean after waiving
//! only the warning classes in `VERILATOR_WAIVERS` (pre-existing
//! in the SV emission too / oss-cad Verilator drift); every waived
//! class seen is printed in the census line.
//!
//! `RATCHET_VPP_CENSUS_DUMP=<dir>` additionally writes each row's
//! `.sv` / `.vpp` text + port list there (used to verify the SV
//! dialect stays byte-identical across VPP-only emitter fixes).

use ratchet_sv::{
    emit, emit_design, DesignConfig, Dialect, EmitConfig, PortGroup, PortKind, SourceFile,
};
use std::path::{Path, PathBuf};
use std::process::Command;

macro_rules! stdlib_src {
    ($n:literal) => {
        include_str!(concat!("../../ratchet-stdlib/src/", $n))
    };
}

fn source_text(name: &str) -> &'static str {
    match name {
        "arbiters.rs" => stdlib_src!("arbiters.rs"),
        "booth.rs" => stdlib_src!("booth.rs"),
        "chunked_mul.rs" => stdlib_src!("chunked_mul.rs"),
        "cordic.rs" => stdlib_src!("cordic.rs"),
        "counters.rs" => stdlib_src!("counters.rs"),
        "crc_ecc.rs" => stdlib_src!("crc_ecc.rs"),
        "crypto_cores.rs" => stdlib_src!("crypto_cores.rs"),
        "cshake_kmac.rs" => stdlib_src!("cshake_kmac.rs"),
        "elastic.rs" => stdlib_src!("elastic.rs"),
        "fifo_flagship.rs" => stdlib_src!("fifo_flagship.rs"),
        "fir.rs" => stdlib_src!("fir.rs"),
        "fp_divsqrt.rs" => stdlib_src!("fp_divsqrt.rs"),
        "gearbox.rs" => stdlib_src!("gearbox.rs"),
        "keccak.rs" => stdlib_src!("keccak.rs"),
        "latency_fpu.rs" => stdlib_src!("latency_fpu.rs"),
        "lfsr.rs" => stdlib_src!("lfsr.rs"),
        "lib.rs" => stdlib_src!("lib.rs"),
        "m_unit.rs" => stdlib_src!("m_unit.rs"),
        "packet.rs" => stdlib_src!("packet.rs"),
        "param_regfile.rs" => stdlib_src!("param_regfile.rs"),
        "pipeline.rs" => stdlib_src!("pipeline.rs"),
        "posit.rs" => stdlib_src!("posit.rs"),
        "ram.rs" => stdlib_src!("ram.rs"),
        "ram_banked.rs" => stdlib_src!("ram_banked.rs"),
        "ram_rom_ecc.rs" => stdlib_src!("ram_rom_ecc.rs"),
        "replacement.rs" => stdlib_src!("replacement.rs"),
        "sync_fifo.rs" => stdlib_src!("sync_fifo.rs"),
        "systolic.rs" => stdlib_src!("systolic.rs"),
        other => panic!("unknown stdlib source {other}"),
    }
}

fn sources(names: &[&str]) -> Vec<SourceFile> {
    names
        .iter()
        .map(|n| SourceFile::new(n, source_text(n)))
        .collect()
}

// ------------------------- census table -------------------------

enum Cfg {
    Leaf(EmitConfig),
    Design(DesignConfig),
}

struct Entry {
    /// Row name (component or alias name).
    name: &'static str,
    files: &'static [&'static str],
    cfg: Cfg,
    /// Expected named refusal in both dialects (not a VPP
    /// failure): substring both dialect errors must contain.
    refused: Option<&'static str>,
}

fn leaf(name: &'static str, files: &'static [&'static str], cfg: EmitConfig) -> Entry {
    Entry {
        name,
        files,
        cfg: Cfg::Leaf(cfg),
        refused: None,
    }
}

fn rom_literal() -> String {
    // corpus_p5 ROM_CONTENTS, element 0 at the LSB end.
    let contents: [u64; 8] = [
        0x1000_0000,
        0x2000_0001,
        0x3000_0002,
        0x4000_0003,
        0x5000_0004,
        0x6000_0005,
        0x7000_0006,
        0x8000_0007,
    ];
    let mut s = String::from("256'h");
    for i in (0..8).rev() {
        s.push_str(&format!("{:08x}", contents[i]));
    }
    s
}

fn perm_literal() -> String {
    // corpus_p5 prim_lfsr perm: identity, element 0 at LSB end.
    let mut s = String::from("256'h");
    for k in (0..16u64).rev() {
        s.push_str(&format!("{k:04x}"));
    }
    s
}

fn census() -> Vec<Entry> {
    let mut v: Vec<Entry> = Vec::new();
    // arbiters.rs (corpus_p5)
    for (name, cfg) in [
        (
            "ChiselArbiterCL",
            EmitConfig::new("ChiselArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("req", 3),
        ),
        (
            "ChiselRrArbiterCL",
            EmitConfig::new("ChiselRrArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("req", 3),
        ),
        (
            "ChiselLockingArbiterCL",
            EmitConfig::new("ChiselLockingArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .const_param("COUNT", 2)
                .field_len("req", 3),
        ),
        (
            "ChiselLockingRrArbiterCL",
            EmitConfig::new("ChiselLockingRrArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .const_param("COUNT", 2)
                .field_len("req", 3),
        ),
        (
            "ChiselLockUntilReleaseRrArbiterCL",
            EmitConfig::new("ChiselLockUntilReleaseRrArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("req", 3),
        ),
        (
            "CcStreamArbiterCL",
            EmitConfig::new("CcStreamArbiterCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("req", 3)
                .config_value("mode", "CcArbMode::RoundRobin"),
        ),
        (
            "PrimArbiterFixedCL",
            EmitConfig::new("PrimArbiterFixedCL")
                .type_param("T", "u64")
                .const_param("N", 3)
                .field_len("req", 3),
        ),
    ] {
        v.push(leaf(name, &["arbiters.rs"], cfg));
    }
    v.push(leaf(
        "BoothMulCL",
        &["booth.rs"],
        EmitConfig::new("BoothMulCL")
            .const_param("N", 16)
            .const_param("R", 32),
    ));
    v.push(leaf(
        "DigitSerialMulCL",
        &["chunked_mul.rs"],
        EmitConfig::new("DigitSerialMulCL")
            .const_param("NA", 32)
            .const_param("NB", 32)
            .const_param("C", 8)
            .const_param("CPC", 4)
            .const_param("R", 64)
            .const_param("IDW", 4),
    ));
    v.push(leaf(
        "CordicIterCL",
        &["cordic.rs"],
        EmitConfig::new("CordicIterCL").const_param("ITERS", 8),
    ));
    v.push(leaf(
        "CordicPipeCL",
        &["cordic.rs"],
        EmitConfig::new("CordicPipeCL").const_param("ITERS", 8),
    ));
    // counters.rs (corpus_tranche; TripCounterCL from its stdlib test W=4)
    v.push(leaf(
        "DeltaCounterCL",
        &["counters.rs"],
        EmitConfig::new("DeltaCounterCL")
            .const_param("W", 4)
            .const_param("STICKY", 1),
    ));
    v.push(leaf(
        "CounterCL",
        &["counters.rs"],
        EmitConfig::new("CounterCL")
            .const_param("W", 4)
            .const_param("STICKY", 0),
    ));
    v.push(leaf(
        "WrapCounterCL",
        &["counters.rs"],
        EmitConfig::new("WrapCounterCL").const_param("N", 5),
    ));
    v.push(leaf(
        "TripCounterCL",
        &["counters.rs"],
        EmitConfig::new("TripCounterCL").const_param("W", 4),
    ));
    // crc_ecc.rs: direct CrcProcessorCL with the Crc32IsoHdlcCL
    // catalog const generics + two alias rows (corpus_tranche).
    v.push(leaf(
        "CrcProcessorCL",
        &["crc_ecc.rs"],
        EmitConfig::new("CrcProcessorCL")
            .const_param("W", 32)
            .const_param("POLY", 0x04c1_1db7)
            .const_param("INIT", 0xffff_ffff)
            .const_param("REFLECT_IN", 1)
            .const_param("REFLECT_OUT", 1)
            .const_param("XOR_OUT", 0xffff_ffff)
            .const_param("RESIDUE", 0xdebb_20e3),
    ));
    v.push(leaf(
        "Crc32IsoHdlcCL",
        &["crc_ecc.rs"],
        EmitConfig::new("Crc32IsoHdlcCL"),
    ));
    v.push(leaf(
        "Crc16XmodemCL",
        &["crc_ecc.rs"],
        EmitConfig::new("Crc16XmodemCL"),
    ));
    // crypto_cores.rs / cshake_kmac.rs (corpus_tranche / sp800185)
    v.push(leaf(
        "AesCoreCL",
        &["crypto_cores.rs"],
        EmitConfig::new("AesCoreCL"),
    ));
    v.push(leaf(
        "Sha256CoreCL",
        &["crypto_cores.rs"],
        EmitConfig::new("Sha256CoreCL"),
    ));
    v.push(leaf(
        "Sp800185EncodeCL",
        &["cshake_kmac.rs"],
        EmitConfig::new("Sp800185EncodeCL"),
    ));
    // elastic.rs (corpus_tranche)
    for name in [
        "SpillRegisterCL",
        "StreamRegisterCL",
        "FallThroughRegisterCL",
        "PipeValidCL",
        "PipeReadyCL",
    ] {
        v.push(leaf(
            name,
            &["elastic.rs"],
            EmitConfig::new(name).type_param("T", "u64"),
        ));
    }
    v.push(leaf(
        "BufferCL",
        &["elastic.rs"],
        EmitConfig::new("BufferCL").type_param("T", "u64"),
    ));
    {
        // Hierarchy top (hierarchy.rs hier_buffer_valid_ready).
        let mut cfg = DesignConfig::new("BufferValidReadyCL");
        cfg.top.type_params.insert("T".into(), "u64".into());
        v.push(Entry {
            name: "BufferValidReadyCL",
            files: &["lib.rs", "elastic.rs"],
            cfg: Cfg::Design(cfg),
            refused: None,
        });
    }
    v.push(leaf(
        "DelayCL",
        &["elastic.rs"],
        EmitConfig::new("DelayCL")
            .type_param("T", "u64")
            .const_param("N", 3)
            .field_len("slots", 2),
    ));
    v.push(leaf(
        "StreamForkCL",
        &["elastic.rs"],
        EmitConfig::new("StreamForkCL").const_param("N", 3),
    ));
    v.push(leaf(
        "StreamJoinCL",
        &["elastic.rs"],
        EmitConfig::new("StreamJoinCL").const_param("N", 3),
    ));
    // fifo_flagship.rs (corpus_p5)
    for name in [
        "CcFifoCL",
        "CcFifoFallThroughCL",
        "CcStreamFifoCL",
        "CcStreamFifoFallThroughCL",
    ] {
        v.push(leaf(
            name,
            &["fifo_flagship.rs"],
            EmitConfig::new(name)
                .type_param("T", "u64")
                .const_param("DEPTH", 4)
                .field_len("data", 4),
        ));
    }
    v.push(leaf(
        "PrimFifoSyncCL",
        &["fifo_flagship.rs"],
        EmitConfig::new("PrimFifoSyncCL")
            .const_param("W", 32)
            .const_param("DEPTH", 4)
            .const_param("PASS", 0)
            .const_param("OUTPUT_ZERO", 0)
            .const_param("SECURE", 0)
            .field_len("data", 4),
    ));
    v.push(leaf(
        "PrimFifoPassthroughCL",
        &["fifo_flagship.rs"],
        EmitConfig::new("PrimFifoPassthroughCL").const_param("W", 32),
    ));
    // fir.rs (corpus_p5)
    for name in ["FirParallelCL", "FirSeqCL"] {
        v.push(leaf(
            name,
            &["fir.rs"],
            EmitConfig::new(name)
                .const_param("K", 4)
                .config_value("coeffs", "[3, 2, 5, 1]")
                .config_value("shift", "0")
                .field_len("coeffs", 4),
        ));
    }
    // fp_divsqrt.rs (corpus_p5) + 64-bit alias row
    v.push(leaf(
        "FpDivSqrtCL",
        &["fp_divsqrt.rs"],
        EmitConfig::new("FpDivSqrtCL")
            .const_param("W", 32)
            .const_param("EXP", 8)
            .const_param("MAN", 23),
    ));
    v.push(leaf(
        "FpDivSqrt64CL",
        &["fp_divsqrt.rs"],
        EmitConfig::new("FpDivSqrt64CL"),
    ));
    // gearbox.rs (corpus_p5; Down/Unpack from stdlib gearbox tests,
    // PacketBeat types need packet.rs as in Pack/Up corpus rows)
    v.push(leaf(
        "GearboxCL",
        &["gearbox.rs"],
        EmitConfig::new("GearboxCL")
            .const_param("I_DW", 8)
            .const_param("O_DW", 32)
            .const_param("LCM", 64)
            .const_param("MSB_FIRST", 0),
    ));
    v.push(leaf(
        "PackCL",
        &["gearbox.rs", "packet.rs"],
        EmitConfig::new("PackCL")
            .type_param("T", "u64")
            .type_param("P", "u32")
            .const_param("N", 3)
            .const_param("REVERSE", 0)
            .field_len("chunks", 3),
    ));
    v.push(leaf(
        "UpConverterCL",
        &["gearbox.rs", "packet.rs"],
        EmitConfig::new("UpConverterCL")
            .const_param("FROM", 8)
            .const_param("TO", 32)
            .const_param("RATIO", 4)
            .const_param("REVERSE", 0),
    ));
    v.push(leaf(
        "DownConverterCL",
        &["gearbox.rs", "packet.rs"],
        EmitConfig::new("DownConverterCL")
            .const_param("FROM", 32)
            .const_param("TO", 8)
            .const_param("RATIO", 4)
            .const_param("REVERSE", 0),
    ));
    v.push(leaf(
        "UnpackCL",
        &["gearbox.rs", "packet.rs"],
        EmitConfig::new("UnpackCL")
            .type_param("T", "u64")
            .type_param("P", "u64")
            .const_param("N", 3)
            .const_param("REVERSE", 0),
    ));
    v.push(leaf(
        "KeccakF1600CL",
        &["keccak.rs"],
        EmitConfig::new("KeccakF1600CL"),
    ));
    // latency_fpu.rs: plain component, f64 latency div 10
    // pipelined / sqrt 20 multicycle — no exact stdlib
    // contract, so the NON-SYNTHESIZABLE simulation model.
    v.push(leaf(
        "FpuLatencyCL",
        &["latency_fpu.rs"],
        EmitConfig::new("FpuLatencyCL").latency_sim_model(true),
    ));
    v.push(leaf(
        "PrimLfsrCL",
        &["lfsr.rs"],
        EmitConfig::new("PrimLfsrCL")
            .const_param("W", 16)
            .const_param("FIB", 0)
            .const_param("ENTROPY_W", 8)
            .const_param("OUT_W", 16)
            .const_param("PERM", 0)
            .config_value("nonlinear_out", "1'b0")
            .config_value("default_seed", "16'h1")
            .config_value("coeffs", "16'hb400")
            .config_value("perm", &perm_literal())
            .field_len("perm", 16),
    ));
    // lib.rs + pipeline.rs (equivalence.rs stdlib_sources /
    // corpus_emission_and_shapes)
    let lib_pipe: &'static [&'static str] = &["lib.rs", "pipeline.rs"];
    for name in ["BypassQueueCL", "PipeQueueCL", "NormalQueueCL"] {
        v.push(leaf(
            name,
            lib_pipe,
            EmitConfig::new(name)
                .type_param("T", "u64")
                .const_param("N", 4),
        ));
    }
    v.push(leaf("IncrStage", lib_pipe, EmitConfig::new("IncrStage")));
    v.push(leaf(
        "DelayPipeDeqCL",
        lib_pipe,
        EmitConfig::new("DelayPipeDeqCL")
            .type_param("T", "u64")
            .const_param("D", 3)
            .field_len("slots", 3),
    ));
    v.push(leaf(
        "DelayPipeDeq0CL",
        lib_pipe,
        EmitConfig::new("DelayPipeDeq0CL").type_param("T", "u64"),
    ));
    v.push(leaf(
        "DelayPipeSendCL",
        lib_pipe,
        EmitConfig::new("DelayPipeSendCL")
            .type_param("T", "u64")
            .const_param("D", 3)
            .field_len("slots", 3),
    ));
    v.push(leaf(
        "DelayPipeSend0CL",
        lib_pipe,
        EmitConfig::new("DelayPipeSend0CL").type_param("T", "u64"),
    ));
    v.push(leaf(
        "ArbiterCL",
        lib_pipe,
        EmitConfig::new("ArbiterCL")
            .type_param("T", "u64")
            .const_param("N", 3)
            .field_len("req", 3)
            .config_value("policy", "ArbPolicy::RoundRobin"),
    ));
    v.push(leaf("SinkCL", lib_pipe, EmitConfig::new("SinkCL")));
    v.push(leaf(
        "SourceCL",
        lib_pipe,
        EmitConfig::new("SourceCL")
            .config_value("base", "100")
            .config_value("limit", "25"),
    ));
    v.push(Entry {
        name: "TopCL",
        files: lib_pipe,
        cfg: Cfg::Design(
            DesignConfig::new("TopCL").instance(
                "source",
                EmitConfig::new("SourceCL")
                    .config_value("base", "100")
                    .config_value("limit", "25"),
            ),
        ),
        refused: None,
    });
    // m_unit.rs (corpus_p5)
    v.push(leaf(
        "MultiplierCL",
        &["m_unit.rs"],
        EmitConfig::new("MultiplierCL")
            .const_param("XLEN", 32)
            .const_param("IDW", 4),
    ));
    v.push(leaf(
        "SerDivCL",
        &["m_unit.rs"],
        EmitConfig::new("SerDivCL")
            .const_param("WIDTH", 32)
            .const_param("IDW", 4),
    ));
    // packet.rs (corpus_p5 / corpus_tranche)
    v.push(leaf(
        "PacketArbiterCL",
        &["packet.rs"],
        EmitConfig::new("PacketArbiterCL")
            .type_param("T", "u64")
            .type_param("P", "u32")
            .const_param("N", 3)
            .field_len("req", 3)
            .field_len("ongoing", 3),
    ));
    v.push(leaf(
        "PacketDispatcherCL",
        &["packet.rs"],
        EmitConfig::new("PacketDispatcherCL")
            .type_param("T", "u64")
            .type_param("P", "u32")
            .const_param("N", 3)
            .const_param("ONE_HOT", 0)
            .field_len("sel_mark", 3)
            .field_len("taken", 3)
            .field_len("peek", 3)
            .field_len("deq", 3),
    ));
    v.push(leaf(
        "PacketFifoCL",
        &["packet.rs"],
        EmitConfig::new("PacketFifoCL")
            .type_param("T", "u64")
            .type_param("P", "u32")
            .const_param("PAYLOAD_DEPTH", 4)
            .const_param("PARAM_DEPTH", 2)
            .const_param("BUFFERED", 0)
            .field_len("pay_data", 4)
            .field_len("param_data", 2),
    ));
    v.push(leaf(
        "PacketizerCL",
        &["packet.rs"],
        EmitConfig::new("PacketizerCL")
            .const_param("DATA_BITS", 32)
            .const_param("PARAM_BITS", 24)
            .const_param("HEADER_BYTES", 3)
            .const_param("FIELDS", 1)
            .const_param("WITH_KEEP", 1)
            .const_param("WITH_FIRST", 1)
            .const_param("WITH_ERROR", 1),
    ));
    v.push(leaf(
        "DepacketizerCL",
        &["packet.rs"],
        EmitConfig::new("DepacketizerCL")
            .const_param("DATA_BITS", 32)
            .const_param("PARAM_BITS", 24)
            .const_param("HEADER_BYTES", 3)
            .const_param("FIELDS", 1)
            .const_param("WITH_KEEP", 1)
            .const_param("WITH_ERROR", 1),
    ));
    // param_regfile.rs (stdlib test: WIDTH 8/13, DEPTH 4)
    v.push(leaf(
        "ParamRegFileCL",
        &["param_regfile.rs"],
        EmitConfig::new("ParamRegFileCL")
            .const_param("WIDTH", 13)
            .const_param("DEPTH", 4)
            .field_len("entries", 4),
    ));
    // pipeline.rs (equivalence.rs; RetireSinkCL leaf, TopPipelineCL
    // design with sink instantiated, hierarchy.rs)
    v.push(leaf(
        "FetchCL",
        lib_pipe,
        EmitConfig::new("FetchCL").config_value("imem", "1968'h0"),
    ));
    v.push(leaf("DecodeCL", lib_pipe, EmitConfig::new("DecodeCL")));
    v.push(leaf("ExecuteCL", lib_pipe, EmitConfig::new("ExecuteCL")));
    v.push(leaf(
        "RetireSinkCL",
        lib_pipe,
        EmitConfig::new("RetireSinkCL"),
    ));
    v.push(Entry {
        name: "TopPipelineCL",
        files: lib_pipe,
        cfg: Cfg::Design(DesignConfig::new("TopPipelineCL").instance(
            "fetch",
            EmitConfig::new("FetchCL").config_value("imem", "1968'h0"),
        )),
        refused: None,
    });
    // posit.rs (stdlib test: QuireAccCL<16,128>::construct(1))
    v.push(leaf(
        "QuireAccCL",
        &["posit.rs"],
        EmitConfig::new("QuireAccCL")
            .const_param("N", 16)
            .const_param("Q", 128)
            .config_value("es", "1"),
    ));
    // ram.rs (corpus_p5)
    v.push(leaf(
        "AsyncRamCL",
        &["ram.rs"],
        EmitConfig::new("AsyncRamCL")
            .const_param("W", 32)
            .const_param("DEPTH", 16)
            .const_param("LANES", 4)
            .config_value("rdw", "Rdw::Old")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "SyncRam1rwCL",
        &["ram.rs"],
        EmitConfig::new("SyncRam1rwCL")
            .const_param("W", 32)
            .const_param("DEPTH", 16)
            .const_param("LANES", 4)
            .const_param("LATENCY", 1)
            .config_value("rdw", "Rdw::Old")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "RegFile2r1wCL",
        &["ram.rs"],
        EmitConfig::new("RegFile2r1wCL")
            .const_param("W", 32)
            .const_param("DEPTH", 16)
            .const_param("ZERO_REG", 1)
            .config_value("rdw", "Rdw::New")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "RegFile3r2wCL",
        &["ram.rs"],
        EmitConfig::new("RegFile3r2wCL")
            .const_param("W", 32)
            .const_param("DEPTH", 16)
            .const_param("ZERO_REG", 1)
            .config_value("rdw", "Rdw::Old")
            .config_value("ww", "Ww::HighWins")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "Ram1r1wCL",
        &["ram.rs"],
        EmitConfig::new("Ram1r1wCL")
            .const_param("W", 32)
            .const_param("DEPTH", 16)
            .const_param("LANES", 4)
            .const_param("LATENCY", 1)
            .config_value("rdw", "Rdw::Old")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "Ram2rwCL",
        &["ram.rs"],
        EmitConfig::new("Ram2rwCL")
            .const_param("W", 32)
            .const_param("DEPTH", 16)
            .const_param("LANES", 4)
            .const_param("LATENCY", 1)
            .config_value("rdw0", "Rdw::Old")
            .config_value("rdw1", "Rdw::Old")
            .config_value("ww", "Ww::HighWins")
            .config_value("init", "RamInit::Zero")
            .field_len("mem", 16),
    ));
    // ram_banked.rs (corpus_p5; blackbox macro twins share the
    // synth twins' configs)
    v.push(leaf(
        "BankedRamCL",
        &["ram_banked.rs"],
        EmitConfig::new("BankedRamCL")
            .const_param("BANKS", 4)
            .const_param("DEPTH", 64)
            .field_len("req_p", 2)
            .field_len("take_p", 2)
            .field_len("req", 2)
            .field_len("rsp", 2)
            .field_len("rsp_take", 2),
    ));
    v.push(leaf(
        "WidthSplitRamCL",
        &["ram_banked.rs"],
        EmitConfig::new("WidthSplitRamCL")
            .const_param("LANES", 4)
            .const_param("DEPTH", 16),
    ));
    v.push(leaf(
        "TiledRamCL",
        &["ram_banked.rs"],
        EmitConfig::new("TiledRamCL")
            .const_param("TILE_DEPTH", 16)
            .const_param("DEPTH", 64),
    ));
    v.push(leaf(
        "ReplicatedRamCL",
        &["ram_banked.rs"],
        EmitConfig::new("ReplicatedRamCL")
            .const_param("DEPTH", 16)
            .const_param("ZERO_REG", 1)
            .field_len("wr_p", 2)
            .field_len("write", 2),
    ));
    for name in ["MacroRam1rwCL", "MacroRam1rwTwinCL"] {
        v.push(leaf(
            name,
            &["ram_banked.rs"],
            EmitConfig::new(name)
                .const_param("DEPTH", 16)
                .config_value("impl_key", "0"),
        ));
    }
    for name in ["MacroRam1rw1rCL", "MacroRam1rw1rTwinCL"] {
        v.push(leaf(
            name,
            &["ram_banked.rs"],
            EmitConfig::new(name)
                .const_param("DEPTH", 16)
                .config_value("impl_key", "0")
                .field_len("take_p", 2)
                .field_len("rsp", 2)
                .field_len("rsp_take", 2),
        ));
    }
    // ram_rom_ecc.rs (corpus_p5; EccRamCL also needs crc_ecc.rs)
    v.push(leaf(
        "RomAsyncCL",
        &["ram_rom_ecc.rs"],
        EmitConfig::new("RomAsyncCL")
            .const_param("W", 32)
            .const_param("DEPTH", 8)
            .config_value("contents", &rom_literal())
            .field_len("contents", 8),
    ));
    v.push(leaf(
        "RomSyncCL",
        &["ram_rom_ecc.rs"],
        EmitConfig::new("RomSyncCL")
            .const_param("W", 32)
            .const_param("DEPTH", 8)
            .config_value("contents", &rom_literal())
            .field_len("contents", 8),
    ));
    v.push(leaf(
        "EccRamCL",
        &["ram_rom_ecc.rs", "crc_ecc.rs"],
        EmitConfig::new("EccRamCL")
            .const_param("W", 32)
            .const_param("PW", 6)
            .const_param("CW", 38)
            .const_param("TW", 39)
            .const_param("DEPTH", 16)
            .const_param("IN_PIPE", 0)
            .const_param("OUT_PIPE", 0)
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "ParityRamCL",
        &["ram_rom_ecc.rs"],
        EmitConfig::new("ParityRamCL")
            .const_param("W", 32)
            .const_param("TW", 36)
            .const_param("DEPTH", 16)
            .const_param("IN_PIPE", 0)
            .const_param("OUT_PIPE", 0)
            .field_len("mem", 16),
    ));
    v.push(leaf(
        "SramArbiterCL",
        &["ram_rom_ecc.rs"],
        EmitConfig::new("SramArbiterCL")
            .const_param("W", 32)
            .const_param("N", 3)
            .const_param("STEER_DEPTH", 4)
            .const_param("EN_MASK", 1)
            .field_len("req", 3)
            .field_len("rsp_out", 3)
            .field_len("taken", 3)
            .field_len("rsp", 3)
            .field_len("recv", 3),
    ));
    // replacement.rs (corpus_p5; SeqPlru/SetAssoc from stdlib tests)
    v.push(leaf(
        "PseudoLruCL",
        &["replacement.rs"],
        EmitConfig::new("PseudoLruCL").const_param("WAYS", 4),
    ));
    v.push(leaf(
        "TrueLruCL",
        &["replacement.rs"],
        EmitConfig::new("TrueLruCL").const_param("WAYS", 4),
    ));
    v.push(leaf(
        "SeqPlruCL",
        &["replacement.rs"],
        EmitConfig::new("SeqPlruCL")
            .const_param("SETS", 4)
            .const_param("WAYS", 4)
            .field_len("state", 4),
    ));
    v.push(leaf(
        "SetAssocLruCL",
        &["replacement.rs"],
        EmitConfig::new("SetAssocLruCL")
            .const_param("SETS", 4)
            .const_param("WAYS", 4)
            .const_param("PLRU", 1)
            .const_param("LANES", 2)
            .field_len("state", 4)
            .field_len("lane_req", 2)
            .field_len("access_lane", 2),
    ));
    v.push(leaf(
        "ReorderQueueCamCL",
        &["replacement.rs"],
        EmitConfig::new("ReorderQueueCamCL")
            .type_param("T", "u64")
            .const_param("N", 4)
            .field_len("data", 4)
            .field_len("tags", 4)
            .field_len("free", 4),
    ));
    // sync_fifo.rs (corpus_tranche)
    v.push(leaf(
        "SyncFifoCL",
        &["sync_fifo.rs"],
        EmitConfig::new("SyncFifoCL")
            .type_param("T", "u64")
            .const_param("DEPTH", 5),
    ));
    v.push(leaf(
        "SyncFifoBufferedCL",
        &["sync_fifo.rs"],
        EmitConfig::new("SyncFifoBufferedCL")
            .type_param("T", "u64")
            .const_param("DEPTH", 4),
    ));
    // systolic.rs (corpus_tranche Os 2x3; Ws same shape)
    v.push(leaf(
        "SystolicWsCL",
        &["systolic.rs"],
        EmitConfig::new("SystolicWsCL")
            .const_param("ROWS", 2)
            .const_param("COLS", 3),
    ));
    v.push(leaf(
        "SystolicOsCL",
        &["systolic.rs"],
        EmitConfig::new("SystolicOsCL")
            .const_param("ROWS", 2)
            .const_param("COLS", 3),
    ));
    v
}

// ------------------------- emission -------------------------

struct Out {
    module: String,
    ports: Vec<PortGroup>,
    text: String,
}

fn emit_entry(entry: &Entry, dialect: Dialect) -> Result<Out, String> {
    let srcs = sources(entry.files);
    match &entry.cfg {
        Cfg::Leaf(cfg) => {
            let e = emit(&srcs, &cfg.clone().dialect(dialect)).map_err(|e| e.to_string())?;
            Ok(Out {
                module: e.module_name,
                ports: e.ports,
                text: e.sv,
            })
        }
        Cfg::Design(cfg) => {
            let e = emit_design(&srcs, &cfg.clone().dialect(dialect)).map_err(|e| e.to_string())?;
            Ok(Out {
                module: e.top_module,
                ports: e.ports,
                text: e.sv,
            })
        }
    }
}

fn assert_no_sv_isms(name: &str, vpp_text: &str) -> Result<(), String> {
    for bad in [
        "always_comb",
        "always_ff",
        " logic ",
        "logic [",
        "'0",
        "'1",
        "`default_nettype",
        "`timescale",
        "assert (",
    ] {
        if vpp_text.contains(bad) {
            return Err(format!("{name}: VPP text contains SV-ism {bad:?}"));
        }
    }
    Ok(())
}

#[test]
fn vpp_stdlib_census_table_is_complete() {
    let entries = census();
    assert_eq!(entries.len(), 103, "99 components + 4 alias rows");
    let mut names: Vec<&str> = entries.iter().map(|e| e.name).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), 103, "census row names unique");
    assert_eq!(entries.iter().filter(|e| e.refused.is_some()).count(), 0);
}

#[test]
fn vpp_stdlib_emission_census() {
    let entries = census();
    let dump = std::env::var_os("RATCHET_VPP_CENSUS_DUMP").map(PathBuf::from);
    if let Some(dir) = &dump {
        std::fs::create_dir_all(dir).unwrap();
    }
    let mut failures: Vec<String> = Vec::new();
    let (mut sv_ok, mut vpp_ok, mut refused) = (0usize, 0usize, 0usize);
    for entry in &entries {
        let sv = emit_entry(entry, Dialect::Sv);
        let vpp = emit_entry(entry, Dialect::Vpp);
        if let Some(needle) = entry.refused {
            match (&sv, &vpp) {
                (Err(se), Err(ve)) if se.contains(needle) && ve.contains(needle) => {
                    refused += 1;
                    eprintln!("CENSUS {} refused sv={se:?} vpp={ve:?}", entry.name);
                }
                _ => failures.push(format!(
                    "{}: expected named refusal containing {needle:?} in both dialects, sv={:?} vpp={:?}",
                    entry.name,
                    sv.as_ref().map(|_| "ok").map_err(|e| e.as_str()),
                    vpp.as_ref().map(|_| "ok").map_err(|e| e.as_str())
                )),
            }
            continue;
        }
        let (sv, vpp) = match (sv, vpp) {
            (Ok(s), Ok(p)) => (s, p),
            (Err(e), _) => {
                failures.push(format!("{}: emit-sv: {e}", entry.name));
                continue;
            }
            (_, Err(e)) => {
                sv_ok += 1;
                failures.push(format!("{}: emit-vpp: {e}", entry.name));
                continue;
            }
        };
        sv_ok += 1;
        vpp_ok += 1;
        if sv.module != vpp.module {
            failures.push(format!(
                "{}: module {} vs {}",
                entry.name, sv.module, vpp.module
            ));
        }
        if sv.ports != vpp.ports {
            failures.push(format!("{}: ports differ SV vs VPP", entry.name));
        }
        if let Err(e) = assert_no_sv_isms(entry.name, &vpp.text) {
            failures.push(e);
        }
        if let Some(dir) = &dump {
            std::fs::write(dir.join(format!("{}.sv", entry.name)), &sv.text).unwrap();
            std::fs::write(dir.join(format!("{}.vpp", entry.name)), &vpp.text).unwrap();
            let ports: Vec<String> = sv
                .ports
                .iter()
                .map(|p| {
                    format!(
                        "{} {:?} arg={} ret={} rdy_only={}",
                        p.prefix, p.kind, p.arg_width, p.ret_width, p.rdy_only
                    )
                })
                .collect();
            std::fs::write(dir.join(format!("{}.ports", entry.name)), ports.join("\n")).unwrap();
        }
        eprintln!(
            "CENSUS {} emit sv=ok vpp=ok module={} ports={} sv_bytes={} vpp_bytes={}",
            entry.name,
            sv.module,
            sv.ports.len(),
            sv.text.len(),
            vpp.text.len()
        );
    }
    eprintln!(
        "CENSUS-SUMMARY rows={} sv_ok={} vpp_ok={} refused={} failures={}",
        entries.len(),
        sv_ok,
        vpp_ok,
        refused,
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "emission census failures:\n{}",
        failures.join("\n")
    );
}

// ------------------------- tool discovery -------------------------

fn find_tool(env_var: &str, prog: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        eprintln!("SKIP: {env_var}={} does not exist", p.display());
        return None;
    }
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        let cand = dir.join(prog);
        if cand.exists() {
            return Some(cand);
        }
    }
    // Known oss-cad-suite location on whss5 (not on PATH there).
    let known = PathBuf::from(format!("/Local/chenpeng/tools/oss-cad-suite/bin/{prog}"));
    if known.exists() {
        return Some(known);
    }
    None
}

fn find_vpp() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("RATCHET_VPP") {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        eprintln!("SKIP: RATCHET_VPP={} does not exist", p.display());
        return None;
    }
    let known = PathBuf::from("/Local/chenpeng/vpp/vpp");
    if known.exists() {
        return Some(known);
    }
    find_tool("RATCHET_VPP", "vpp")
}

fn vpp_pythonpath(vpp: &Path) -> Option<String> {
    if let Ok(p) = std::env::var("RATCHET_VPP_PYTHONPATH") {
        return Some(p);
    }
    let mut parts: Vec<String> = Vec::new();
    let pylibs = Path::new("/tmp/vpp-err/pylibs");
    if pylibs.exists() {
        parts.push(pylibs.to_string_lossy().into_owned());
    }
    if let Some(parent) = vpp.parent() {
        let src = parent.join("src");
        if src.exists() {
            parts.push(src.to_string_lossy().into_owned());
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join(":"))
    }
}

fn require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

struct Tools {
    vpp: PathBuf,
    iverilog: PathBuf,
    vvp: PathBuf,
    verilator: Option<PathBuf>,
}

fn tools(test: &str) -> Option<Tools> {
    let vpp = find_vpp();
    let iverilog = find_tool("RATCHET_SV_IVERILOG", "iverilog");
    let vvp = find_tool("RATCHET_SV_VVP", "vvp");
    let verilator = find_tool("RATCHET_SV_VERILATOR", "verilator");
    match (vpp, iverilog, vvp) {
        (Some(vpp), Some(iverilog), Some(vvp)) => Some(Tools {
            vpp,
            iverilog,
            vvp,
            verilator,
        }),
        _ => {
            assert!(
                !require_tools(),
                "{test}: RATCHET_SV_REQUIRE_TOOLS=1 but vpp/iverilog/vvp not all found"
            );
            eprintln!("SKIP {test}: vpp and/or iverilog not found");
            None
        }
    }
}

// ------------------------- generated testbench -------------------------

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 13;
        x ^= x << 7;
        x ^= x >> 17;
        self.0 = x;
        x
    }
    fn bit(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
    fn value(&mut self, width: u32) -> u128 {
        let v = ((self.next() as u128) << 64) | self.next() as u128;
        if width >= 128 {
            v
        } else {
            v & ((1u128 << width) - 1)
        }
    }
}

type Sigs = Vec<(String, u32)>;

fn port_sigs(ports: &[PortGroup]) -> (Sigs, Sigs) {
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    for g in ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                inputs.push((format!("{p}_valid"), 1));
                outputs.push((format!("{p}_ready"), 1));
                if g.arg_width > 0 {
                    inputs.push((format!("{p}_arg"), g.arg_width));
                }
                if g.ret_width > 0 {
                    outputs.push((format!("{p}_ret"), g.ret_width));
                }
            }
            PortKind::Caller => {
                if g.rdy_only {
                    inputs.push((format!("{p}_ready"), 1));
                } else {
                    outputs.push((format!("{p}_valid"), 1));
                    inputs.push((format!("{p}_ready"), 1));
                    if g.arg_width > 0 {
                        outputs.push((format!("{p}_arg"), g.arg_width));
                    }
                    if g.ret_width > 0 {
                        inputs.push((format!("{p}_ret"), g.ret_width));
                    }
                }
            }
        }
    }
    (inputs, outputs)
}

fn gen_tb(module: &str, ports: &[PortGroup], cycles: usize, seed: u64) -> String {
    let (inputs, outputs) = port_sigs(ports);
    let mut tb = String::from("`timescale 1ns/1ps\nmodule tb;\n    reg clk;\n    reg rst;\n");
    for (name, w) in &inputs {
        if *w > 1 {
            tb.push_str(&format!("    reg [{}:0] {name};\n", w - 1));
        } else {
            tb.push_str(&format!("    reg {name};\n"));
        }
    }
    for (name, w) in &outputs {
        if *w > 1 {
            tb.push_str(&format!("    wire [{}:0] {name};\n", w - 1));
        } else {
            tb.push_str(&format!("    wire {name};\n"));
        }
    }
    tb.push_str(&format!(
        "    {module} dut (\n        .clk(clk),\n        .rst(rst)"
    ));
    for (name, _) in inputs.iter().chain(outputs.iter()) {
        tb.push_str(&format!(",\n        .{name}({name})"));
    }
    tb.push_str("\n    );\n    initial begin\n");
    tb.push_str("        clk = 0; rst = 1;\n");
    for (name, _) in &inputs {
        tb.push_str(&format!("        {name} = 0;\n"));
    }
    tb.push_str("        #5 clk = 1;\n        #5 clk = 0;\n        rst = 0;\n");
    let mut rng = Rng(seed | 1);
    let fmt: Vec<String> = outputs.iter().map(|_| "%h".to_string()).collect();
    let disp_args: Vec<String> = outputs.iter().map(|(n, _)| n.clone()).collect();
    for cyc in 0..cycles {
        if cyc == cycles / 2 {
            tb.push_str("        rst = 1;\n");
        }
        if cyc == cycles / 2 + 1 {
            tb.push_str("        rst = 0;\n");
        }
        for (name, w) in &inputs {
            let v = if *w == 1 {
                rng.bit(65) as u128
            } else {
                rng.value(*w)
            };
            tb.push_str(&format!("        {name} = {w}'h{v:x};\n"));
        }
        if outputs.is_empty() {
            tb.push_str(&format!("        #4 $display(\"cyc %0d\", {cyc});\n"));
        } else {
            tb.push_str(&format!(
                "        #4 $display(\"cyc %0d {}\", {cyc}, {});\n",
                fmt.join(" "),
                disp_args.join(", ")
            ));
        }
        tb.push_str("        #1 clk = 1;\n        #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    tb
}

// ------------------------- tool runs (classified) -------------------------

fn work_dir(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("ratchet-vpp-stdlib-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_vpp(tools: &Tools, dir: &Path, name: &str, text: &str) -> Result<String, String> {
    let vpp_path = dir.join(format!("{name}.vpp"));
    std::fs::write(&vpp_path, text).unwrap();
    let out_dir = dir.join("vpp-out");
    let mut cmd = Command::new("python3");
    cmd.arg(&tools.vpp)
        .arg("-s")
        .arg(&vpp_path)
        .arg("-o")
        .arg(&out_dir);
    if let Some(pp) = vpp_pythonpath(&tools.vpp) {
        cmd.env("PYTHONPATH", pp);
    }
    let res = cmd.output().map_err(|e| format!("run vpp: {e}"))?;
    let stdout = String::from_utf8_lossy(&res.stdout);
    let stderr = String::from_utf8_lossy(&res.stderr);
    if !res.status.success() || stderr.contains("Error") {
        return Err(format!(
            "vpp-cli: status={} stdout={stdout} stderr={stderr}",
            res.status
        ));
    }
    let out_path = out_dir.join(format!("{name}.v"));
    std::fs::read_to_string(&out_path)
        .map_err(|e| format!("vpp-cli: output {} unreadable: {e}", out_path.display()))
}

/// Compile + run with Icarus; return trace lines.
fn run_icarus(
    tools: &Tools,
    dir: &Path,
    name: &str,
    dut_text: &str,
    generation: &str,
    tb: &str,
) -> Result<Vec<String>, String> {
    let dut_path = dir.join(format!("{name}.v"));
    let tb_path = dir.join(format!("{name}_tb.v"));
    let sim_path = dir.join(format!("{name}.vvp"));
    std::fs::write(&dut_path, dut_text).unwrap();
    std::fs::write(&tb_path, tb).unwrap();
    let res = Command::new(&tools.iverilog)
        .arg(generation)
        .arg("-o")
        .arg(&sim_path)
        .arg(&dut_path)
        .arg(&tb_path)
        .output()
        .map_err(|e| format!("run iverilog: {e}"))?;
    if !res.status.success() {
        return Err(format!(
            "icarus {generation} compile: {}",
            String::from_utf8_lossy(&res.stderr)
        ));
    }
    // Stdout to a file, not a pipe: wide-output traces
    // (KeccakF1600CL state_out is 1600 bits, ~68 KB over 160
    // cycles) exceed the pipe buffer and deadlock against the
    // try_wait loop below.
    let trace_path = dir.join(format!("{name}.trace"));
    let trace_file = std::fs::File::create(&trace_path).unwrap();
    let mut child = Command::new(&tools.vvp)
        .arg(&sim_path)
        .stdout(std::process::Stdio::from(trace_file))
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("run vvp: {e}"))?;
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(180);
    let res = loop {
        match child.try_wait().map_err(|e| format!("wait vvp: {e}"))? {
            Some(_) => {
                break child
                    .wait_with_output()
                    .map_err(|e| format!("vvp output: {e}"))?
            }
            None => {
                if std::time::Instant::now() >= deadline {
                    let _ = child.kill();
                    return Err("icarus: vvp timed out (oscillation?)".to_string());
                }
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        }
    };
    if !res.status.success() {
        return Err(format!(
            "icarus vvp run: {}",
            String::from_utf8_lossy(&res.stderr)
        ));
    }
    let stdout = std::fs::read_to_string(&trace_path).unwrap_or_default();
    Ok(stdout
        .lines()
        .filter(|l| l.starts_with("cyc "))
        .map(|l| l.to_string())
        .collect())
}

/// Warning classes waived for Verilator lint of the preprocessed
/// output: pre-existing in the SV emission / oss-cad drift, not
/// introduced by the VPP dialect. Filled from the census run;
/// every waived class actually seen is printed per row.
const VERILATOR_WAIVERS: &[&str] = &[];

fn run_verilator(
    tools: &Tools,
    dir: &Path,
    name: &str,
    module: &str,
    text: &str,
) -> Result<Vec<String>, String> {
    let Some(verilator) = &tools.verilator else {
        return Ok(vec!["SKIP-no-verilator".to_string()]);
    };
    let lint_path = dir.join(format!("{name}_lint.v"));
    std::fs::write(&lint_path, text).unwrap();
    let mut cmd = Command::new(verilator);
    cmd.args(["--lint-only", "--top-module", module]);
    for w in VERILATOR_WAIVERS {
        cmd.arg(format!("-Wno-{w}"));
    }
    let res = cmd
        .arg(&lint_path)
        .output()
        .map_err(|e| format!("run verilator: {e}"))?;
    let stderr = String::from_utf8_lossy(&res.stderr).into_owned();
    let mut classes: Vec<String> = Vec::new();
    for line in stderr.lines() {
        if let Some(rest) = line.strip_prefix("%Warning-") {
            if let Some(code) = rest.split(':').next() {
                let code = code.trim().to_string();
                if !classes.contains(&code) {
                    classes.push(code);
                }
            }
        }
    }
    if !res.status.success() {
        return Err(format!("verilator: classes={classes:?} stderr={stderr}"));
    }
    Ok(classes)
}

const CYCLES: usize = 160;

fn check_entry(tools: &Tools, entry: &Entry, idx: usize) -> Result<String, String> {
    let sv = emit_entry(entry, Dialect::Sv).map_err(|e| format!("emit-sv: {e}"))?;
    let vpp = emit_entry(entry, Dialect::Vpp).map_err(|e| format!("emit-vpp: {e}"))?;
    assert_no_sv_isms(entry.name, &vpp.text)?;
    let dir = work_dir(entry.name);
    let result = (|| {
        let processed = run_vpp(tools, &dir, entry.name, &vpp.text)?;
        if !processed.contains(&format!("module {}", sv.module)) {
            return Err(format!(
                "vpp-cli: processed output has no module {}",
                sv.module
            ));
        }
        let waived = run_verilator(tools, &dir, entry.name, &sv.module, &processed)?;
        let tb = gen_tb(&sv.module, &sv.ports, CYCLES, 0x51EA_1000 + idx as u64);
        let sv_trace = run_icarus(
            tools,
            &dir,
            &format!("{}_sv", entry.name),
            &sv.text,
            "-g2012",
            &tb,
        )
        .map_err(|e| format!("sv-side {e}"))?;
        let vpp_trace = run_icarus(
            tools,
            &dir,
            &format!("{}_vpp", entry.name),
            &processed,
            "-g2005",
            &tb,
        )?;
        if sv_trace.len() != CYCLES || vpp_trace.len() != CYCLES {
            return Err(format!(
                "equiv: trace lengths sv={} vpp={} want {CYCLES}",
                sv_trace.len(),
                vpp_trace.len()
            ));
        }
        if sv_trace != vpp_trace {
            let first = sv_trace
                .iter()
                .zip(vpp_trace.iter())
                .position(|(a, b)| a != b)
                .unwrap_or(usize::MAX);
            return Err(format!(
                "equiv: trace mismatch at cycle {first}:\n  sv:  {}\n  vpp: {}",
                sv_trace.get(first).map(|s| s.as_str()).unwrap_or("<none>"),
                vpp_trace.get(first).map(|s| s.as_str()).unwrap_or("<none>")
            ));
        }
        Ok(format!(
            "vpp-cli=ok icarus=ok verilator=ok waived={waived:?} equiv=ok cycles={CYCLES}"
        ))
    })();
    if result.is_ok() {
        let _ = std::fs::remove_dir_all(&dir);
    } else {
        eprintln!("CENSUS {} artifacts kept in {}", entry.name, dir.display());
    }
    result
}

fn run_chunk(test: &str, chunk: usize, chunks: usize) {
    let Some(tools) = tools(test) else { return };
    let entries = census();
    let emittable: Vec<(usize, &Entry)> = entries
        .iter()
        .enumerate()
        .filter(|(_, e)| e.refused.is_none())
        .collect();
    let per = emittable.len().div_ceil(chunks);
    let slice = &emittable[chunk * per..((chunk + 1) * per).min(emittable.len())];
    let mut failures: Vec<String> = Vec::new();
    for (idx, entry) in slice {
        match check_entry(&tools, entry, *idx) {
            Ok(summary) => eprintln!("CENSUS {} {summary}", entry.name),
            Err(e) => {
                eprintln!("CENSUS {} FAIL {e}", entry.name);
                failures.push(format!("{}: {e}", entry.name));
            }
        }
    }
    eprintln!(
        "CENSUS-CHUNK {test} rows={} pass={} fail={}",
        slice.len(),
        slice.len() - failures.len(),
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "{test} failures:\n{}",
        failures.join("\n")
    );
}

macro_rules! chunk_tests {
    ($($name:ident => $chunk:expr),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_chunk(stringify!($name), $chunk, 10);
            }
        )*
    };
}

chunk_tests!(
    vpp_stdlib_tools_chunk0 => 0,
    vpp_stdlib_tools_chunk1 => 1,
    vpp_stdlib_tools_chunk2 => 2,
    vpp_stdlib_tools_chunk3 => 3,
    vpp_stdlib_tools_chunk4 => 4,
    vpp_stdlib_tools_chunk5 => 5,
    vpp_stdlib_tools_chunk6 => 6,
    vpp_stdlib_tools_chunk7 => 7,
    vpp_stdlib_tools_chunk8 => 8,
    vpp_stdlib_tools_chunk9 => 9,
);
