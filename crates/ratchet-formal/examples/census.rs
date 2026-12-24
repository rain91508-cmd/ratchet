use ratchet_formal::{encode, EncodeConfig};
fn cfg(name: &str) -> EncodeConfig {
    let mut c = EncodeConfig::new(name)
        .type_param("T", "u64")
        .type_param("P", "u64");
    for (k, v) in [
        ("N", 4), ("DEPTH", 4), ("D", 2), ("W", 8), ("COUNT", 2),
        ("ENTROPY_W", 4), ("OUT_W", 4), ("I_DW", 8), ("O_DW", 16), ("LCM", 32),
        ("FROM", 8), ("TO", 16), ("RATIO", 2), ("PAYLOAD_DEPTH", 4),
        ("PARAM_DEPTH", 2), ("WAYS", 4), ("POLY", 0x07), ("INIT", 0),
        ("XOROUT", 0), ("XOR_OUT", 0), ("RESIDUE", 0),
    ] {
        c = c.const_param(k, v);
    }
    for k in ["STICKY", "MSB_FIRST", "FIB", "PASS", "BUFFERED", "REFLECT_IN", "REFLECT_OUT", "SECURE", "REVERSE", "EN_DATA", "FALL_THROUGH", "OUTPUT_ZERO", "ONE_HOT", "PERM"] {
        c = c.bool_param(k, false);
    }
    for (k, v) in [("req", 4), ("slots", 3), ("sel_mark", 4), ("taken", 4)] {
        c = c.field_len(k, v);
    }
    c = c.config_value("policy", "ArbPolicy::FixedPriority")
        .config_value("base", "0")
        .config_value("limit", "16")
        .config_value("param", "0")
        .config_value("mode", "CcArbMode::RoundRobin")
        .config_value("default_seed", "Bits::<8>::from_u64(1)")
        .config_value("coeffs", "Bits::<8>::from_u64(0xb8)")
        .config_value("perm", "[0u16, 1, 2, 3]")
        .config_value("imem", "[Instr { op: Op::Halt, rd: 0, rs1: 0, rs2: 0, imm: 0, target: 0 }; 16]");
    c
}
fn main() {
    let files: Vec<(&str, &str)> = vec![
        ("lib", include_str!("../../ratchet-stdlib/src/lib.rs")),
        ("elastic", include_str!("../../ratchet-stdlib/src/elastic.rs")),
        ("counters", include_str!("../../ratchet-stdlib/src/counters.rs")),
        ("crc_ecc", include_str!("../../ratchet-stdlib/src/crc_ecc.rs")),
        ("fifo_flagship", include_str!("../../ratchet-stdlib/src/fifo_flagship.rs")),
        ("gearbox", include_str!("../../ratchet-stdlib/src/gearbox.rs")),
        ("lfsr", include_str!("../../ratchet-stdlib/src/lfsr.rs")),
        ("arbiters", include_str!("../../ratchet-stdlib/src/arbiters.rs")),
        ("packet", include_str!("../../ratchet-stdlib/src/packet.rs")),
        ("pipeline", include_str!("../../ratchet-stdlib/src/pipeline.rs")),
        ("replacement", include_str!("../../ratchet-stdlib/src/replacement.rs")),
        ("sync_fifo", include_str!("../../ratchet-stdlib/src/sync_fifo.rs")),
    ];
    let helpers = include_str!("../../ratchet-stdlib/src/helpers.rs");
    let comps: Vec<(&str, &str)> = vec![
        ("BypassQueueCL","lib"),("PipeQueueCL","lib"),("NormalQueueCL","lib"),
        ("IncrStage","lib"),("DelayPipeDeqCL","lib"),("DelayPipeDeq0CL","lib"),
        ("DelayPipeSendCL","lib"),("DelayPipeSend0CL","lib"),("ArbiterCL","lib"),
        ("SinkCL","lib"),("SourceCL","lib"),("TopCL","lib"),
        ("SpillRegisterCL","elastic"),("StreamRegisterCL","elastic"),
        ("FallThroughRegisterCL","elastic"),("PipeValidCL","elastic"),
        ("PipeReadyCL","elastic"),("BufferValidReadyCL","elastic"),("DelayCL","elastic"),
        ("DeltaCounterCL","counters"),("CounterCL","counters"),("WrapCounterCL","counters"),
        ("CrcProcessorCL","crc_ecc"),
        ("CcFifoCL","fifo_flagship"),("CcFifoFallThroughCL","fifo_flagship"),
        ("CcStreamFifoCL","fifo_flagship"),("CcStreamFifoFallThroughCL","fifo_flagship"),
        ("PrimFifoSyncCL","fifo_flagship"),("PrimFifoPassthroughCL","fifo_flagship"),
        ("GearboxCL","gearbox"),("PackCL","gearbox"),("UpConverterCL","gearbox"),
        ("PrimLfsrCL","lfsr"),
        ("ChiselArbiterCL","arbiters"),("ChiselRrArbiterCL","arbiters"),
        ("ChiselLockingArbiterCL","arbiters"),("ChiselLockingRrArbiterCL","arbiters"),
        ("ChiselLockUntilReleaseRrArbiterCL","arbiters"),("CcStreamArbiterCL","arbiters"),
        ("PrimArbiterFixedCL","arbiters"),
        ("PacketArbiterCL","packet"),("PacketDispatcherCL","packet"),("PacketFifoCL","packet"),
        ("FetchCL","pipeline"),("DecodeCL","pipeline"),("ExecuteCL","pipeline"),
        ("RetireSinkCL","pipeline"),("TopPipelineCL","pipeline"),
        ("PseudoLruCL","replacement"),("TrueLruCL","replacement"),("ReorderQueueCamCL","replacement"),
        ("SyncFifoCL","sync_fifo"),("SyncFifoBufferedCL","sync_fifo"),
    ];
    let only = std::env::var("ONLY").unwrap_or_default();
    for (name, file) in comps {
        if !only.is_empty() && name != only { continue; }
        eprintln!("== {name}");
        let src = files.iter().find(|(n, _)| *n == file).unwrap().1;
        let packet = files.iter().find(|(n, _)| *n == "packet").unwrap().1;
        let sources: Vec<&str> = if file == "packet" {
            vec![src, helpers]
        } else {
            vec![src, packet, helpers]
        };
        match encode(&sources, &cfg(name)) {
            Ok(enc) => println!(
                "OK {name} state={} inputs={} step={} oblig={:?} shapes={}",
                enc.ts.state.len(), enc.ts.inputs.len(), enc.ts.step.len(),
                enc.ts.obligation_classes(), enc.ts.shapes.len()
            ),
            Err(e) => println!("REFUSED {name}: {e}"),
        }
    }
}
