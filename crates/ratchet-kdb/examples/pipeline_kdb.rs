//! Emit KDB + FST for the stdlib pipeline design.
//!
//! Usage: `cargo run -p ratchet-kdb --example pipeline_kdb -- [out-dir]`
//! Writes `pipeline.kdb` and `pipeline.fst` (default: current dir),
//! runs the demo program, and prints sizes. Load the pair in WHAT
//! for hierarchy browsing and driver tracing (execute -> redirect
//! -> fetch is the chain to try first).

use ratchet::Sim;
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};

fn main() {
    let out_dir = std::env::args().nth(1).unwrap_or_else(|| ".".to_string());
    let mut sim = Sim::new();
    let _top = TopPipelineCL::construct(&mut sim, demo_program());
    sim.elaborate().expect("pipeline elaborates");

    let kdb_path = format!("{out_dir}/pipeline.kdb");
    ratchet_kdb::write_kdb(&sim, "pipeline", &kdb_path).expect("write kdb");

    let fst_path = format!("{out_dir}/pipeline.fst");
    sim.trace_fst(&fst_path).expect("trace starts");
    sim.tick_reset();
    for _ in 0..64 {
        sim.tick();
    }
    let signals = sim.trace_signal_count().unwrap_or(0);
    sim.trace_finish().expect("trace finishes");

    let kdb_len = std::fs::metadata(&kdb_path).map(|m| m.len()).unwrap_or(0);
    let fst_len = std::fs::metadata(&fst_path).map(|m| m.len()).unwrap_or(0);
    println!("{kdb_path}: {kdb_len} bytes");
    println!("{fst_path}: {fst_len} bytes, {signals} signals");
}
