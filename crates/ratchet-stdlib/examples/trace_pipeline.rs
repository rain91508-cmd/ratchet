//! Dump an FST waveform of the pipeline model (spec §9.1).
//!
//! ```sh
//! cargo run --example trace_pipeline -- pipeline.fst
//! ```
//!
//! Open the result in GTKWave or Surfer: scopes are the component
//! instance names (`fetch`, `fd_queue`, `decode`, `de_queue`,
//! `execute`, `sink`), one sample per cycle at 1 ns/cycle, cycle 0
//! is the reset tick.

use ratchet::Sim;
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};

fn main() {
    let path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "pipeline.fst".to_string());
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    sim.trace_fst(&path).expect("trace starts");
    let signals = sim.trace_signal_count().unwrap_or(0);
    sim.tick_reset();
    let sink = top.borrow().sink.clone();
    let mut cycles = 0u64;
    while !sink.borrow().halted && cycles < 200 {
        sim.tick_with(|| {
            let _ = status.try_call(());
        });
        cycles += 1;
    }
    sim.trace_finish().expect("trace finishes");
    let size = std::fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
    println!(
        "{path}: {signals} signals, {} cycles (incl. reset), {size} bytes",
        cycles + 1
    );
}
