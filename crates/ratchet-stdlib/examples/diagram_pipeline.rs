use ratchet::Sim;
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};
fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| "pipeline.html".into());
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    sim.declare_external(&top.borrow().status.clone());
    sim.elaborate().expect("elaborates");
    let snap = sim.design_snapshot();
    match std::env::args().nth(2) {
        Some(elk) => sim.write_diagram_html_elk(&path, elk).expect("write elk html"),
        None => sim.write_diagram_html(&path).expect("write html"),
    }
    println!("{path}: {} components, {} caller fields, {} bound buses, {} trace signals",
        snap.components.len(), snap.caller_fields.len(),
        snap.caller_fields.iter().filter(|c| c.target.is_some()).count(),
        snap.trace_signals.len());
}
