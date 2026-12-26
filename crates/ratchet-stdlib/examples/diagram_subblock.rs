//! Sub-block hierarchy diagram demo: pipeline blocks registered
//! under nested scopes (top.cpu.fetch, ..., top.mem.sink) so the
//! diagram starts collapsed at `top`, drills to cpu/mem groups,
//! then to leaf blocks. Usage:
//!   diagram_subblock <out.html> [elk.bundled.js]
use ratchet::{bind, Sim};
use ratchet_stdlib::pipeline::{
    demo_program, DecodeCL, DecPkt, ExecuteCL, FetchCL, FetchPkt, RetireSinkCL, TopPipelineCL,
};
use ratchet_stdlib::{BypassQueueCL, NormalQueueCL};

fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| "subblock.html".into());
    let mut sim = Sim::new();
    let fetch = sim.add_named("top.cpu.fetch", FetchCL::construct(demo_program()));
    let fd_queue = sim.add_named(
        "top.cpu.fd_queue",
        BypassQueueCL::<FetchPkt, 2>::construct(),
    );
    let decode = sim.add_named("top.cpu.decode", DecodeCL::construct());
    let de_queue = sim.add_named(
        "top.cpu.de_queue",
        NormalQueueCL::<DecPkt, 2>::construct(),
    );
    let execute = sim.add_named("top.cpu.execute", ExecuteCL::construct());
    let sink = sim.add_named("top.mem.sink", RetireSinkCL::construct());

    bind(&mut fetch.borrow_mut().send, &fd_queue, BypassQueueCL::enq_ref());
    bind(&mut decode.borrow_mut().deq_in, &fd_queue, BypassQueueCL::deq_ref());
    bind(&mut decode.borrow_mut().send, &de_queue, NormalQueueCL::enq_ref());
    bind(&mut execute.borrow_mut().deq_in, &de_queue, NormalQueueCL::deq_ref());
    bind(&mut execute.borrow_mut().retire, &sink, RetireSinkCL::recv_ref());
    bind(&mut execute.borrow_mut().redirect, &fetch, FetchCL::redirect_ref());

    let top = sim.add_named(
        "top",
        TopPipelineCL::cl_new(fetch, fd_queue, decode, de_queue, execute, sink.clone()),
    );
    bind(&mut top.borrow_mut().status, &sink, RetireSinkCL::retired_count_ref());
    sim.declare_external(&top.borrow().status.clone());
    sim.elaborate().expect("elaborates");
    let snap = sim.design_snapshot();
    for c in &snap.components {
        println!("scope {}", c.scope_path.join("."));
    }
    match std::env::args().nth(2) {
        Some(elk) => sim.write_diagram_html_elk(&path, elk).expect("write elk html"),
        None => sim.write_diagram_html(&path).expect("write html"),
    }
    println!(
        "{path}: {} components, {} caller fields, {} bound buses, {} trace signals",
        snap.components.len(),
        snap.caller_fields.len(),
        snap.caller_fields.iter().filter(|c| c.target.is_some()).count(),
        snap.trace_signals.len()
    );
}
