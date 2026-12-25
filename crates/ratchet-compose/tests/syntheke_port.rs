//! Ported equivalents of Syntheke composition tests (Apache-2.0
//! upstream; authored in Ratchet terms, no verbatim copy).
//! Domain/clock/security/probe/layer/FIRRTL cases are not applicable
//! (single-clock, probes separate, no domains) — see report.

use ratchet_compose::{Check, ComposeResult, GeneratorDef, NodeDef, ParamView, Protocol, Wrapper};

#[derive(Clone, Debug, PartialEq)]
struct Down { width: usize, req: usize }
#[derive(Clone, Debug, PartialEq)]
struct Up { max: usize }
#[derive(Clone, Debug, PartialEq)]
struct Edge { width: usize, depth: usize }

struct Bus;
impl Protocol for Bus {
    const CONTRACT: &'static str = "BusIfc";
    type Down = Down; type Up = Up; type Edge = Edge;
    fn negotiate(d: &Down, u: &Up, check: &mut Check) -> ComposeResult<Edge> {
        check.check(d.width > 0, "width must be positive");
        if d.req > u.max { return Err(format!("req {} exceeds max {}", d.req, u.max)); }
        Ok(Edge { width: d.width, depth: d.req })
    }
}
struct Link;
impl Protocol for Link {
    const CONTRACT: &'static str = "LinkIfc";
    type Down = Down; type Up = Up; type Edge = Edge;
    fn negotiate(d: &Down, u: &Up, c: &mut Check) -> ComposeResult<Edge> { Bus::negotiate(d, u, c) }
}
struct NoContract;
impl Protocol for NoContract {
    const CONTRACT: &'static str = "";
    type Down = Down; type Up = Up; type Edge = Edge;
    fn negotiate(d: &Down, u: &Up, c: &mut Check) -> ComposeResult<Edge> { Bus::negotiate(d, u, c) }
}

fn src(name: &str, width: usize, req: usize) -> GeneratorDef {
    GeneratorDef::new(name).node(NodeDef::outward_fixed::<Bus>("port", Down { width, req })).params(|_| Ok(()))
}
fn sink(name: &str, max: usize) -> GeneratorDef {
    GeneratorDef::new(name).node(NodeDef::inward_fixed::<Bus>("port", Up { max })).params(|_| Ok(()))
}
fn pair(req: usize, max: usize) -> Wrapper {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("a", 64, req)); let b = w.add(sink("b", max));
    let (s, t) = (w.node(a, "port"), w.node(b, "port")); w.bind(s, t); w
}

#[test] fn duplicate_generator_name_rejected() {
    let mut w = Wrapper::new("soc"); w.add(src("a", 8, 1)); w.add(sink("a", 4));
    assert!(w.negotiate().err().unwrap().contains("duplicate generator name 'a'"));
}
#[test] fn duplicate_node_name_rejected() {
    let mut w = Wrapper::new("soc");
    w.add(GeneratorDef::new("a")
        .node(NodeDef::outward_fixed::<Bus>("p", Down{width:8,req:1}))
        .node(NodeDef::outward_fixed::<Bus>("p", Down{width:8,req:1})).params(|_| Ok(())));
    assert!(w.negotiate().err().unwrap().contains("duplicate node name 'a.p'"));
}
#[test] fn multi_bound_node_rejected() {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("a", 8, 1)); let b = w.add(sink("b", 4)); let c = w.add(sink("c", 4));
    let (s, t, u) = (w.node(a,"port"), w.node(b,"port"), w.node(c,"port"));
    w.bind(s, t); w.bind(s, u);
    assert!(w.negotiate().err().unwrap().contains("more than one bind"));
}
#[test] fn reversed_and_same_direction_binds_rejected() {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("a", 8, 1)); let b = w.add(sink("b", 4));
    let (s, t) = (w.node(a,"port"), w.node(b,"port")); w.bind(t, s);
    assert!(w.negotiate().err().unwrap().contains("outward to inward"));
}
#[test] fn cross_protocol_bind_rejected() {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("a", 8, 1));
    let b = w.add(GeneratorDef::new("b").node(NodeDef::inward_fixed::<Link>("port", Up{max:4})).params(|_| Ok(())));
    let (s, t) = (w.node(a,"port"), w.node(b,"port")); w.bind(s, t);
    assert!(w.negotiate().err().unwrap().contains("different protocols"));
}
#[test] fn boundary_node_bound_inside_rejected() {
    let mut w = Wrapper::new("soc");
    let a = w.add(GeneratorDef::new("a").node(NodeDef::boundary_outward::<Bus>("p", Down{width:8,req:1}, Some(Up{max:4}))).params(|_| Ok(())));
    let b = w.add(sink("b", 4));
    let (s, t) = (w.node(a,"p"), w.node(b,"port")); w.bind(s, t);
    assert!(w.negotiate().err().unwrap().contains("boundary node a.p cannot be bound"));
}
#[test] fn derive_cycle_named() {
    // Mutually derived in/out with no grounding: cycle, not pending.
    let mut w = Wrapper::new("soc");
    let a = w.add(GeneratorDef::new("relay")
        .node(NodeDef::inward_derive::<Bus>("in", |v: &ParamView| Ok(Up{max: v.down::<Bus>("out")?.req})))
        .node(NodeDef::outward_derive::<Bus>("out", |v: &ParamView| Ok(Down{width:8, req: v.up::<Bus>("in")?.max})))
        .params(|_| Ok(())));
    let s = w.add(src("s", 8, 1)); let t = w.add(sink("t", 4));
    let (x,y,z,q) = (w.node(s,"port"), w.node(a,"in"), w.node(a,"out"), w.node(t,"port"));
    w.bind(x,y); w.bind(z,q);
    let e = w.negotiate().err().unwrap();
    assert!(e.contains("dependency cycle"), "{e}");
}
fn relay(name: &str) -> GeneratorDef {
    GeneratorDef::new(name)
        .node(NodeDef::inward_derive::<Bus>("in", |v: &ParamView| Ok(Up{max: v.down::<Bus>("out")?.req * 2})))
        .node(NodeDef::outward_fixed::<Bus>("out", Down{width:32, req:4}))
        .params(|e| Ok(e.edge::<Bus>("in")?.depth))
}
#[test] fn derive_relay_chain_propagates() {
    let mut w = Wrapper::new("soc");
    let s = w.add(src("s", 64, 8)); let r = w.add(relay("relay")); let t = w.add(sink("t", 16));
    let (a,b,c,d) = (w.node(s,"port"), w.node(r,"in"), w.node(r,"out"), w.node(t,"port"));
    w.bind(a,b); w.bind(c,d);
    let d = w.negotiate().unwrap();
    assert_eq!(d.params::<usize>("relay"), Some(&8));
}
#[test] fn multi_protocol_params_reverse_order() {
    let mut w = Wrapper::new("soc");
    let a = w.add(GeneratorDef::new("a")
        .node(NodeDef::outward_fixed::<Bus>("bus", Down{width:64,req:2}))
        .node(NodeDef::outward_fixed::<Link>("link", Down{width:8,req:1})).params(|_| Ok(())));
    let b = w.add(GeneratorDef::new("b")
        .node(NodeDef::inward_fixed::<Bus>("bus", Up{max:4}))
        .node(NodeDef::inward_fixed::<Link>("link", Up{max:4}))
        .params(|e| Ok(vec![e.edge::<Link>("link")?.width, e.edge::<Bus>("bus")?.width])));
    let (x,y,z,q) = (w.node(a,"bus"), w.node(b,"bus"), w.node(a,"link"), w.node(b,"link"));
    w.bind(x,y); w.bind(z,q);
    assert_eq!(w.negotiate().unwrap().params::<Vec<usize>>("b"), Some(&vec![8,64]));
}
#[test] fn interleaved_same_named_ports_not_cross_matched() {
    let mut w = Wrapper::new("soc");
    let a0 = w.add(src("lane0", 8, 1)); let b0 = w.add(sink("mem0", 4));
    let a1 = w.add(src("lane1", 64, 2)); let b1 = w.add(sink("mem1", 4));
    // Interleave binds in reverse declaration order.
    let (s1,t1,s0,t0) = (w.node(a1,"port"), w.node(b1,"port"), w.node(a0,"port"), w.node(b0,"port"));
    w.bind(s1,t1); w.bind(s0,t0);
    let d = w.negotiate().unwrap();
    let mut edges: Vec<_> = d.edges().iter().map(|e| (e.bind.clone(), e.edge.clone())).collect();
    edges.sort();
    assert!(edges[0].1.contains("width: 8"), "{edges:?}");
    assert!(edges[1].1.contains("width: 64"), "{edges:?}");
}
#[test] fn reject_attribution_names_only_failing_bind() {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("good", 8, 1)); let b = w.add(sink("good_sink", 4));
    let c = w.add(src("bad", 8, 99)); let d = w.add(sink("bad_sink", 4));
    let (x,y,z,q) = (w.node(a,"port"), w.node(b,"port"), w.node(c,"port"), w.node(d,"port"));
    w.bind(x,y); w.bind(z,q);
    let e = w.negotiate().err().unwrap();
    assert!(e.contains("bad.port -> bad_sink.port") && !e.contains("good.port"), "{e}");
}
#[test] fn check_failure_names_bind() {
    let e = { let mut w = Wrapper::new("soc");
        let a = w.add(src("a", 0, 1)); let b = w.add(sink("b", 4));
        let (s,t) = (w.node(a,"port"), w.node(b,"port")); w.bind(s,t); w.negotiate().err().unwrap() };
    assert!(e.contains("a.port -> b.port") && e.contains("width must be positive"), "{e}");
}
#[test] fn instance_named_boundary_works() {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("boundary", 8, 1)); let b = w.add(sink("b", 4));
    let (s,t) = (w.node(a,"port"), w.node(b,"port")); w.bind(s,t);
    assert!(w.negotiate().is_ok());
}
#[test] fn failed_negotiation_rebuild_retry_succeeds() {
    assert!(pair(99, 4).negotiate().is_err());
    assert!(pair(2, 4).negotiate().is_ok());
}
#[test] fn heterogeneous_params_coexist() {
    let mut w = Wrapper::new("soc");
    let a = w.add(GeneratorDef::new("a").node(NodeDef::outward_fixed::<Bus>("port", Down{width:8,req:1}))
        .params(|e| Ok(e.edge::<Bus>("port")?.width)));
    let b = w.add(GeneratorDef::new("b").node(NodeDef::inward_fixed::<Bus>("port", Up{max:4}))
        .params(|e| Ok(format!("depth={}", e.edge::<Bus>("port")?.depth))));
    let (s,t) = (w.node(a,"port"), w.node(b,"port")); w.bind(s,t);
    let d = w.negotiate().unwrap();
    assert_eq!(d.params::<usize>("a"), Some(&8));
    assert_eq!(d.params::<String>("b").map(|s| s.as_str()), Some("depth=1"));
    assert_eq!(d.params::<String>("a"), None);
    assert_eq!(d.params::<usize>("missing"), None);
}
#[test] fn derive_reading_unknown_node_named() {
    let mut w = Wrapper::new("soc");
    let a = w.add(GeneratorDef::new("a")
        .node(NodeDef::outward_derive::<Bus>("out", |v: &ParamView| Ok(Down{width:8, req: v.up::<Bus>("sibling")?.max})))
        .params(|_| Ok(())));
    let b = w.add(sink("b", 4));
    let (s,t) = (w.node(a,"out"), w.node(b,"port")); w.bind(s,t);
    let e = w.negotiate().err().unwrap();
    assert!(e.contains("derive a.out") && e.contains("sibling"), "{e}");
}
#[test] fn params_reading_unknown_edge_named() {
    let mut w = Wrapper::new("soc");
    let a = w.add(src("a", 8, 1));
    let b = w.add(GeneratorDef::new("b").node(NodeDef::inward_fixed::<Bus>("port", Up{max:4}))
        .params(|e| Ok(e.edge::<Bus>("other")?.depth)));
    let (s,t) = (w.node(a,"port"), w.node(b,"port")); w.bind(s,t);
    let e = w.negotiate().err().unwrap();
    assert!(e.contains("parameter assembly") && e.contains("other"), "{e}");
}
#[test] fn boundary_awaiting_peer_is_pending() {
    let mut w = Wrapper::new("ip");
    w.add(GeneratorDef::new("dev").node(NodeDef::boundary_inward::<Bus>("port", Up{max:4}, None)).params(|_| Ok(())));
    let d = w.negotiate().unwrap();
    assert_eq!(d.pending().len(), 1);
    assert!(d.pending()[0].contains("dev.port"), "{:?}", d.pending());
}
#[test] fn foreign_node_handle_rejected() {
    // NodeRef captured from another wrapper must not silently bind
    // by index in this wrapper (Syntheke foreign-handle cases).
    let mut other = Wrapper::new("other");
    let oa = other.add(src("a", 8, 1));
    let foreign = other.node(oa, "port");
    let mut w = Wrapper::new("soc");
    let _a = w.add(src("a", 64, 1)); let b = w.add(sink("b", 4));
    let t = w.node(b, "port"); w.bind(foreign, t);
    let e = w.negotiate().err().expect("foreign handle must reject");
    assert!(e.contains("foreign"), "{e}");
}
#[test] #[should_panic(expected = "no interface contract")]
fn empty_contract_rejected() { let _ = NodeDef::outward_fixed::<NoContract>("p", Down{width:8,req:1}); }
#[test] #[should_panic(expected = "specialization set")]
fn empty_specialization_set_rejected() {
    let _ = GeneratorDef::new("a").specialization::<usize>("W", &[], |p| *p);
}
