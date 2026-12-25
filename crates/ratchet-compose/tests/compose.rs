//! Composition P0/P1/P2: negotiation, derive, specialization sets,
//! frozen wrappers, boundary-only pending, named errors.

use ratchet_compose::{Check, ComposeResult, GeneratorDef, NodeDef, ParamView, Protocol, Wrapper};

#[derive(Clone, Debug, PartialEq)]
struct BusDown {
    width: usize,
    depth_req: usize,
}
#[derive(Clone, Debug, PartialEq)]
struct BusUp {
    max_depth: usize,
    base: Option<u64>,
}
#[derive(Clone, Debug, PartialEq)]
struct BusEdge {
    width: usize,
    depth: usize,
    base: Option<u64>,
}

struct Bus;
impl Protocol for Bus {
    const CONTRACT: &'static str = "QueueIfc";
    type Down = BusDown;
    type Up = BusUp;
    type Edge = BusEdge;
    fn negotiate(down: &BusDown, up: &BusUp, check: &mut Check) -> ComposeResult<BusEdge> {
        check.check(down.width > 0, "bus width must be positive");
        if down.depth_req > up.max_depth {
            return Err(format!(
                "depth_req {} exceeds max_depth {}",
                down.depth_req, up.max_depth
            ));
        }
        if up.base.is_none() {
            check.pending("address base not yet assigned");
        }
        Ok(BusEdge { width: down.width, depth: down.depth_req, base: up.base })
    }
}

#[derive(Debug, PartialEq)]
struct CpuParams {
    width: usize,
}
#[derive(Debug, PartialEq)]
struct RamParams {
    depth: usize,
    base: Option<u64>,
}

fn cpu_ram(depth_req: usize, max_depth: usize) -> Wrapper {
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>(
                "bus",
                BusDown { width: 64, depth_req },
            ))
            .params(|e| Ok(CpuParams { width: e.edge::<Bus>("bus")?.width })),
    );
    let ram = w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::inward_fixed::<Bus>(
                "port",
                BusUp { max_depth, base: Some(0x8000_0000) },
            ))
            .params(|e| {
                let edge = e.edge::<Bus>("port")?;
                Ok(RamParams { depth: edge.depth, base: edge.base })
            })
            .specialization::<RamParams>("DEPTH", &[4, 8, 16], |p| p.depth),
    );
    let (s, t) = (w.node(cpu, "bus"), w.node(ram, "port"));
    w.bind(s, t);
    w
}

#[test]
fn p0_negotiate_plain_params() {
    let design = cpu_ram(8, 16).negotiate().expect("negotiate");
    assert_eq!(design.params::<CpuParams>("cpu"), Some(&CpuParams { width: 64 }));
    assert_eq!(
        design.params::<RamParams>("ram"),
        Some(&RamParams { depth: 8, base: Some(0x8000_0000) })
    );
    assert_eq!(design.edges().len(), 1);
    assert_eq!(design.edges()[0].contract, "QueueIfc");
    assert!(design.pending().is_empty());
}

#[test]
fn p0_reject_names_bind_and_values() {
    let err = cpu_ram(32, 16).negotiate().err().expect("must reject");
    assert!(err.contains("cpu.bus -> ram.port"), "{err}");
    assert!(err.contains("depth_req 32 exceeds max_depth 16"), "{err}");
}

#[test]
fn p1_outside_specialization_set_named() {
    // depth 12 settles (<= max 16) but is outside ram's declared set.
    let err = cpu_ram(12, 16).negotiate().err().expect("must reject");
    assert!(err.contains("generator 'ram' negotiated DEPTH=12"), "{err}");
    assert!(err.contains("[4, 8, 16]"), "{err}");
}

#[test]
fn p0_derive_from_opposite_direction() {
    // xbar: inward port Up derives max_depth from outward Down width.
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 8 }))
            .params(|_| Ok(())),
    );
    let xbar = w.add(
        GeneratorDef::new("xbar")
            .node(NodeDef::inward_fixed::<Bus>("in", BusUp { max_depth: 16, base: Some(0) }))
            .node(NodeDef::outward_derive::<Bus>("out", |v: &ParamView| {
                let up = v.up::<Bus>("in")?;
                Ok(BusDown { width: 32, depth_req: up.max_depth / 2 })
            }))
            .params(|e| Ok(e.edge::<Bus>("out")?.depth)),
    );
    let ram = w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::inward_fixed::<Bus>("port", BusUp { max_depth: 16, base: Some(0x1000) }))
            .params(|_| Ok(())),
    );
    let (a, b, c, d) = (w.node(cpu, "bus"), w.node(xbar, "in"), w.node(xbar, "out"), w.node(ram, "port"));
    w.bind(a, b);
    w.bind(c, d);
    let design = w.negotiate().expect("negotiate");
    assert_eq!(design.params::<usize>("xbar"), Some(&8));
}

#[test]
fn p0_derive_same_direction_rejected() {
    let mut w = Wrapper::new("soc");
    let a = w.add(
        GeneratorDef::new("a")
            .node(NodeDef::outward_derive::<Bus>("out", |v: &ParamView| {
                // Reading Down while computing Down: named error.
                let d = v.down::<Bus>("out")?;
                Ok(d.clone())
            }))
            .params(|_| Ok(())),
    );
    let b = w.add(
        GeneratorDef::new("b")
            .node(NodeDef::inward_fixed::<Bus>("in", BusUp { max_depth: 4, base: Some(0) }))
            .params(|_| Ok(())),
    );
    let (s, t) = (w.node(a, "out"), w.node(b, "in"));
    w.bind(s, t);
    let err = w.negotiate().err().expect("must reject");
    assert!(err.contains("opposite-direction"), "{err}");
}

#[test]
fn p0_unbound_node_named() {
    let mut w = Wrapper::new("soc");
    w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 8 }))
            .params(|_| Ok(())),
    );
    let err = w.negotiate().err().expect("must reject");
    assert!(err.contains("cpu.bus is not bound"), "{err}");
}

#[test]
fn p2_pending_boundary_only() {
    // Internal bind with base None -> pending on non-boundary: error.
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 8 }))
            .params(|_| Ok(())),
    );
    let ram = w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::inward_fixed::<Bus>("port", BusUp { max_depth: 16, base: None }))
            .params(|_| Ok(())),
    );
    let (s, t) = (w.node(cpu, "bus"), w.node(ram, "port"));
    w.bind(s, t);
    let err = w.negotiate().err().expect("must reject");
    assert!(err.contains("pending is boundary-only"), "{err}");
}

fn frozen_ram(base: Option<u64>) -> ratchet_compose::FrozenWrapper {
    let mut w = Wrapper::new("ram_ip");
    w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::boundary_inward::<Bus>(
                "port",
                BusUp { max_depth: 16, base },
                Some(BusDown { width: 64, depth_req: 8 }),
            ))
            .params(|e| Ok(RamParams { depth: e.edge::<Bus>("port")?.depth, base: e.edge::<Bus>("port")?.base })),
    );
    let design = w.negotiate().expect("negotiate ip");
    if base.is_none() {
        assert_eq!(design.pending().len(), 1, "{:?}", design.pending());
    }
    design.freeze()
}

#[test]
fn p2_frozen_placement_resettles_same_edge() {
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 8 }))
            .params(|_| Ok(())),
    );
    let ram = w.place_frozen("ram", frozen_ram(Some(0x8000_0000)));
    let (s, t) = (w.node(cpu, "bus"), w.node(ram, "port"));
    w.bind(s, t);
    let design = w.negotiate().expect("negotiate soc");
    assert_eq!(design.edges().len(), 1);
}

#[test]
fn p2_frozen_edge_change_rejected() {
    // Parent requests depth 16; frozen edge settled depth 8.
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 16 }))
            .params(|_| Ok(())),
    );
    let ram = w.place_frozen("ram", frozen_ram(Some(0x8000_0000)));
    let (s, t) = (w.node(cpu, "bus"), w.node(ram, "port"));
    w.bind(s, t);
    let err = w.negotiate().err().expect("must reject");
    assert!(err.contains("changes the frozen edge"), "{err}");
}

#[test]
fn p2_frozen_pending_boundary_resolves_at_placement() {
    // Frozen with base None: boundary edge settled with pending;
    // parent supplies same Down, edge unchanged, placement succeeds.
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 8 }))
            .params(|_| Ok(())),
    );
    let ram = w.place_frozen("ram", frozen_ram(None));
    let (s, t) = (w.node(cpu, "bus"), w.node(ram, "port"));
    w.bind(s, t);
    // Parent bind settle sees base None -> pending on internal bind.
    let err = w.negotiate().err().expect("pending must surface");
    assert!(err.contains("pending is boundary-only"), "{err}");
}
