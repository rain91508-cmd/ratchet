//! Composition P3: stdlib protocols (queue/bus/address-map),
//! address allocation conflicts, frozen pending-base resolution,
//! snapshot edge records.

use ratchet::Sim;
use ratchet_compose::protocols::{
    check_address_map, AddressDown, AddressEdge, AddressMapProtocol, AddressUp, BusDown,
    BusProtocol, BusUp, QueueDown, QueueProtocol, QueueUp,
};
use ratchet_compose::{GeneratorDef, NodeDef, Wrapper};

fn two_gen<P: ratchet_compose::Protocol>(down: P::Down, up: P::Up) -> Wrapper {
    let mut w = Wrapper::new("soc");
    let a = w.add(
        GeneratorDef::new("initiator")
            .node(NodeDef::outward_fixed::<P>("out", down))
            .params(|_| Ok(())),
    );
    let b = w.add(
        GeneratorDef::new("responder")
            .node(NodeDef::inward_fixed::<P>("in", up))
            .params(|e| Ok(e.edge::<P>("in")?.clone())),
    );
    let (s, t) = (w.node(a, "out"), w.node(b, "in"));
    w.bind(s, t);
    w
}

#[test]
fn p3_queue_negotiate_and_reject() {
    let design = two_gen::<QueueProtocol>(
        QueueDown { depth_req: 8, elem_width: 64 },
        QueueUp { max_depth: 16, elem_width: 64 },
    )
    .negotiate()
    .expect("negotiate");
    assert_eq!(design.edges()[0].contract, "QueueIfc");
    assert!(design.edges()[0].edge.contains("depth: 8"), "{}", design.edges()[0].edge);

    let err = two_gen::<QueueProtocol>(
        QueueDown { depth_req: 32, elem_width: 64 },
        QueueUp { max_depth: 16, elem_width: 64 },
    )
    .negotiate()
    .err()
    .expect("depth reject");
    assert!(err.contains("initiator.out -> responder.in"), "{err}");
    assert!(err.contains("depth_req 32 exceeds max_depth 16"), "{err}");

    let err = two_gen::<QueueProtocol>(
        QueueDown { depth_req: 8, elem_width: 32 },
        QueueUp { max_depth: 16, elem_width: 64 },
    )
    .negotiate()
    .err()
    .expect("width reject");
    assert!(err.contains("element width mismatch: producer 32 vs queue 64"), "{err}");
}

#[test]
fn p3_bus_negotiate_and_reject() {
    let down = BusDown { width: 64, addr_width: 32, max_latency: 1, writes: true };
    let design = two_gen::<BusProtocol>(
        down.clone(),
        BusUp { width: 64, addr_width: 32, latency: 1, read_only: false },
    )
    .negotiate()
    .expect("negotiate");
    assert_eq!(design.edges()[0].contract, "BusIfc");

    let err = two_gen::<BusProtocol>(
        down.clone(),
        BusUp { width: 32, addr_width: 32, latency: 0, read_only: false },
    )
    .negotiate()
    .err()
    .expect("width reject");
    assert!(err.contains("bus width mismatch: initiator 64 vs responder 32"), "{err}");

    let err = two_gen::<BusProtocol>(
        down.clone(),
        BusUp { width: 64, addr_width: 32, latency: 4, read_only: false },
    )
    .negotiate()
    .err()
    .expect("latency reject");
    assert!(err.contains("latency 4 exceeds initiator max_latency 1"), "{err}");

    let err = two_gen::<BusProtocol>(
        down,
        BusUp { width: 64, addr_width: 32, latency: 0, read_only: true },
    )
    .negotiate()
    .err()
    .expect("read-only reject");
    assert!(err.contains("initiator writes but responder is read-only"), "{err}");
}

#[test]
fn p3_address_allocate_and_reject() {
    let design = two_gen::<AddressMapProtocol>(
        AddressDown { base: Some(0x8000_0000), window: 0x1_0000 },
        AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
    )
    .negotiate()
    .expect("negotiate");
    assert_eq!(design.edges()[0].contract, "AddressMapIfc");
    assert_eq!(
        design.params::<AddressEdge>("responder"),
        Some(&AddressEdge { base: Some(0x8000_0000), size: 0x1000 })
    );

    // Extent exceeds window.
    let err = two_gen::<AddressMapProtocol>(
        AddressDown { base: Some(0x8000_0000), window: 0x1000 },
        AddressUp { extent: 0x2000, align: 0x1000, preferred_base: None },
    )
    .negotiate()
    .err()
    .expect("extent reject");
    assert!(err.contains("extent 0x2000 exceeds granted window 0x1000"), "{err}");

    // Misaligned base.
    let err = two_gen::<AddressMapProtocol>(
        AddressDown { base: Some(0x8000_0800), window: 0x1_0000 },
        AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
    )
    .negotiate()
    .err()
    .expect("align reject");
    assert!(err.contains("not aligned"), "{err}");

    // Preferred base not honored.
    let err = two_gen::<AddressMapProtocol>(
        AddressDown { base: Some(0x8000_0000), window: 0x1_0000 },
        AddressUp { extent: 0x1000, align: 0x1000, preferred_base: Some(0x0) },
    )
    .negotiate()
    .err()
    .expect("preferred reject");
    assert!(err.contains("preferred base"), "{err}");

    // Unassigned base on an internal bind: pending is boundary-only.
    let err = two_gen::<AddressMapProtocol>(
        AddressDown { base: None, window: 0x1000 },
        AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
    )
    .negotiate()
    .err()
    .expect("pending reject");
    assert!(err.contains("pending is boundary-only"), "{err}");
    assert!(err.contains("address base not yet assigned"), "{err}");
}

#[test]
fn p3_address_map_overlap_conflict_named() {
    let ram = AddressEdge { base: Some(0x8000_0000), size: 0x1_0000 };
    let uart = AddressEdge { base: Some(0x8000_8000), size: 0x1000 };
    let err = check_address_map(&[("ram", &ram), ("uart", &uart)])
        .err()
        .expect("overlap");
    assert!(err.contains("'ram' [0x80000000, 0x80010000) overlaps 'uart'"), "{err}");

    // Same allocation broadcast to a decoder copy is not a conflict.
    check_address_map(&[("ram", &ram), ("xbar.ram_map", &ram)]).expect("broadcast ok");

    let unassigned = AddressEdge { base: None, size: 0x1000 };
    let err = check_address_map(&[("uart", &unassigned)]).err().expect("unassigned");
    assert!(err.contains("device 'uart' has no assigned base"), "{err}");
}

#[test]
fn p3_address_overlap_rejected_in_allocator_assembly() {
    // Allocator grants overlapping windows; per-bind settle passes,
    // assembly check names the conflict.
    let mut w = Wrapper::new("soc");
    let alloc = w.add(
        GeneratorDef::new("alloc")
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "ram_map",
                AddressDown { base: Some(0x8000_0000), window: 0x1_0000 },
            ))
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "uart_map",
                AddressDown { base: Some(0x8000_8000), window: 0x1000 },
            ))
            .params(|e| {
                let ram = e.edge::<AddressMapProtocol>("ram_map")?.clone();
                let uart = e.edge::<AddressMapProtocol>("uart_map")?.clone();
                check_address_map(&[("ram", &ram), ("uart", &uart)])?;
                Ok(())
            }),
    );
    let ram = w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::inward_fixed::<AddressMapProtocol>(
                "map",
                AddressUp { extent: 0x1_0000, align: 0x1000, preferred_base: None },
            ))
            .params(|_| Ok(())),
    );
    let uart = w.add(
        GeneratorDef::new("uart")
            .node(NodeDef::inward_fixed::<AddressMapProtocol>(
                "map",
                AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
            ))
            .params(|_| Ok(())),
    );
    let (s, t) = (w.node(alloc, "ram_map"), w.node(ram, "map"));
    w.bind(s, t);
    let (s, t) = (w.node(alloc, "uart_map"), w.node(uart, "map"));
    w.bind(s, t);
    let err = w.negotiate().err().expect("overlap reject");
    assert!(err.contains("address map conflict"), "{err}");
    assert!(err.contains("'ram'") && err.contains("'uart'"), "{err}");
}

/// Frozen device whose base was pending at freeze time.
fn frozen_device(external: Option<AddressDown>) -> ratchet_compose::FrozenWrapper {
    let mut w = Wrapper::new("uart_ip");
    w.add(
        GeneratorDef::new("uart")
            .node(NodeDef::boundary_inward::<AddressMapProtocol>(
                "map",
                AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
                external,
            ))
            .params(|e| Ok(e.edge::<AddressMapProtocol>("map").map(|x| x.size).unwrap_or(0))),
    );
    w.negotiate().expect("negotiate ip").freeze()
}

fn place_with_base(frozen: ratchet_compose::FrozenWrapper, base: Option<u64>) -> Wrapper {
    let mut w = Wrapper::new("soc");
    let alloc = w.add(
        GeneratorDef::new("alloc")
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "uart_map",
                AddressDown { base, window: 0x1000 },
            ))
            .params(|_| Ok(())),
    );
    let uart = w.place_frozen("uart", frozen);
    let (s, t) = (w.node(alloc, "uart_map"), w.node(uart, "map"));
    w.bind(s, t);
    w
}

#[test]
fn p3_frozen_pending_base_completes_at_placement() {
    // Settled inside the IP with base pending; parent assigns.
    let frozen = frozen_device(Some(AddressDown { base: None, window: 0x1000 }));
    let design = place_with_base(frozen, Some(0x1000_0000))
        .negotiate()
        .expect("base assignment completes frozen edge");
    assert!(design.edges()[0].edge.contains("base: Some(268435456)"), "{}", design.edges()[0].edge);
    assert!(design.pending().is_empty());
}

#[test]
fn p3_frozen_awaiting_peer_base_resolves_at_placement() {
    // Boundary awaiting peer parameter at freeze; parent settles.
    let frozen = frozen_device(None);
    let design = place_with_base(frozen, Some(0x1000_0000))
        .negotiate()
        .expect("awaiting-peer resolves");
    assert_eq!(design.edges().len(), 1);
}

#[test]
fn p3_frozen_assigned_base_must_not_move() {
    // Base assigned (not pending) inside the IP: parent assigning a
    // different base changes the frozen edge.
    let frozen = frozen_device(Some(AddressDown { base: Some(0x2000_0000), window: 0x1000 }));
    let err = place_with_base(frozen, Some(0x1000_0000))
        .negotiate()
        .err()
        .expect("moved base reject");
    assert!(err.contains("changes the frozen edge"), "{err}");

    // Same base re-settles cleanly.
    let frozen = frozen_device(Some(AddressDown { base: Some(0x1000_0000), window: 0x1000 }));
    place_with_base(frozen, Some(0x1000_0000))
        .negotiate()
        .expect("same base ok");
}

#[test]
fn p3_frozen_pending_base_still_pending_in_parent_rejected() {
    let frozen = frozen_device(Some(AddressDown { base: None, window: 0x1000 }));
    let err = place_with_base(frozen, None)
        .negotiate()
        .err()
        .expect("still pending reject");
    assert!(err.contains("pending is boundary-only"), "{err}");
}

#[test]
fn p3_snapshot_records_settled_edges() {
    let design = two_gen::<AddressMapProtocol>(
        AddressDown { base: Some(0x8000_0000), window: 0x1_0000 },
        AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
    )
    .negotiate()
    .expect("negotiate");
    let mut sim = Sim::new();
    design.elaborate(&mut sim).expect("elaborate");
    sim.elaborate().expect("sim elaborate");
    let snap = sim.design_snapshot();
    assert_eq!(snap.compose_edges.len(), 1);
    let e = &snap.compose_edges[0];
    assert_eq!(e.wrapper, "soc");
    assert_eq!(e.bind, "initiator.out -> responder.in");
    assert_eq!(e.contract, "AddressMapIfc");
    assert!(e.protocol.ends_with("AddressMapProtocol"), "{}", e.protocol);
    assert!(e.edge.contains("base: Some(2147483648)"), "{}", e.edge);
}
