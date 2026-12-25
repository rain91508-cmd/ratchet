//! Composition formal gate acceptance: negotiated
//! parameters/contracts for the stdlib protocols.
//!
//! 1. Differential: the spec classifiers in
//!    `ratchet_formal::compose_gate` vs the real
//!    `negotiate` / `frozen_edge_accepts` /
//!    `check_address_map`, exhaustive over bounded domains
//!    plus boundary values (usize::MAX, wrapping address
//!    regions, region ending exactly at 2^64).
//! 2. Wrapper differential: settled queue depth reaches
//!    parameter assembly exactly, specialization-set
//!    validation rejects outside-set depths by name, and
//!    the settled edge records the QueueIfc contract.
//! 3. Contract link: every protocol CONTRACT names a
//!    `#[cl_interface]` trait declared exactly once in
//!    ratchet-stdlib; a bogus name is not in the set
//!    (mutation control).
//! 4. SMT obligations discharge UNSAT pair-required and
//!    mutation controls discharge SAT pair-required
//!    (solver-absent = skip-with-lines via `solver_gate`).

use ratchet_compose::protocols::{
    check_address_map, AddressDown, AddressEdge, AddressMapProtocol, AddressUp, BusDown,
    BusProtocol, BusUp, QueueDown, QueueEdge, QueueProtocol, QueueUp,
};
use ratchet_compose::{Check, GeneratorDef, NodeDef, Protocol, Wrapper};
use ratchet_formal::compose_gate::{
    address_map_accepts, address_outcome, bus_outcome, contract_names, frozen_accepts,
    mutation_controls, obligations, queue_outcome, Outcome,
};
use ratchet_formal::{solver_gate, SolverConfig};

/// Classify a real negotiate call exactly as settle does:
/// error or failed check rejects, pending checks record
/// pending, otherwise accept.
fn actual<P: Protocol>(down: &P::Down, up: &P::Up) -> Outcome<P::Edge> {
    let mut check = Check::default();
    match P::negotiate(down, up, &mut check) {
        Err(_) => Outcome::Reject,
        Ok(_) if !check.failures().is_empty() => Outcome::Reject,
        Ok(edge) if !check.pending_checks().is_empty() => Outcome::Pending(edge),
        Ok(edge) => Outcome::Accept(edge),
    }
}

#[test]
fn queue_differential_exhaustive_and_boundary() {
    let mut cases = 0usize;
    for req in 0..=8usize {
        for max in 0..=8usize {
            for dw in [0usize, 8, 16] {
                for uw in [0usize, 8, 16] {
                    let down = QueueDown {
                        depth_req: req,
                        elem_width: dw,
                    };
                    let up = QueueUp {
                        max_depth: max,
                        elem_width: uw,
                    };
                    assert_eq!(
                        queue_outcome(&down, &up),
                        actual::<QueueProtocol>(&down, &up),
                        "queue req={req} max={max} dw={dw} uw={uw}"
                    );
                    cases += 1;
                }
            }
        }
    }
    for req in [0usize, 1, usize::MAX - 1, usize::MAX] {
        for max in [0usize, 1, usize::MAX - 1, usize::MAX] {
            for w in [0usize, usize::MAX] {
                let down = QueueDown {
                    depth_req: req,
                    elem_width: w,
                };
                let up = QueueUp {
                    max_depth: max,
                    elem_width: w,
                };
                assert_eq!(
                    queue_outcome(&down, &up),
                    actual::<QueueProtocol>(&down, &up),
                    "queue boundary req={req} max={max} w={w}"
                );
                cases += 1;
            }
        }
    }
    eprintln!("queue differential: {cases} cases agree");
}

#[test]
fn bus_differential_exhaustive_and_boundary() {
    let mut cases = 0usize;
    for width in [0usize, 8, 16] {
        for up_width in [0usize, 8, 16] {
            for addr in [0usize, 12, 32] {
                for up_addr in [0usize, 12, 32] {
                    for max_latency in [0usize, 1, 2, 5] {
                        for latency in [0usize, 1, 2, 5] {
                            for writes in [false, true] {
                                for read_only in [false, true] {
                                    let down = BusDown {
                                        width,
                                        addr_width: addr,
                                        max_latency,
                                        writes,
                                    };
                                    let up = BusUp {
                                        width: up_width,
                                        addr_width: up_addr,
                                        latency,
                                        read_only,
                                    };
                                    assert_eq!(
                                        bus_outcome(&down, &up),
                                        actual::<BusProtocol>(&down, &up),
                                        "bus {down:?} {up:?}"
                                    );
                                    cases += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let down = BusDown {
        width: usize::MAX,
        addr_width: usize::MAX,
        max_latency: usize::MAX,
        writes: true,
    };
    let up = BusUp {
        width: usize::MAX,
        addr_width: usize::MAX,
        latency: usize::MAX,
        read_only: false,
    };
    assert_eq!(
        bus_outcome(&down, &up),
        actual::<BusProtocol>(&down, &up)
    );
    eprintln!("bus differential: {} cases agree", cases + 1);
}

#[test]
fn address_differential_exhaustive_and_boundary() {
    let mut cases = 0usize;
    let bases = [
        None,
        Some(0u64),
        Some(1),
        Some(0x800),
        Some(0x1000),
        Some(u64::MAX - 0xfff),
    ];
    for base in bases {
        for window in [0u64, 0x1000, 0x2000] {
            for extent in [0u64, 1, 0x800, 0x1000, 0x2000] {
                for align in [0u64, 1, 2, 3, 0x1000] {
                    for preferred_base in [None, Some(0u64), Some(0x1000)] {
                        let down = AddressDown { base, window };
                        let up = AddressUp {
                            extent,
                            align,
                            preferred_base,
                        };
                        assert_eq!(
                            address_outcome(&down, &up),
                            actual::<AddressMapProtocol>(&down, &up),
                            "address {down:?} {up:?}"
                        );
                        cases += 1;
                    }
                }
            }
        }
    }
    // Boundary: region ending exactly at 2^64 accepts; a
    // window wrapping past it rejects by name; pending
    // base with a preferred base stays pending (preference
    // checked at completion, not while unassigned).
    let top = AddressDown {
        base: Some(u64::MAX - 0xfff),
        window: 0x1000,
    };
    let up = AddressUp {
        extent: 0x1000,
        align: 0x1000,
        preferred_base: None,
    };
    assert_eq!(
        address_outcome(&top, &up),
        Outcome::Accept(AddressEdge {
            base: Some(u64::MAX - 0xfff),
            size: 0x1000
        })
    );
    assert_eq!(
        address_outcome(&top, &up),
        actual::<AddressMapProtocol>(&top, &up)
    );
    let wrapping = AddressDown {
        base: Some(u64::MAX - 3),
        window: 16,
    };
    let up = AddressUp {
        extent: 8,
        align: 1,
        preferred_base: None,
    };
    assert_eq!(address_outcome(&wrapping, &up), Outcome::Reject);
    let mut check = Check::default();
    let err = AddressMapProtocol::negotiate(&wrapping, &up, &mut check)
        .err()
        .expect("wrapping window rejects");
    assert!(err.contains("wraps the address space"), "{err}");
    let pending = AddressDown {
        base: None,
        window: 0x1000,
    };
    let up = AddressUp {
        extent: 0x1000,
        align: 0x1000,
        preferred_base: Some(0x8000_0000),
    };
    assert_eq!(
        address_outcome(&pending, &up),
        actual::<AddressMapProtocol>(&pending, &up)
    );
    assert!(matches!(
        address_outcome(&pending, &up),
        Outcome::Pending(_)
    ));
    eprintln!("address differential: {} cases agree", cases + 3);
}

#[test]
fn frozen_and_address_map_differential() {
    let mut cases = 0usize;
    let edges: Vec<AddressEdge> = [None, Some(0u64), Some(0x1000)]
        .into_iter()
        .flat_map(|base| {
            [0u64, 0x1000, 0x2000]
                .into_iter()
                .map(move |size| AddressEdge { base, size })
        })
        .collect();
    for frozen in &edges {
        for resettled in &edges {
            assert_eq!(
                frozen_accepts(frozen, resettled),
                AddressMapProtocol::frozen_edge_accepts(frozen, resettled),
                "frozen {frozen:?} -> {resettled:?}"
            );
            cases += 1;
        }
    }

    // Pairs and triples over assigned/unassigned/empty/
    // wrapping regions.
    let regions: Vec<AddressEdge> = [None, Some(0u64), Some(4), Some(8), Some(12)]
        .into_iter()
        .flat_map(|base| {
            [0u64, 4, 8]
                .into_iter()
                .map(move |size| AddressEdge { base, size })
        })
        .collect();
    for a in &regions {
        for b in &regions {
            let spec = address_map_accepts(&[a.clone(), b.clone()]);
            let real = check_address_map(&[("a", a), ("b", b)]).is_ok();
            assert_eq!(spec, real, "map pair {a:?} {b:?}");
            cases += 1;
        }
    }
    let assigned: Vec<AddressEdge> = [0u64, 4, 8]
        .into_iter()
        .flat_map(|base| {
            [0u64, 4, 8].into_iter().map(move |size| AddressEdge {
                base: Some(base),
                size,
            })
        })
        .collect();
    for a in &assigned {
        for b in &assigned {
            for c in &assigned {
                let spec = address_map_accepts(&[a.clone(), b.clone(), c.clone()]);
                let real = check_address_map(&[("a", a), ("b", b), ("c", c)]).is_ok();
                assert_eq!(spec, real, "map triple {a:?} {b:?} {c:?}");
                cases += 1;
            }
        }
    }
    // Wrapping region rejects by name; top-of-space
    // region beside a low region accepts (no aliasing).
    let wrap = AddressEdge {
        base: Some(u64::MAX - 3),
        size: 8,
    };
    let low = AddressEdge {
        base: Some(0),
        size: 8,
    };
    assert!(!address_map_accepts(&[wrap.clone(), low.clone()]));
    let err = check_address_map(&[("wrap", &wrap), ("low", &low)])
        .err()
        .expect("wrapping region rejects");
    assert!(err.contains("wraps the address space"), "{err}");
    let top = AddressEdge {
        base: Some(u64::MAX - 7),
        size: 8,
    };
    assert!(address_map_accepts(&[top.clone(), low.clone()]));
    assert!(check_address_map(&[("top", &top), ("low", &low)]).is_ok());
    eprintln!("frozen/address-map differential: {} cases agree", cases + 2);
}

#[test]
fn wrapper_settled_depth_specialization_and_contract() {
    // Negotiated queue depth reaches parameter assembly
    // exactly; the declared specialization set {2, 4}
    // rejects other settled depths by name (never silent
    // widening); settled edge records the contract.
    let mut cases = 0usize;
    for req in 0..=6usize {
        for max in 0..=6usize {
            for (dw, uw) in [(8usize, 8usize), (8, 16)] {
                let down = QueueDown {
                    depth_req: req,
                    elem_width: dw,
                };
                let up = QueueUp {
                    max_depth: max,
                    elem_width: uw,
                };
                let protocol_ok = matches!(queue_outcome(&down, &up), Outcome::Accept(_));
                let spec_ok = protocol_ok && [2usize, 4].contains(&req);
                let mut w = Wrapper::new("soc");
                let a = w.add(
                    GeneratorDef::new("producer")
                        .node(NodeDef::outward_fixed::<QueueProtocol>("out", down))
                        .params(|_| Ok(())),
                );
                let b = w.add(
                    GeneratorDef::new("queue")
                        .node(NodeDef::inward_fixed::<QueueProtocol>("in", up))
                        .params(|e| Ok(e.edge::<QueueProtocol>("in")?.clone()))
                        .specialization::<QueueEdge>("depth", &[2, 4], |e| e.depth),
                );
                let (s, t) = (w.node(a, "out"), w.node(b, "in"));
                w.bind(s, t);
                match w.negotiate() {
                    Ok(design) => {
                        assert!(spec_ok, "req={req} max={max} dw={dw} uw={uw} accepted");
                        assert_eq!(
                            design.params::<QueueEdge>("queue"),
                            Some(&QueueEdge {
                                depth: req,
                                elem_width: dw
                            })
                        );
                        assert_eq!(design.edges()[0].contract, "QueueIfc");
                        assert!(
                            design.edges()[0].protocol.ends_with("::QueueProtocol"),
                            "{}",
                            design.edges()[0].protocol
                        );
                    }
                    Err(err) => {
                        assert!(!spec_ok, "req={req} max={max} dw={dw} uw={uw}: {err}");
                        if protocol_ok {
                            assert!(
                                err.contains("specialization") || err.contains("depth"),
                                "outside-set rejection names parameter: {err}"
                            );
                        }
                    }
                }
                cases += 1;
            }
        }
    }
    eprintln!("wrapper queue differential: {cases} cases agree");
}

#[test]
fn contract_names_link_to_stdlib_interfaces() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../ratchet-stdlib/src/lib.rs");
    let src = std::fs::read_to_string(&path).expect("stdlib source");
    let mut interfaces: Vec<String> = Vec::new();
    let mut lines = src.lines().peekable();
    while let Some(line) = lines.next() {
        if line.trim() == "#[cl_interface]" {
            // Next non-empty line declares the trait.
            for next in lines.by_ref() {
                let next = next.trim();
                if next.is_empty() {
                    continue;
                }
                let name = next
                    .strip_prefix("pub trait ")
                    .unwrap_or_else(|| panic!("cl_interface followed by: {next}"))
                    .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .next()
                    .expect("trait name")
                    .to_string();
                interfaces.push(name);
                break;
            }
        }
    }
    assert!(!interfaces.is_empty(), "stdlib declares cl_interfaces");
    for (protocol, contract) in contract_names() {
        assert_eq!(
            interfaces.iter().filter(|n| n.as_str() == contract).count(),
            1,
            "{protocol} CONTRACT {contract} declared exactly once in stdlib {interfaces:?}"
        );
    }
    // Mutation control: a bogus contract name is caught.
    assert!(!interfaces.iter().any(|n| n == "NoSuchIfc"));
    eprintln!("contract link: {interfaces:?}");
}

#[test]
fn smt_obligations_pair_required() {
    if !solver_gate("compose_gate obligations") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("solver config");
    let mut discharged = 0usize;
    for obligation in obligations().into_iter().chain(mutation_controls()) {
        let results = cfg
            .check(&obligation.query)
            .unwrap_or_else(|e| panic!("{}: discharge: {e}", obligation.name));
        assert_eq!(
            results.len(),
            2,
            "{}: pair-required engines",
            obligation.name
        );
        for r in &results {
            eprintln!(
                "compose {}: {} {} in {:?}",
                obligation.name,
                r.solver,
                if r.is_unsat() {
                    "UNSAT"
                } else if r.is_sat() {
                    "SAT"
                } else {
                    "Unknown"
                },
                r.elapsed
            );
            if obligation.expect_sat {
                assert!(
                    r.is_sat(),
                    "{}: {} mutation control not SAT: {:?}",
                    obligation.name,
                    r.solver,
                    r.verdict
                );
            } else {
                assert!(
                    r.is_unsat(),
                    "{}: {} obligation not UNSAT: {:?}",
                    obligation.name,
                    r.solver,
                    r.verdict
                );
            }
        }
        discharged += 1;
    }
    eprintln!("compose gate: {discharged} obligations/controls discharged pair-required");
}
