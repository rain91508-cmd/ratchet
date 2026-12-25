//! SoC example: cpu -> queue (ram-shaped) negotiated composition
//! lowering to ordinary elaboration. Depth negotiated, dispatched
//! via specialize! over ram's declared set [4, 8, 16]; contract
//! QueueIfc required on the node (Q2), bind_contract wiring.

use ratchet::{
    bind_contract, cl_component, cl_impl, CompHandle, ContractCaller, Next, Sim,
};
use ratchet_compose::{Check, ComposeResult, GeneratorDef, NodeDef, Protocol, Wrapper};
use ratchet_stdlib::{queue_ifc, BypassQueueCL, QueueIfcEnq};

#[derive(Clone, Debug, PartialEq)]
struct BusDown {
    width: usize,
    depth_req: usize,
}
#[derive(Clone, Debug, PartialEq)]
struct BusUp {
    max_depth: usize,
    base: u64,
}
#[derive(Clone, Debug, PartialEq)]
struct BusEdge {
    width: usize,
    depth: usize,
    base: u64,
}

struct Bus;
impl Protocol for Bus {
    const CONTRACT: &'static str = "QueueIfc";
    type Down = BusDown;
    type Up = BusUp;
    type Edge = BusEdge;
    fn negotiate(down: &BusDown, up: &BusUp, check: &mut Check) -> ComposeResult<BusEdge> {
        check.check(down.width == 64, format!("width {} != 64", down.width));
        if down.depth_req > up.max_depth {
            return Err(format!("depth_req {} exceeds max_depth {}", down.depth_req, up.max_depth));
        }
        Ok(BusEdge { width: down.width, depth: down.depth_req, base: up.base })
    }
}

#[cl_component]
pub struct CpuCL {
    #[caller]
    pub enq: ContractCaller<QueueIfcEnq<u64>>,
    #[caller]
    pub deq: ContractCaller<queue_ifc::Deq<u64>>,
    #[state(default = 0)]
    pub sent: u64,
    #[next]
    pub sent_next: Next<u64>,
    #[state(default = 0)]
    pub got: u64,
    #[next]
    pub got_next: Next<u64>,
    #[state(default = false)]
    pub done: bool,
    #[next]
    pub done_next: Next<bool>,
}

impl CpuCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CpuCL {
    #[once]
    pub fn up(&mut self) {
        if self.sent < 3 {
            if self.enq.try_call(self.sent + 10).is_some() {
                self.sent_next.set(self.sent + 1);
            }
        } else if !self.done {
            if let Some(v) = self.deq.try_call(()) {
                self.got_next.set(v);
                self.done_next.set(true);
            }
        }
    }
}

#[derive(Debug)]
struct RamParams {
    depth: usize,
    base: u64,
}

/// Queue handle erased over depth specialization for bind wiring.
enum QueueHandle {
    D4(CompHandle<BypassQueueCL<u64, 4>>),
    D8(CompHandle<BypassQueueCL<u64, 8>>),
    D16(CompHandle<BypassQueueCL<u64, 16>>),
}

fn main() {
    let mut w = Wrapper::new("soc");
    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<Bus>("bus", BusDown { width: 64, depth_req: 8 }))
            .params(|e| Ok(e.edge::<Bus>("bus")?.width))
            .elaborate(|_: &usize, sim: &mut Sim| Ok(sim.add_named("cpu", CpuCL::construct()))),
    );
    let ram = w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::inward_fixed::<Bus>(
                "port",
                BusUp { max_depth: 16, base: 0x8000_0000 },
            ))
            .params(|e| {
                let edge = e.edge::<Bus>("port")?;
                Ok(RamParams { depth: edge.depth, base: edge.base })
            })
            .specialization::<RamParams>("DEPTH", &[4, 8, 16], |p| p.depth)
            .elaborate(|p: &RamParams, sim: &mut Sim| {
                assert_eq!(p.base, 0x8000_0000);
                let depth = p.depth;
                Ok(ratchet::specialize!(depth in [4, 8, 16] => DEPTH {
                    match DEPTH {
                        4 => QueueHandle::D4(sim.add_named("ram", BypassQueueCL::<u64, 4>::construct())),
                        8 => QueueHandle::D8(sim.add_named("ram", BypassQueueCL::<u64, 8>::construct())),
                        _ => QueueHandle::D16(sim.add_named("ram", BypassQueueCL::<u64, 16>::construct())),
                    }
                }))
            }),
    );
    let (s, t) = (w.node(cpu, "bus"), w.node(ram, "port"));
    w.bind_with::<CompHandle<CpuCL>, QueueHandle>(s, t, |cpu, ram, _sim| {
        match ram {
            QueueHandle::D4(q) => {
                bind_contract(&mut cpu.borrow_mut().enq, q, BypassQueueCL::enq_ref());
                bind_contract(&mut cpu.borrow_mut().deq, q, BypassQueueCL::deq_ref());
            }
            QueueHandle::D8(q) => {
                bind_contract(&mut cpu.borrow_mut().enq, q, BypassQueueCL::enq_ref());
                bind_contract(&mut cpu.borrow_mut().deq, q, BypassQueueCL::deq_ref());
            }
            QueueHandle::D16(q) => {
                bind_contract(&mut cpu.borrow_mut().enq, q, BypassQueueCL::enq_ref());
                bind_contract(&mut cpu.borrow_mut().deq, q, BypassQueueCL::deq_ref());
            }
        }
        Ok(())
    });

    let design = w.negotiate().expect("negotiate");
    for e in design.edges() {
        println!("settled {} [{}] {}", e.bind, e.contract, e.edge);
    }
    let mut sim = Sim::new();
    let handles = design.elaborate(&mut sim).expect("elaborate");
    sim.elaborate().expect("sim elaborate");
    let cpu = handles["cpu"].downcast_ref::<CompHandle<CpuCL>>().expect("cpu handle").clone();
    for _ in 0..20 {
        sim.tick();
        if cpu.borrow().done {
            break;
        }
    }
    assert!(cpu.borrow().done, "soc example never delivered");
    assert_eq!(cpu.borrow().got, 10);
    println!("soc ok: got={}", cpu.borrow().got);
}
