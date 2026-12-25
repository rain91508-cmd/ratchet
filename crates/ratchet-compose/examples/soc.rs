//! Fuller SoC example (P3): cpu -> queue + xbar -> ram + uart,
//! negotiated with the stdlib protocols (queue / bus / address-map
//! over QueueIfc / BusIfc / AddressMapIfc), lowering to ordinary
//! elaboration. Queue depth negotiated + dispatched via
//! specialize! over the queue generator's declared set; bus widths
//! and latency negotiated per port (xbar outward ports derive from
//! its inward port); address bases assigned by an allocator
//! generator, overlap-checked over all settled edges; uart is a
//! frozen IP wrapper whose base was pending at freeze time and
//! completes at placement when the allocator assigns it. Settled
//! edges export to the design snapshot.

use ratchet::{
    bind_contract, cl_component, cl_impl, CompHandle, ContractCaller, Next, Pending, Sim,
};
use ratchet_compose::protocols::{
    check_address_map, AddressDown, AddressEdge, AddressMapProtocol, AddressUp, BusDown,
    BusProtocol, BusUp, QueueDown, QueueProtocol, QueueUp,
};
use ratchet_compose::{GeneratorDef, NodeDef, ParamView, Wrapper};
use ratchet_stdlib::{
    bus_ifc, queue_ifc, BusAccess, BusIfc, BusIfcAccess, BypassQueueCL, QueueIfcEnq,
};
use std::any::Any;
use std::collections::HashMap;

const RAM_BASE: u64 = 0x8000_0000;
const UART_BASE: u64 = 0x1000_0000;

// ---------------- components ----------------

#[cl_component]
pub struct CpuCL {
    #[caller]
    pub enq: ContractCaller<QueueIfcEnq<u64>>,
    #[caller]
    pub deq: ContractCaller<queue_ifc::Deq<u64>>,
    #[caller]
    pub bus_access: ContractCaller<BusIfcAccess<u64>>,
    #[caller]
    pub bus_resp: ContractCaller<bus_ifc::Resp<u64>>,
    #[caller]
    pub bus_resp_valid: ContractCaller<bus_ifc::RespValid<u64>>,
    #[state(default = 0)]
    pub phase: u64,
    #[next]
    pub phase_next: Next<u64>,
    #[state(default = 0)]
    pub sent: u64,
    #[next]
    pub sent_next: Next<u64>,
    #[state(default = 0)]
    pub got: u64,
    #[next]
    pub got_next: Next<u64>,
    #[state(default = 0)]
    pub ram_got: u64,
    #[next]
    pub ram_got_next: Next<u64>,
    #[state(default = 0)]
    pub uart_got: u64,
    #[next]
    pub uart_got_next: Next<u64>,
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
        match self.phase {
            0 => {
                if self.sent < 3 {
                    if self.enq.try_call(self.sent + 10).is_some() {
                        self.sent_next.set(self.sent + 1);
                    }
                } else if let Some(v) = self.deq.try_call(()) {
                    self.got_next.set(v);
                    self.phase_next.set(1);
                }
            }
            1 => {
                let req = BusAccess { addr: RAM_BASE + 8, data: 0xdead, write: true };
                if self.bus_access.try_call(req).is_some() {
                    self.phase_next.set(2);
                }
            }
            2 => {
                let req = BusAccess { addr: RAM_BASE + 8, data: 0, write: false };
                if self.bus_access.try_call(req).is_some() {
                    self.phase_next.set(3);
                }
            }
            3 => {
                if self.bus_resp_valid.try_call(()) == Some(true) {
                    if let Some(v) = self.bus_resp.try_call(()) {
                        self.ram_got_next.set(v);
                        self.phase_next.set(4);
                    }
                }
            }
            4 => {
                let req = BusAccess { addr: UART_BASE, data: 0x41, write: true };
                if self.bus_access.try_call(req).is_some() {
                    self.phase_next.set(5);
                }
            }
            5 => {
                let req = BusAccess { addr: UART_BASE, data: 0, write: false };
                if self.bus_access.try_call(req).is_some() {
                    self.phase_next.set(6);
                }
            }
            6 => {
                if self.bus_resp_valid.try_call(()) == Some(true) {
                    if let Some(v) = self.bus_resp.try_call(()) {
                        self.uart_got_next.set(v);
                        self.done_next.set(true);
                        self.phase_next.set(7);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Interconnect: decodes by assigned bases (from address-map
/// edges), forwards claims in #[once] (callee bodies make no
/// interface calls, §2), polls downstream response.
#[cl_component]
pub struct XbarCL {
    #[caller]
    pub ram_access: ContractCaller<BusIfcAccess<u64>>,
    #[caller]
    pub ram_resp: ContractCaller<bus_ifc::Resp<u64>>,
    #[caller]
    pub ram_resp_valid: ContractCaller<bus_ifc::RespValid<u64>>,
    #[caller]
    pub uart_access: ContractCaller<BusIfcAccess<u64>>,
    #[caller]
    pub uart_resp: ContractCaller<bus_ifc::Resp<u64>>,
    #[caller]
    pub uart_resp_valid: ContractCaller<bus_ifc::RespValid<u64>>,
    #[pending]
    pub access_req: Pending<BusAccess<u64>>,
    #[state(default = 0)]
    pub req_addr: u64,
    #[state(default = 0)]
    pub req_data: u64,
    #[state(default = false)]
    pub req_write: bool,
    #[state(default = false)]
    pub req_valid: bool,
    #[next]
    pub req_valid_next: Next<bool>,
    #[state(default = false)]
    pub forwarded: bool,
    #[next]
    pub forwarded_next: Next<bool>,
    #[state(default = 0)]
    pub resp_data: u64,
    #[next]
    pub resp_data_next: Next<u64>,
    #[state(default = false)]
    pub resp_valid_r: bool,
    #[next]
    pub resp_valid_r_next: Next<bool>,
    pub ram_base: u64,
    pub ram_size: u64,
    pub uart_base: u64,
    pub uart_size: u64,
}

impl XbarCL {
    pub fn construct(ram: (u64, u64), uart: (u64, u64)) -> Self {
        Self::cl_new(ram.0, ram.1, uart.0, uart.1)
    }
}

#[cl_impl(implements = BusIfc<u64>)]
impl XbarCL {
    #[callee]
    pub fn access(&mut self, req: BusAccess<u64>) {
        self.access_req.set(req);
    }
    #[callee]
    pub fn resp(&self) -> u64 {
        self.resp_data
    }
    #[callee]
    pub fn resp_valid(&self) -> bool {
        self.resp_valid_r
    }
    #[once]
    pub fn forward(&mut self) {
        if self.req_valid && !self.forwarded {
            let req = BusAccess { addr: self.req_addr, data: self.req_data, write: self.req_write };
            let sent = if self.req_addr >= self.ram_base
                && self.req_addr < self.ram_base + self.ram_size
            {
                self.ram_access.try_call(req)
            } else {
                self.uart_access.try_call(req)
            };
            if sent.is_some() {
                self.forwarded_next.set(true);
            }
        } else if self.req_valid && self.forwarded {
            let to_ram = self.req_addr >= self.ram_base
                && self.req_addr < self.ram_base + self.ram_size;
            let valid = if to_ram {
                self.ram_resp_valid.try_call(())
            } else {
                self.uart_resp_valid.try_call(())
            };
            if valid == Some(true) {
                let data = if to_ram {
                    self.ram_resp.try_call(())
                } else {
                    self.uart_resp.try_call(())
                };
                if let Some(v) = data {
                    self.resp_data_next.set(v);
                    self.resp_valid_r_next.set(true);
                    self.req_valid_next.set(false);
                }
            }
        }
    }
    #[commit]
    pub fn up_state(&mut self) {
        if let Some(req) = self.access_req.try_consume() {
            self.req_addr = req.addr;
            self.req_data = req.data;
            self.req_write = req.write;
            self.req_valid = true;
            self.forwarded = false;
            self.resp_valid_r = false;
        }
    }
}

/// RAM slave: knows its assigned base (config from the settled
/// address-map edge). One contract per component today
/// (#[cl_impl] forwards one), so it carries BusIfc; AddressMapIfc
/// decode lives in the xbar's assigned regions.
#[cl_component]
pub struct RamSlaveCL {
    #[state(default = [0; 16])]
    pub mem: [u64; 16],
    #[pending]
    pub access_req: Pending<BusAccess<u64>>,
    #[state(default = 0)]
    pub resp_data: u64,
    #[state(default = false)]
    pub resp_valid_r: bool,
    pub base_addr: u64,
    pub size: u64,
}

impl RamSlaveCL {
    pub fn construct(base_addr: u64, size: u64) -> Self {
        Self::cl_new(base_addr, size)
    }
}

#[cl_impl(implements = BusIfc<u64>)]
impl RamSlaveCL {
    #[callee]
    pub fn access(&mut self, req: BusAccess<u64>) {
        self.access_req.set(req);
    }
    #[callee]
    pub fn resp(&self) -> u64 {
        self.resp_data
    }
    #[callee]
    pub fn resp_valid(&self) -> bool {
        self.resp_valid_r
    }
    #[commit]
    pub fn up_state(&mut self) {
        if let Some(req) = self.access_req.try_consume() {
            let idx = ((req.addr - self.base_addr) / 8) as usize % 16;
            if req.write {
                self.mem[idx] = req.data;
                self.resp_data = 0;
            } else {
                self.resp_data = self.mem[idx];
            }
            self.resp_valid_r = true;
        }
    }
}

/// UART IP: one register, does not decode its own base.
#[cl_component]
pub struct UartCL {
    #[state(default = 0)]
    pub reg: u64,
    #[pending]
    pub access_req: Pending<BusAccess<u64>>,
    #[state(default = 0)]
    pub resp_data: u64,
    #[state(default = false)]
    pub resp_valid_r: bool,
}

impl UartCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl(implements = BusIfc<u64>)]
impl UartCL {
    #[callee]
    pub fn access(&mut self, req: BusAccess<u64>) {
        self.access_req.set(req);
    }
    #[callee]
    pub fn resp(&self) -> u64 {
        self.resp_data
    }
    #[callee]
    pub fn resp_valid(&self) -> bool {
        self.resp_valid_r
    }
    #[commit]
    pub fn up_state(&mut self) {
        if let Some(req) = self.access_req.try_consume() {
            if req.write {
                self.reg = req.data;
                self.resp_data = 0;
            } else {
                self.resp_data = self.reg;
            }
            self.resp_valid_r = true;
        }
    }
}

// ---------------- composition ----------------

enum QueueHandle {
    D4(CompHandle<BypassQueueCL<u64, 4>>),
    D8(CompHandle<BypassQueueCL<u64, 8>>),
    D16(CompHandle<BypassQueueCL<u64, 16>>),
}

fn bus_down() -> BusDown {
    BusDown { width: 64, addr_width: 32, max_latency: 1, writes: true }
}
fn bus_up(latency: usize) -> BusUp {
    BusUp { width: 64, addr_width: 32, latency, read_only: false }
}

/// Frozen uart IP: bus + address-map boundaries; base pending at
/// freeze (allocator assigns at placement), interior consumes only
/// the extent.
fn frozen_uart() -> ratchet_compose::FrozenWrapper {
    let mut w = Wrapper::new("uart_ip");
    w.add(
        GeneratorDef::new("uart")
            .node(NodeDef::boundary_inward::<BusProtocol>("bus", bus_up(0), Some(bus_down())))
            .node(NodeDef::boundary_inward::<AddressMapProtocol>(
                "map",
                AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
                Some(AddressDown { base: None, window: 0x1000 }),
            ))
            .params(|e| Ok(e.edge::<AddressMapProtocol>("map")?.size))
            .elaborate(|_: &u64, sim: &mut Sim| Ok(sim.add_named("uart", UartCL::construct()))),
    );
    let design = w.negotiate().expect("negotiate uart ip");
    assert_eq!(design.pending().len(), 1, "base pending at freeze: {:?}", design.pending());
    design.freeze()
}

fn main() {
    let mut w = Wrapper::new("soc");

    let cpu = w.add(
        GeneratorDef::new("cpu")
            .node(NodeDef::outward_fixed::<QueueProtocol>(
                "q",
                QueueDown { depth_req: 8, elem_width: 64 },
            ))
            .node(NodeDef::outward_fixed::<BusProtocol>("bus", bus_down()))
            .params(|e| Ok(e.edge::<BusProtocol>("bus")?.width))
            .elaborate(|_: &usize, sim: &mut Sim| Ok(sim.add_named("cpu", CpuCL::construct()))),
    );

    let queue = w.add(
        GeneratorDef::new("queue")
            .node(NodeDef::inward_fixed::<QueueProtocol>(
                "in",
                QueueUp { max_depth: 16, elem_width: 64 },
            ))
            .params(|e| Ok(e.edge::<QueueProtocol>("in")?.depth))
            .specialization::<usize>("DEPTH", &[4, 8, 16], |p| *p)
            .elaborate(|depth: &usize, sim: &mut Sim| {
                let depth = *depth;
                Ok(ratchet::specialize!(depth in [4, 8, 16] => DEPTH {
                    match DEPTH {
                        4 => QueueHandle::D4(sim.add_named("queue", BypassQueueCL::<u64, 4>::construct())),
                        8 => QueueHandle::D8(sim.add_named("queue", BypassQueueCL::<u64, 8>::construct())),
                        _ => QueueHandle::D16(sim.add_named("queue", BypassQueueCL::<u64, 16>::construct())),
                    }
                }))
            }),
    );

    // Xbar: inward bus port + address-map copies for decode;
    // outward bus ports derive width/latency budget from inward.
    let xbar = w.add(
        GeneratorDef::new("xbar")
            .node(NodeDef::inward_fixed::<BusProtocol>("in", bus_up(0)))
            .node(NodeDef::inward_fixed::<AddressMapProtocol>(
                "ram_map",
                AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
            ))
            .node(NodeDef::inward_fixed::<AddressMapProtocol>(
                "uart_map",
                AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
            ))
            .node(NodeDef::outward_derive::<BusProtocol>("ram", |v: &ParamView| {
                let up = v.up::<BusProtocol>("in")?;
                Ok(BusDown { width: up.width, addr_width: up.addr_width, max_latency: 1, writes: true })
            }))
            .node(NodeDef::outward_derive::<BusProtocol>("uart", |v: &ParamView| {
                let up = v.up::<BusProtocol>("in")?;
                Ok(BusDown { width: up.width, addr_width: up.addr_width, max_latency: 1, writes: true })
            }))
            .params(|e| {
                let ram = e.edge::<AddressMapProtocol>("ram_map")?.clone();
                let uart = e.edge::<AddressMapProtocol>("uart_map")?.clone();
                Ok((ram, uart))
            })
            .elaborate(|p: &(AddressEdge, AddressEdge), sim: &mut Sim| {
                let ram = (p.0.base.expect("ram base assigned"), p.0.size);
                let uart = (p.1.base.expect("uart base assigned"), p.1.size);
                Ok(sim.add_named("xbar", XbarCL::construct(ram, uart)))
            }),
    );

    let ram = w.add(
        GeneratorDef::new("ram")
            .node(NodeDef::inward_fixed::<BusProtocol>("bus", bus_up(1)))
            .node(NodeDef::inward_fixed::<AddressMapProtocol>(
                "map",
                AddressUp { extent: 0x1000, align: 0x1000, preferred_base: None },
            ))
            .params(|e| Ok(e.edge::<AddressMapProtocol>("map")?.clone()))
            .elaborate(|p: &AddressEdge, sim: &mut Sim| {
                Ok(sim.add_named(
                    "ram",
                    RamSlaveCL::construct(p.base.expect("ram base assigned"), p.size),
                ))
            }),
    );

    let uart = w.place_frozen("uart", frozen_uart());

    // Allocator: grants windows/bases to devices and decode copies
    // to the xbar; overlap checked over all settled edges.
    let alloc = w.add(
        GeneratorDef::new("alloc")
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "ram_map",
                AddressDown { base: Some(RAM_BASE), window: 0x1_0000 },
            ))
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "uart_map",
                AddressDown { base: Some(UART_BASE), window: 0x1000 },
            ))
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "ram_map_x",
                AddressDown { base: Some(RAM_BASE), window: 0x1_0000 },
            ))
            .node(NodeDef::outward_fixed::<AddressMapProtocol>(
                "uart_map_x",
                AddressDown { base: Some(UART_BASE), window: 0x1000 },
            ))
            .params(|e| {
                let ram = e.edge::<AddressMapProtocol>("ram_map")?.clone();
                let uart = e.edge::<AddressMapProtocol>("uart_map")?.clone();
                let ram_x = e.edge::<AddressMapProtocol>("ram_map_x")?.clone();
                let uart_x = e.edge::<AddressMapProtocol>("uart_map_x")?.clone();
                check_address_map(&[
                    ("ram", &ram),
                    ("uart", &uart),
                    ("xbar.ram_map", &ram_x),
                    ("xbar.uart_map", &uart_x),
                ])?;
                Ok(vec![ram, uart])
            })
            .elaborate(|_: &Vec<AddressEdge>, _sim: &mut Sim| Ok(())),
    );

    // Binds + wiring (today's bind_contract).
    let (s, t) = (w.node(cpu, "q"), w.node(queue, "in"));
    w.bind_with::<CompHandle<CpuCL>, QueueHandle>(s, t, |cpu, queue, _sim| {
        match queue {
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
    let (s, t) = (w.node(cpu, "bus"), w.node(xbar, "in"));
    w.bind_with::<CompHandle<CpuCL>, CompHandle<XbarCL>>(s, t, |cpu, xbar, _sim| {
        bind_contract(&mut cpu.borrow_mut().bus_access, xbar, XbarCL::access_ref());
        bind_contract(&mut cpu.borrow_mut().bus_resp, xbar, XbarCL::resp_ref());
        bind_contract(&mut cpu.borrow_mut().bus_resp_valid, xbar, XbarCL::resp_valid_ref());
        Ok(())
    });
    let (s, t) = (w.node(xbar, "ram"), w.node(ram, "bus"));
    w.bind_with::<CompHandle<XbarCL>, CompHandle<RamSlaveCL>>(s, t, |xbar, ram, _sim| {
        bind_contract(&mut xbar.borrow_mut().ram_access, ram, RamSlaveCL::access_ref());
        bind_contract(&mut xbar.borrow_mut().ram_resp, ram, RamSlaveCL::resp_ref());
        bind_contract(&mut xbar.borrow_mut().ram_resp_valid, ram, RamSlaveCL::resp_valid_ref());
        Ok(())
    });
    // Frozen uart: handle is the interior handle map.
    let (s, t) = (w.node(xbar, "uart"), w.node(uart, "bus"));
    w.bind_with::<CompHandle<XbarCL>, HashMap<String, Box<dyn Any>>>(s, t, |xbar, inner, _sim| {
        let uart = inner["uart"].downcast_ref::<CompHandle<UartCL>>().expect("uart handle");
        bind_contract(&mut xbar.borrow_mut().uart_access, uart, UartCL::access_ref());
        bind_contract(&mut xbar.borrow_mut().uart_resp, uart, UartCL::resp_ref());
        bind_contract(&mut xbar.borrow_mut().uart_resp_valid, uart, UartCL::resp_valid_ref());
        Ok(())
    });
    // Address-map binds are elaboration-time allocation: no wiring.
    let (s, t) = (w.node(alloc, "ram_map"), w.node(ram, "map"));
    w.bind(s, t);
    let (s, t) = (w.node(alloc, "uart_map"), w.node(uart, "map"));
    w.bind(s, t);
    let (s, t) = (w.node(alloc, "ram_map_x"), w.node(xbar, "ram_map"));
    w.bind(s, t);
    let (s, t) = (w.node(alloc, "uart_map_x"), w.node(xbar, "uart_map"));
    w.bind(s, t);

    let design = w.negotiate().expect("negotiate soc");
    for e in design.edges() {
        println!("settled [{}] {} [{}] {}", e.wrapper, e.bind, e.contract, e.edge);
    }
    assert!(design.pending().is_empty(), "pending resolved: {:?}", design.pending());

    let mut sim = Sim::new();
    let handles = design.elaborate(&mut sim).expect("elaborate");
    sim.elaborate().expect("sim elaborate");

    // Settled edges exported to the snapshot (incl. frozen interior).
    let snap = sim.design_snapshot();
    for e in &snap.compose_edges {
        println!("snapshot [{}] {} [{}] {}", e.wrapper, e.bind, e.contract, e.edge);
    }
    assert!(snap.compose_edges.iter().any(|e| e.wrapper == "uart_ip"));
    assert!(snap.compose_edges.iter().any(|e| e.contract == "AddressMapIfc"));

    let cpu = handles["cpu"].downcast_ref::<CompHandle<CpuCL>>().expect("cpu handle").clone();
    for _ in 0..40 {
        sim.tick();
        if cpu.borrow().done {
            break;
        }
    }
    let cpu = cpu.borrow();
    assert!(cpu.done, "soc example never finished (phase {})", cpu.phase);
    assert_eq!(cpu.got, 10);
    assert_eq!(cpu.ram_got, 0xdead);
    assert_eq!(cpu.uart_got, 0x41);
    println!(
        "soc ok: queue got={} ram={:#x} uart={:#x} compose_edges={}",
        cpu.got,
        cpu.ram_got,
        cpu.uart_got,
        snap.compose_edges.len()
    );
}
