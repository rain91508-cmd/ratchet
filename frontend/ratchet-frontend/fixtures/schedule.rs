// Schedule-elaboration differential fixture (batch
// 5b/5c): small components the schedule differential
// wires into instance graphs and elaborates both through
// the frontend (summaries + registration metadata +
// graph JSON) and through the typed `Sim`, comparing
// `schedule_listing` / elaboration errors.
use ratchet::{
    cl_component, cl_impl, cl_interface, Caller, LatencyCaller, Next, Pending, PendingBatch,
};

#[cl_component]
pub struct SinkCL {
    #[pending(vis = pipe)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
}

#[cl_impl]
impl SinkCL {
    #[callee(vis = pipe)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count_next.set(self.count + 1);
        }
    }
}

#[cl_component]
pub struct StageCL {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}

#[cl_impl]
impl StageCL {
    #[callee(vis = bypass)]
    pub fn recv_req(&mut self, v: u64) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() && self.send.rdy() {
            let v = self.req.peek();
            self.send.call(v + 1);
            self.req.consume();
            self.val_next.set(v);
        }
    }
}

/// Two consumers of one slot: unique-consumer error.
#[cl_component]
pub struct TwoConsumerCL {
    #[pending]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub a: u64,
    #[next]
    pub a_next: Next<u64>,
}

#[cl_impl]
impl TwoConsumerCL {
    #[once]
    pub fn first(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.a_next.set(1);
        }
    }
    #[once]
    pub fn second(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.a_next.set(2);
        }
    }
}

/// Two setters, no vis: ambiguous-ordering error.
#[cl_component]
pub struct AmbiguousCL {
    #[pending]
    pub req: Pending<u64>,
}

#[cl_impl]
impl AmbiguousCL {
    #[once]
    pub fn set_a(&mut self) {
        self.req.set(1);
    }
    #[once]
    pub fn set_b(&mut self) {
        self.req.set(2);
    }
}

/// Batch pushers sequenced by vis.
#[cl_component]
pub struct BatchCL {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}

#[cl_impl]
impl BatchCL {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }
    #[once]
    pub fn drain(&mut self) {
        if !self.batch.is_empty() {
            let n = self.batch.len();
            self.batch.drain();
            self.seen_next.set(n as u64);
        }
    }
}

/// Indexed family callee + caller array.
#[cl_component]
pub struct FamilySinkCL {
    #[pending(vis = bypass)]
    pub reqs: [Pending<u64>; 2],
}

#[cl_impl]
impl FamilySinkCL {
    #[callee(family, vis = bypass)]
    pub fn recv(&mut self, idx: usize, v: u64) {
        self.reqs[idx].set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.reqs[0].valid() {
            self.reqs[0].consume();
        }
        if self.reqs[1].valid() {
            self.reqs[1].consume();
        }
    }
}

#[cl_component]
pub struct FamilySrcCL {
    #[caller]
    pub send: [Caller<u64, ()>; 2],
    #[pending(vis = pipe)]
    pub go: Pending<u64>,
}

#[cl_impl]
impl FamilySrcCL {
    #[callee(vis = pipe)]
    pub fn kick(&mut self, v: u64) {
        self.go.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.go.valid() {
            let v = self.go.peek();
            self.send[0].call(v);
            self.send[1].call(v + 1);
            self.go.consume();
        }
    }
}

/// Latency unit + caller.
#[cl_component]
pub struct FpuCL {
    #[state(default = 0)]
    pub dummy: u64,
}

#[cl_impl]
impl FpuCL {
    #[latency(3, pipelined)]
    pub fn div(&self, a: u64, b: u64) -> u64 {
        a / b
    }
}

#[cl_component]
pub struct ExeCL {
    #[pending(vis = pipe)]
    pub issue: Pending<(u64, u64)>,
    #[caller]
    pub div: LatencyCaller<(u64, u64), u64>,
    #[state(default = 0)]
    pub last: u64,
    #[next]
    pub last_next: Next<u64>,
}

#[cl_impl]
impl ExeCL {
    #[callee(vis = pipe)]
    pub fn issue_req(&mut self, v: (u64, u64)) {
        self.issue.set(v);
    }
    #[once]
    pub fn issue_div(&mut self) {
        if self.issue.valid() && self.div.rdy() {
            let args = self.issue.peek();
            self.div.call(args);
            self.issue.consume();
        }
    }
    #[once]
    pub fn collect(&mut self) {
        if self.div.resp_valid() {
            self.last_next.set(self.div.resp());
        }
    }
}

/// Interface contract: impl method exceeds the bound.
#[cl_interface]
pub trait PutIfc {
    #[callee(sets = 1, calls = 0)]
    fn put(&mut self, v: u64);
}

#[cl_component]
pub struct BadPutCL {
    #[pending]
    pub a: Pending<u64>,
    #[pending]
    pub b: Pending<u64>,
}

#[cl_impl(implements = PutIfc)]
impl BadPutCL {
    #[callee]
    pub fn put(&mut self, v: u64) {
        self.a.set(v);
        self.b.set(v);
    }
}
