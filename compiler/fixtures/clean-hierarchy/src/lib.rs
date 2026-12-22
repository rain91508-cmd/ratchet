//! Clean hierarchy for interface-only access (spec §3): handles
//! held in plain fields (including a frozen Vec of handles) and
//! touched only in construct/bind, a forwarded #[caller] interface,
//! a query-callee observability call, caller-array shape read, and
//! a top with empty #[cl_impl]. The driver must accept.
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, Sim};

#[cl_component]
pub struct Child {
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl Child {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Child {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[callee]
    pub fn count(&self) -> u64 {
        self.n
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.n_next.set(v.wrapping_add(1));
        }
    }
}

#[cl_component]
pub struct Parent {
    #[caller]
    pub query: Caller<(), u64>,
    #[caller]
    pub send: [Caller<u64, ()>; 1],
    pub child: CompHandle<Child>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}
impl Parent {
    pub fn construct(child: CompHandle<Child>) -> Self {
        Self::cl_new(child)
    }
}
#[cl_impl]
impl Parent {
    #[callee]
    pub fn seen_count(&self) -> u64 {
        self.seen
    }
    #[once]
    pub fn up(&mut self) {
        if self.send.len() == 1 {
            self.seen_next.set(self.query.call(()));
        }
    }
}

#[cl_component]
pub struct Top {
    #[caller]
    pub status: Caller<(), u64>,
    pub parent: CompHandle<Parent>,
    pub children: Vec<CompHandle<Child>>,
}
impl Top {
    pub fn construct(sim: &mut Sim) -> CompHandle<Top> {
        let child = sim.add_named("child", Child::construct());
        let parent = sim.add_named("parent", Parent::construct(child.clone()));
        bind(&mut parent.borrow_mut().query, &child, Child::count_ref());
        bind(&mut parent.borrow_mut().send[0], &child, Child::recv_ref());
        let top = sim.add_named(
            "top",
            Top::cl_new(parent.clone(), vec![child.clone()]),
        );
        // Forward the parent's query callee upward as Top.status.
        bind(&mut top.borrow_mut().status, &parent, Parent::seen_count_ref());
        top
    }
}
#[cl_impl]
impl Top {}
