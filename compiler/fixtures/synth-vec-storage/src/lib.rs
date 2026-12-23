//! Vec<u64> storage in a synth component: only the frozen
//! Vec<Pending|PendingBatch|Next|Caller|CompHandle<...>> shape
//! is sanctioned; the driver storage walk must reject this
//! heap container by name (spec §1/§2).
use ratchet::{cl_component, cl_impl, Next};

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    pub table: Vec<u64>,
}
impl Comp {
    pub fn construct(table: Vec<u64>) -> Self {
        Self::cl_new(table)
    }
}
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        self.total_next.set(self.total.wrapping_add(self.table.len() as u64));
    }
}
