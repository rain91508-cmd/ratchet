//! Clean probe payload (spec §1): a synth component whose
//! pending/caller payload struct carries a `ProbeVal<u64>`
//! tag, with a `ProbeVal` state counter and array. Checked
//! code only stamps, propagates, and wrapping-transforms
//! the tag. The driver must accept: ProbeVal is payload,
//! not wiring, and no `probe_value()` read occurs.
use ratchet::{cl_component, cl_impl, Caller, Next, Pending, ProbeVal};

#[derive(Clone, Copy, Debug)]
pub struct TaggedEntry {
    pub data: u64,
    pub tag: ProbeVal<u64>,
}

#[cl_component(synth)]
pub struct TagPipe {
    #[state(default = ProbeVal::new(0))]
    pub seq_ctr: ProbeVal<u64>,
    #[next]
    pub seq_ctr_next: Next<ProbeVal<u64>>,
    #[state(default = [ProbeVal::new(0); 4])]
    pub entry_seqnum: [ProbeVal<u64>; 4],
    #[next]
    pub entry_seqnum_next: Next<[ProbeVal<u64>; 4]>,
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<TaggedEntry>,
    #[caller]
    pub send: Caller<TaggedEntry, ()>,
}

impl TagPipe {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TagPipe {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, data: u64) {
        let entry = TaggedEntry {
            data,
            tag: self.seq_ctr,
        };
        self.req.set(entry);
    }

    #[once]
    pub fn step(&mut self) {
        if self.req.valid() {
            let entry = self.req.consume();
            let mut seqs = self.entry_seqnum;
            seqs[1] = entry.tag.wrapping_add(16);
            seqs[2] = entry.tag.wrapping_sub(1);
            self.entry_seqnum_next.set(seqs);
            self.seq_ctr_next.set(entry.tag.wrapping_add(1));
            self.acc_next.set(self.acc + entry.data);
            let _ = self.send.try_call(entry);
        }
    }
}
