//! Struct-update fixture: `Entry { head, ..ENTRY_EMPTY }`
//! must take unlisted fields from the base, not from
//! whatever the literal's temp slot previously held
//! (Nova LSQ adapter `CoreSqEntry { ..CORE_SQ_EMPTY }`
//! inherited a neighbouring CoreLqEntry temp's tail,
//! including a spurious `v2_std_pending`, when the two
//! large entry literals were built in one commit).
//! Entries exceed one 256-byte local slot so the tail
//! fields sit past the first slot. The plain-method
//! object must exist (compiled, not a rustc fallback
//! body, which would also pass the test).
use ratchet::{cl_component, cl_impl, ClTrace};

#[derive(Clone, Copy, ClTrace)]
pub struct Entry {
    pub head: u64,
    pub pad: [u64; 40],
    pub tail_a: u64,
    pub tail_b: u64,
    pub pending: bool,
}

pub const ENTRY_EMPTY: Entry = Entry {
    head: 0,
    pad: [0; 40],
    tail_a: 0x1111,
    tail_b: 0x2222,
    pending: false,
};

#[derive(Clone, Copy, ClTrace)]
pub struct PoisonEntry {
    pub head: u64,
    pub pad: [u64; 40],
    pub tail_a: u64,
    pub tail_b: u64,
    pub pending: bool,
}

#[derive(Clone, Copy, ClTrace)]
pub struct Config {
    pub ic_latency: u64,
    pub pl2_latency: u64,
    pub max_cycles: u64,
    pub seed: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            ic_latency: 10,
            pl2_latency: 20,
            max_cycles: 1000000,
            seed: 42,
        }
    }
}

impl Config {
    pub fn from_env() -> Self {
        Self {
            ic_latency: 7,
            ..Default::default()
        }
    }
}

pub struct Builder;

impl Builder {
    pub fn build(head: u64) -> u64 {
        // PoisonEntry the temp slots a following Entry literal
        // may reuse with nonzero tails / pending = true.
        let poison = PoisonEntry {
            head: 0xAA,
            pad: [0xAA; 40],
            tail_a: 0xAAAA,
            tail_b: 0xBBBB,
            pending: true,
        };
        let mut acc = poison.head;
        let entry = Entry {
            head,
            ..ENTRY_EMPTY
        };
        acc = acc.wrapping_add(entry.head);
        acc = acc.wrapping_add(entry.tail_a);
        acc = acc.wrapping_add(entry.tail_b);
        if entry.pending {
            acc = acc.wrapping_add(0x100000);
        }
        // Rest from a variable, not only a const.
        let base = Entry {
            head: 1,
            pad: [3; 40],
            tail_a: 0x3333,
            tail_b: 0x4444,
            pending: true,
        };
        let entry2 = Entry {
            head: 2,
            ..base
        };
        acc = acc.wrapping_add(entry2.head);
        acc = acc.wrapping_add(entry2.tail_a);
        acc = acc.wrapping_add(entry2.tail_b);
        acc = acc.wrapping_add(entry2.pad[39]);
        if entry2.pending {
            acc = acc.wrapping_add(0x200000);
        }
        acc
    }
}

#[cl_component]
pub struct ProbeCL {
    #[state(default = 0)]
    pub total: u64,
}

impl ProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProbeCL {
    #[once]
    pub fn up(&mut self) {
        // Trivial action: Builder::build is a plain method
        // (a CL body may not call it); the stub test
        // drives it directly.
        self.total = self.total.wrapping_add(1);
    }
}
