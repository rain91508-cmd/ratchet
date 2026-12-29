//! Deferred-let fixture: unannotated `let mut x = 0;`
//! (integer literal typed by later u64 assignment —
//! Nova BPU `pred_target` shape; defaulting to i32
//! truncates then sign-extends), `let mut x = None;`
//! and `let mut c = Caller::unbound();` bindings whose
//! types Rust infers from later uses (Nova
//! BTBTargetedClearPair::up_clear / bind_bank shape).
//! The frontend must type them from assignment, `set`,
//! `push`, and `bind` evidence instead of defaulting
//! `None` to `Option<usize>` or rejecting `unbound`.
//! Objects must exist (compiled, not rustc fallback
//! bodies, which would also pass a cargo test).
use ratchet::{bind, cl_component, cl_impl, Caller, ClTrace, CompHandle, Next, Pending, Sim};

#[derive(Clone, Copy, ClTrace)]
pub struct Match {
    pub key: u64,
    pub way: Option<usize>,
}

#[cl_component]
pub struct BankCL {
    #[state(default = 0)]
    pub hits: u64,
}

#[cl_impl]
impl BankCL {
    #[callee(vis = bypass)]
    pub fn check(&mut self, key: u64) -> bool {
        self.hits = self.hits.wrapping_add(key);
        key != 0
    }

    #[once]
    pub fn up(&mut self) {}
}

impl BankCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_component]
pub struct PairCL {
    #[pending(vis = bypass)]
    pub pending_clear: Pending<u64>,
    #[state(default = None)]
    pub matched: Option<Match>,
    #[next]
    pub matched_next: Next<Option<Match>>,
    #[caller]
    pub check_bank: Vec<Caller<u64, bool>>,
    #[state(default = 0)]
    pub grants: u64,
    #[state(default = 0)]
    pub target: u64,
}

impl PairCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }

    pub fn bind_bank(&mut self, bank: &CompHandle<BankCL>) {
        let mut check = Caller::unbound();
        bind(&mut check, bank, BankCL::check_ref());
        self.check_bank.push(check);
    }

    pub fn build(sim: &mut Sim, name: &str, banks: &[CompHandle<BankCL>]) -> CompHandle<Self> {
        let mut pair = Self::cl_new();
        for bank in banks {
            pair.bind_bank(bank);
        }
        sim.add_named(name, pair)
    }
}

#[cl_impl]
impl PairCL {
    #[callee(vis = bypass)]
    pub fn clear_req(&mut self, key: u64) {
        self.pending_clear.set(key);
    }

    #[once]
    pub fn up_clear(&mut self) {
        let mut completed = None;
        if let Some(matched) = self.matched {
            if self.check_bank[0].call(matched.key) {
                self.grants = self.grants.wrapping_add(1);
                completed = Some(matched);
            }
        }
        let mut next_match = None;
        if let Some(key) = self.pending_clear.try_consume() {
            let mut blocked = false;
            if let Some(prior) = completed {
                blocked = prior.way.is_some() && prior.key == key;
            }
            if !blocked {
                next_match = Some(Match {
                    key,
                    way: Some(1),
                });
            }
        }
        self.matched_next.set(next_match);
        // Unsuffixed literal local, typed u64 by the
        // assignment from `grants` (bit 31 set in tests):
        // must not truncate/sign-extend through i32.
        let mut picked = 0;
        if self.grants != 0 {
            picked = self.grants;
        }
        self.target = picked;
    }
}

