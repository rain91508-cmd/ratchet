//! Generic plain-method fixture: a plain method with its
//! own const generic parameters (Nova
//! BTBTargetedClearPair::build / bind_bank shape) must be
//! monomorphized per call site — consts inferred from the
//! `CompHandle<BankCL<SETS, WAYS>>` argument types — not
//! swept once as a fallback with the consts unknown.
//! Plaincall objects for both instances must exist
//! (compiled, not rustc fallback bodies, which would also
//! pass a cargo test).
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Sim};

#[cl_component]
pub struct BankCL<const SETS: usize, const WAYS: usize> {
    #[state(default = 0)]
    pub hits: u64,
}

#[cl_impl]
impl<const SETS: usize, const WAYS: usize> BankCL<SETS, WAYS> {
    #[callee(vis = bypass)]
    pub fn check(&mut self, key: u64) -> bool {
        self.hits = self.hits.wrapping_add(key + SETS as u64 + WAYS as u64);
        key != 0
    }

    #[once]
    pub fn up(&mut self) {}
}

impl<const SETS: usize, const WAYS: usize> BankCL<SETS, WAYS> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

/// Handle fields pin the bank instantiations the model
/// collects (as Nova's FrontendV2 btb/btb_l2 fields do).
pub struct BankHandles {
    pub a: CompHandle<BankCL<4, 2>>,
    pub b: CompHandle<BankCL<8, 2>>,
}

#[cl_component]
pub struct PairCL {
    #[caller]
    pub check_bank: Vec<Caller<u64, bool>>,
    #[state(default = 0)]
    pub grants: u64,
}

impl PairCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }

    fn bind_bank<const SETS: usize, const WAYS: usize>(
        &mut self,
        bank: &CompHandle<BankCL<SETS, WAYS>>,
    ) {
        type Bank<const S: usize, const W: usize> = BankCL<S, W>;
        let mut check = Caller::unbound();
        bind(&mut check, bank, Bank::<SETS, WAYS>::check_ref());
        self.check_bank.push(check);
    }

    pub fn build<const SETS: usize, const WAYS: usize, const BANKS: usize>(
        sim: &mut Sim,
        name: &str,
        banks: &[CompHandle<BankCL<SETS, WAYS>>],
    ) -> CompHandle<Self> {
        assert_eq!(banks.len(), BANKS);
        let mut pair = Self::cl_new();
        for bank in banks {
            pair.bind_bank(bank);
        }
        sim.add_named(name, pair)
    }

    /// Non-generic entry: inference must fix
    /// SETS=4, WAYS=2, BANKS=1 from the bank handle type
    /// and the declared BANKS default is not present, so
    /// this call passes BANKS by turbofish only.
    pub fn make(sim: &mut Sim, name: &str) -> CompHandle<Self> {
        let bank = sim.add_named("bank", BankCL::<4, 2>::construct());
        Self::build::<4, 2, 1>(sim, name, &[bank])
    }

    /// Inference-only entry: SETS/WAYS from the handle.
    pub fn make_inferred(sim: &mut Sim, name: &str) -> CompHandle<Self> {
        let bank = sim.add_named("bank2", BankCL::<8, 2>::construct());
        Self::build_inferred(sim, name, &[bank])
    }

    pub fn build_inferred<const SETS: usize, const WAYS: usize>(
        sim: &mut Sim,
        name: &str,
        banks: &[CompHandle<BankCL<SETS, WAYS>>],
    ) -> CompHandle<Self> {
        assert_eq!(banks.len(), 1);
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
        if self.check_bank[0].call(key) {
            self.grants = self.grants.wrapping_add(1);
        }
    }

    #[once]
    pub fn up_clear(&mut self) {}
}
