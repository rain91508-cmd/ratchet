//! Alias-CompHandle borrow fixture: Nova
//! `L1CPredHandle::perf` / `counter_count` shape — a
//! generic enum whose variants hold
//! `CompHandle<GshL1T<C, G, H>>` (alias fixing the bank
//! count). Inherent methods are specialized per collected
//! enum instantiation (the `Handles::l1` field pins
//! PredHandle<16, 8, 4>); payload borrow resolves through
//! the alias to that instantiation's components (the
//! L2-bank instantiations must not make it ambiguous).
//! The per-instantiation plain-method objects must exist
//! (compiled, not rustc fallback bodies).
use ratchet::{cl_component, cl_impl, CompHandle};

pub const L1_BANKS: usize = 2;

#[cl_component]
pub struct GshareCL<const C: usize, const G: u32, const H: usize, const BANKS: usize = 1> {
    #[state(default = [0; C])]
    pub counters: [u8; C],
    #[state(default = 0)]
    pub perf: u64,
}

#[cl_impl]
impl<const C: usize, const G: u32, const H: usize, const BANKS: usize>
    GshareCL<C, G, H, BANKS>
{
    #[once]
    pub fn up(&mut self) {}
}

impl<const C: usize, const G: u32, const H: usize, const BANKS: usize>
    GshareCL<C, G, H, BANKS>
{
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_component]
pub struct BimodalCL<const C: usize, const H: usize, const BANKS: usize = 1> {
    #[state(default = [0; C])]
    pub counters: [u8; C],
    #[state(default = 0)]
    pub perf: u64,
}

#[cl_impl]
impl<const C: usize, const H: usize, const BANKS: usize> BimodalCL<C, H, BANKS> {
    #[once]
    pub fn up(&mut self) {}
}

impl<const C: usize, const H: usize, const BANKS: usize> BimodalCL<C, H, BANKS> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

pub type GshT<const C: usize, const G: u32, const H: usize> = GshareCL<C, G, H, L1_BANKS>;
pub type BimT<const C: usize, const H: usize> = BimodalCL<C, H, L1_BANKS>;

pub enum PredHandle<const C: usize, const G: u32, const H: usize> {
    Gshare(CompHandle<GshT<C, G, H>>),
    Bimodal(CompHandle<BimT<C, H>>),
}

impl<const C: usize, const G: u32, const H: usize> PredHandle<C, G, H> {
    pub fn perf(&self) -> u64 {
        match self {
            Self::Gshare(h) => h.borrow().perf,
            Self::Bimodal(h) => h.borrow().perf,
        }
    }

    pub fn counter_count(&self) -> usize {
        match self {
            Self::Gshare(h) => h.borrow().counters.len(),
            Self::Bimodal(h) => h.borrow().counters.len(),
        }
    }
}

/// Handle fields pin the collected instantiations: the
/// L1-bank pair the aliases select, plus L2-bank
/// instantiations of both components that the fixed
/// alias argument must exclude.
pub struct Handles {
    pub l1: PredHandle<16, 8, 4>,
    pub g_l2: CompHandle<GshareCL<32, 8, 4, 4>>,
    pub b_l2: CompHandle<BimodalCL<32, 4, 4>>,
}
