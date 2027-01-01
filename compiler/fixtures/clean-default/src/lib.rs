//! Clean derived-Default construction: `Type::default()` on a
//! derived struct (nested derived struct, derived enum with
//! `#[default]`, `Bits`, `Option`, array and tuple fields, a
//! `PendingBatch` and a `ProbeVal` field), a generic derived
//! struct instantiated with a derived type, the qualified
//! `<T as Default>::default()` form, primitive / `Bits` /
//! `PendingBatch` / `ProbeVal` defaults, `unwrap_or_default` on a
//! derived type, and derived defaults inside a `#[cl_pure]`
//! helper. The driver verifies each resolved `Default` impl is
//! derived or a plain-data core/ratchet impl and recurses the
//! derived bodies (field defaults). Must accept.
use ratchet::{
    cl_component, cl_impl, cl_pure, Bits, ClOpt, MethodBound, Next,
    PendingBatch, ProbeVal,
};
#[derive(Clone, Copy, Default)]
pub struct Inner { pub x: u64, pub flag: bool }
#[derive(Clone, Copy, Default)]
pub enum Mode { #[default] Idle, Run(u64) }
#[derive(Default)]
pub struct Pkt {
    pub inner: Inner,
    pub mode: Mode,
    pub addr: Bits<37>,
    pub opt: Option<u64>,
    pub table: [u64; 2],
    pub pair: (u64, bool),
    pub batch: PendingBatch<u64, 4>,
    pub probe: ProbeVal<u64>,
}
#[derive(Clone, Copy, Default)]
pub struct Wrap<T> { pub v: T, pub n: u64 }
#[cl_pure]
pub mod pure {
    use super::{Inner, Mode, Pkt};
    pub fn zero_pkt() -> Pkt { Pkt::default() }
    pub fn zero_mode() -> Mode { Mode::default() }
    pub fn zero_inner() -> Inner { <Inner as Default>::default() }
}
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        let p = Pkt::default();
        let q = pure::zero_pkt();
        let w = Wrap::<Inner>::default();
        let m = pure::zero_mode();
        let i = pure::zero_inner();
        let r = None::<Inner>.unwrap_or_default();
        let z = u64::default();
        let b = Bits::<37>::default();
        let batch = PendingBatch::<u64, 4>::default();
        let pv = ProbeVal::<u64>::default();
        // Foreign derived impls (ratchet crate / core): the
        // automatically_derived attribute must be read from
        // crate metadata, not local HIR.
        let _mb = MethodBound::default();
        let _opt = ClOpt::<u64>::default();
        let _pv = pv;
        let mode_v = match m { Mode::Idle => 0, Mode::Run(v) => v };
        let out = self.val
            .wrapping_add(p.inner.x)
            .wrapping_add(q.inner.x)
            .wrapping_add(w.v.x)
            .wrapping_add(w.n)
            .wrapping_add(i.x)
            .wrapping_add(r.x)
            .wrapping_add(mode_v)
            .wrapping_add(z)
            .wrapping_add(b.to_u64())
            .wrapping_add(p.table[0])
            .wrapping_add(p.pair.0);
        let out = if batch.is_empty() && p.batch.is_empty() {
            out
        } else {
            out.wrapping_add(1)
        };
        self.val_next.set(out);
    }
}
