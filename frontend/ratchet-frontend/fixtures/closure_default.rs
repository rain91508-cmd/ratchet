//! Local closure calls and derived `Type::default()` in a
//! compiled action: closures capturing a local and `self`
//! state, a closure calling another closure, `FnMut`
//! mutation of a captured local, a block body with an early
//! `return` scoped to the closure, a `move` snapshot, an
//! iterator adapter closure, and aliasing a let-bound
//! closure by a let binding (`let g = f;` chains and
//! self-alias share a non-`move` closure's captures, so
//! `FnMut` state continues across the alias, and copy a
//! `move` closure's owned state at the alias point, so
//! the two counters diverge; a by-value captured closure's
//! referenced captures stay shared while its owned state
//! copies); derived
//! defaults for a nested struct, an enum whose `#[default]`
//! variant is not first, `Bits`, `Option`, array, tuple,
//! `PendingBatch` and `ProbeVal` fields, a generic derived
//! struct, `<T as Default>::default()`, and
//! `unwrap_or_default`. The action object must exist
//! (compiled, not a rustc fallback body, which would also
//! pass a value test). Starting from `val = 10`, one `up`
//! sets `val_next` to 10 + 3 (local capture) + 10 (self
//! capture) + 1 (nested call) + 2 (FnMut counter) + 5
//! (early return) + 7 (move snapshot) + 12 (adapter sum
//! 3 + 4 + 5) + 247 (alias section below) = 297; every
//! default contribution is zero.
use ratchet::{cl_component, cl_impl, Bits, Next, PendingBatch, ProbeVal};

#[derive(Clone, Copy, Default)]
pub struct Inner {
    pub x: u64,
    pub flag: bool,
}

#[derive(Clone, Copy, Default)]
pub enum Mode {
    Run(u64),
    #[default]
    Idle,
}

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
pub struct Wrap<T> {
    pub v: T,
    pub n: u64,
}

#[cl_component]
pub struct Comp {
    #[state(default = 10)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}

impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        let base = 3u64;
        let f = |x: u64| x.wrapping_add(base);
        let h = |x: u64| x.wrapping_add(self.val);
        let g = |x: u64| f(x).wrapping_add(1);
        let mut counter = 0u64;
        let mut bump = |x: u64| {
            counter = counter.wrapping_add(1);
            x.wrapping_add(counter)
        };
        let early = |x: u64| {
            if x > 0 {
                return 5u64;
            }
            9u64
        };
        let snap_src = 7u64;
        let snap = move |x: u64| x.wrapping_add(snap_src);
        let arr = [2u64, 3, 4];
        let adapter_sum = arr
            .iter()
            .copied()
            .map(|x: u64| x.wrapping_add(1))
            .fold(0u64, |a, b| a.wrapping_add(b));
        let p = Pkt::default();
        let w = Wrap::<Inner>::default();
        let i = <Inner as Default>::default();
        let r = None::<Inner>.unwrap_or_default();
        let mode_v = match p.mode {
            Mode::Idle => 0,
            Mode::Run(v) => v,
        };
        let mut out = self.val;
        out = out.wrapping_add(f(0));
        out = out.wrapping_add(h(0));
        out = out.wrapping_add(g(0).wrapping_sub(base));
        out = bump(out);
        out = bump(out).wrapping_sub(1);
        out = out.wrapping_add(early(1));
        out = snap(out).wrapping_sub(snap_src).wrapping_add(7);
        out = out.wrapping_add(adapter_sum);
        out = out
            .wrapping_add(p.inner.x)
            .wrapping_add(w.v.x)
            .wrapping_add(w.n)
            .wrapping_add(i.x)
            .wrapping_add(r.x)
            .wrapping_add(mode_v)
            .wrapping_add(p.addr.to_u64())
            .wrapping_add(p.table[0])
            .wrapping_add(p.pair.0)
            .wrapping_add(u64::default())
            .wrapping_add(Bits::<37>::default().to_u64());
        // Alias section (+247): chain of a capture-free
        // closure, both ends usable (Copy): 2 + 2 = 4.
        let a1 = |x: u64| x.wrapping_add(2);
        let a2 = a1;
        let a3 = a2;
        out = out.wrapping_add(a3(0)).wrapping_add(a1(0));
        // Alias of an FnMut non-move closure shares the
        // captured local: the count continues across the
        // alias and is visible afterwards: 1 + 2 + 20 = 23.
        // (In Rust the alias moves the non-Copy closure;
        // only the alias is called after it.)
        let mut ac = 0u64;
        let mut ainc = || {
            ac = ac.wrapping_add(1);
            ac
        };
        out = out.wrapping_add(ainc());
        let mut ainc2 = ainc;
        out = out.wrapping_add(ainc2()).wrapping_add(ac.wrapping_mul(10));
        // Alias of a move FnMut closure copies the owned
        // state at the alias point (Copy): each counter
        // returns 2 next, not 2 then 3, and the outer
        // local is untouched: 1 + 2 + 2 + 0 = 5.
        let mut mc = 0u64;
        let mut minc = move || {
            mc = mc.wrapping_add(1);
            mc
        };
        out = out.wrapping_add(minc());
        let mut minc2 = minc;
        out = out
            .wrapping_add(minc2())
            .wrapping_add(minc())
            .wrapping_add(mc);
        // Self-alias of a move closure: 1 + 2 = 3.
        let mut sc = 0u64;
        let mut sinc = move || {
            sc = sc.wrapping_add(1);
            sc
        };
        out = out.wrapping_add(sinc());
        let mut sinc = sinc;
        out = out.wrapping_add(sinc());
        // A move closure capturing an FnMut closure by
        // value: the inner closure's referenced capture
        // stays shared across the alias, so the outer
        // local sees both increments: 1 + 2 + 200 = 203.
        let mut nc = 0u64;
        let mut ninc = || {
            nc = nc.wrapping_add(1);
            nc
        };
        let mut outer = move || ninc();
        out = out.wrapping_add(outer());
        let mut outer2 = outer;
        out = out
            .wrapping_add(outer2())
            .wrapping_add(nc.wrapping_mul(100));
        // A move closure capturing a move closure: the
        // owned inner state copies at the alias point, so
        // both wrappers return 2: 1 + 2 + 2 = 5.
        let mut ic = 0u64;
        let mut iinc = move || {
            ic = ic.wrapping_add(1);
            ic
        };
        let mut wrap = move || iinc();
        out = out.wrapping_add(wrap());
        let mut wrap2 = wrap;
        out = out.wrapping_add(wrap2()).wrapping_add(wrap());
        // Alias of a closure capturing another closure:
        // (0 + 1) + 1 = 2. Self-alias, non-move: 1 + 1 = 2.
        let cinner = |x: u64| x.wrapping_add(1);
        let couter = |x: u64| cinner(x).wrapping_add(1);
        let couter2 = couter;
        out = out.wrapping_add(couter2(0));
        let sh = |x: u64| x.wrapping_add(1);
        let sh = sh;
        out = out.wrapping_add(sh(1));
        let out = if p.batch.is_empty() && p.opt.is_none() {
            out
        } else {
            out.wrapping_add(1)
        };
        self.val_next.set(out);
    }
}
