//! `Const<T>` tests (spec §1, ruled 2026-12-22 Q4/Q5): minting
//! from config fields / const generics / literals, explicit
//! `.get()` extraction, faulting overflow, topology helpers taking
//! `Const<bool>` / `Const<usize>`, and the non-touching summary
//! treatment of const reads.

use ratchet::{
    bind, bind_if, cl_component, cl_impl, cl_pure, const_lit, present_if, Bits, Caller, CompHandle,
    Const, Next, Pending, Sim,
};

#[cl_pure]
pub mod pure {
    use ratchet::{const_lit, Const};

    /// Const in, Const out: a checked helper over `Const` values is
    /// automatically const-propagating.
    pub fn scaled(x: Const<u64>, k: Const<u64>) -> Const<u64> {
        x * k + const_lit!(1u64)
    }
}

#[test]
fn const_ops_and_extraction() {
    let a: Const<u64> = const_lit!(40u64);
    let b: Const<u64> = const_lit!(2u64);
    assert_eq!((a + b).get(), 42);
    assert_eq!((a - b).get(), 38);
    assert_eq!((a * b).get(), 80);
    assert_eq!((a / b).get(), 20);
    assert_eq!((a % b).get(), 0);
    assert_eq!((a & b).get(), 0);
    assert_eq!((a | b).get(), 42);
    assert_eq!((a ^ b).get(), 42);
    assert_eq!((!b).get(), !2u64);
    assert_eq!((a << const_lit!(1usize)).get(), 80);
    assert_eq!((a >> const_lit!(2u32)).get(), 10);
    assert!(a > b && a != b && a >= a);
    assert_eq!(pure::scaled(a, b).get(), 81);

    let t: Const<bool> = Const::TRUE;
    let f: Const<bool> = Const::FALSE;
    assert!((t & !f).get());
    assert!((t | f).get());
    assert!((t ^ f).get());

    let bits: Const<Bits<8>> = const_lit!(Bits::<8>::from_u64(0xab));
    assert_eq!(
        (bits + const_lit!(Bits::<8>::from_u64(1))).get().to_u64(),
        0xac
    );
    assert_eq!(bits.slice::<4>(4).get().to_u64(), 0xa);
    assert_eq!(bits.to_u64().get(), 0xab);
    assert_eq!(bits.zext::<16>().get().to_u64(), 0xab);

    // Checked casts to topology widths.
    assert_eq!(const_lit!(7u32).as_usize().get(), 7usize);
    assert_eq!(const_lit!(-3i32).as_i64().get(), -3i64);
    assert!(const_lit!(0u64).is_zero().get());
}

#[test]
#[should_panic(expected = "Const arithmetic overflow")]
fn const_overflow_faults() {
    let big: Const<u64> = const_lit!(u64::MAX);
    let _ = big + const_lit!(1u64);
}

#[test]
#[should_panic(expected = "Const arithmetic overflow")]
fn const_shift_overflow_faults() {
    let _ = const_lit!(1u64) << const_lit!(64usize);
}

#[test]
#[should_panic(expected = "does not fit in usize")]
fn const_cast_out_of_range_faults() {
    let _ = const_lit!(-1i64).as_usize();
}

#[test]
fn const_wrapping_spellings() {
    let big: Const<u64> = const_lit!(u64::MAX);
    assert_eq!(big.wrapping_add(const_lit!(1u64)).get(), 0);
    assert_eq!(big.saturating_add(const_lit!(1u64)).get(), u64::MAX);
    assert_eq!(big.checked_add(const_lit!(1u64)), None);
    assert_eq!(
        const_lit!(3u64)
            .checked_mul(const_lit!(4u64))
            .map(|c| c.get()),
        Some(12)
    );
    // Bits arithmetic wraps by definition, as Bits<N> does.
    let b: Const<Bits<4>> = const_lit!(Bits::<4>::from_u64(15));
    assert_eq!((b + const_lit!(Bits::<4>::from_u64(1))).get().to_u64(), 0);
}

fn const_generic_mint<const N: usize>() -> Const<usize> {
    const_lit!(N + 1)
}

#[test]
fn const_lit_from_const_generic() {
    assert_eq!(const_generic_mint::<41>().get(), 42);
}

// ---- component with config fields ----

#[cl_component]
pub struct Shifter {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    /// Config storage (plain field, Q5): minted as Const via the
    /// generated accessor.
    pub shift: u64,
    pub enable: bool,
    pub stored: Const<u64>,
}

impl Shifter {
    pub fn construct(shift: u64, enable: bool) -> Self {
        Self::cl_new(shift, enable, const_lit!(7u64))
    }
}

#[cl_impl]
impl Shifter {
    #[callee(rdy = self.cfg_enable().get(), vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            // Const arithmetic in an action body, explicit .get().
            // `self.stored` is a Const<u64> config value; extracting
            // it charges no field read either (plain-field get()).
            let _stored = self.stored.get();
            let k = self.cfg_shift() + const_lit!(0u64);
            self.val_next.set(v << k.get());
        }
    }
}

#[test]
fn cfg_accessor_in_guard_and_body() {
    let mut sim = Sim::new();
    let sh = sim.add_named("sh", Shifter::construct(3, true));
    let mut prod = Caller::unbound();
    bind(&mut prod, &sh, Shifter::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(prod.try_call(5).is_some());
    });
    sim.tick(); // auto-commit val_next
    assert_eq!(sh.borrow().val, 40);
}

#[test]
fn cfg_guard_blocks_when_disabled() {
    let mut sim = Sim::new();
    let sh = sim.add_named("sh", Shifter::construct(3, false));
    let mut prod = Caller::unbound();
    bind(&mut prod, &sh, Shifter::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(
            prod.try_call(5).is_none(),
            "cfg_enable()=false must gate rdy"
        );
    });
}

/// The summary fixture: a const read is charged as `const_reads`
/// and nothing else — no field read, no state read, no slot touch.
/// Two actions const-reading the same config field elaborate with
/// no ordering edge between them.
#[test]
fn const_read_is_non_touching_in_summary() {
    let mut sim = Sim::new();
    let _sh = sim.add_named("sh", Shifter::construct(3, true));
    sim.elaborate().expect("elaborate");
    let snap = sim.design_snapshot();
    let up = snap
        .actions
        .iter()
        .find(|a| a.name == "up")
        .expect("up action in snapshot");
    assert_eq!(up.summary.const_reads, vec!["shift".to_string()]);
    assert!(
        up.summary.field_reads.is_empty(),
        "const read must not charge a field read: {:?}",
        up.summary.field_reads
    );
    let recv = snap
        .methods
        .iter()
        .find(|m| m.name == "recv")
        .expect("recv method in snapshot");
    assert_eq!(recv.guard.const_reads, vec!["enable".to_string()]);
    assert!(recv.guard.field_reads.is_empty());
}

// ---- topology helpers ----

#[cl_component]
pub struct Leaf {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub count: u64,
}

impl Leaf {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Leaf {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count += 1;
        }
    }
}

#[cl_component]
pub struct Top<const ENABLE: usize> {
    #[caller]
    pub out: Caller<u64, ()>,
    pub leaf: Option<CompHandle<Leaf>>,
    pub enable: bool,
    pub n_extra: usize,
}

impl<const ENABLE: usize> Top<ENABLE> {
    pub fn construct(sim: &mut Sim, enable: bool, n_extra: usize) -> CompHandle<Top<ENABLE>> {
        // Config first (cl_new), then topology decided by Const
        // values minted from the config fields / const generic.
        let mut top = Top::cl_new(None, enable, n_extra);
        let leaf = sim.add_named_if("leaf", top.cfg_enable() & const_lit!(ENABLE != 0), || {
            Leaf::construct()
        });
        top.leaf = leaf;
        let top = sim.add_named("top", top);
        let n = top.borrow().cfg_n_extra();
        let extra = sim.add_count(n, |_| Leaf::construct());
        assert_eq!(extra.len(), n_extra);
        // Bind the condition to a local first: a `top.borrow()`
        // temporary would otherwise live across the wiring closure.
        let en = top.borrow().cfg_enable();
        let leaf = top.borrow().leaf.clone();
        match leaf {
            Some(leaf) => {
                bind_if(en, || {
                    bind(&mut top.borrow_mut().out, &leaf, Leaf::recv_ref());
                });
            }
            None => {
                // Absent child: no tied-off stub — the caller
                // binds to a fallback instance in this config
                // (every caller interface must be bound).
                let fallback = sim.add_named("fallback", Leaf::construct());
                bind(&mut top.borrow_mut().out, &fallback, Leaf::recv_ref());
            }
        }
        top
    }
}

#[cl_impl]
impl<const ENABLE: usize> Top<ENABLE> {
    #[once]
    pub fn up(&mut self) {
        let _ = self.out.try_call(1);
    }
}

#[test]
fn topology_helpers_present_config() {
    let mut sim = Sim::new();
    let top = Top::<1>::construct(&mut sim, true, 2);
    assert!(top.borrow().leaf.is_some());
    sim.elaborate().expect("elaborate");
    sim.tick();
    sim.tick(); // leaf COMMIT consumes
    let leaf = top.borrow().leaf.clone().unwrap();
    assert_eq!(leaf.borrow().count, 1);
}

#[test]
fn topology_helpers_absent_config() {
    let mut sim = Sim::new();
    let top = Top::<0>::construct(&mut sim, true, 0);
    assert!(top.borrow().leaf.is_none(), "absent child does not exist");
    sim.elaborate().expect("elaborate absent config");
    sim.tick();
}

#[test]
fn present_if_helper() {
    let mut sim = Sim::new();
    let some = present_if(Const::TRUE, || sim.add(Leaf::construct()));
    assert!(some.is_some());
    let none: Option<CompHandle<Leaf>> = present_if(Const::FALSE, || {
        panic!("absent config must not create the child")
    });
    assert!(none.is_none());
    sim.elaborate().expect("elaborate");
}

/// A `Const<T>` held in a plain (config) field traces as a config
/// leaf with the inner type's leaves and no wrapper segment.
#[test]
fn const_field_traces_as_config_leaf() {
    let mut sim = Sim::new();
    let _sh = sim.add_named("sh", Shifter::construct(3, true));
    sim.elaborate().expect("elaborate");
    let snap = sim.design_snapshot();
    let paths: Vec<String> = snap
        .trace_signals
        .iter()
        .map(|d| d.path.join("."))
        .collect();
    assert!(
        paths.iter().any(|p| p == "sh.stored"),
        "Const<u64> config field traces as leaf sh.stored: {paths:?}"
    );
    assert!(
        paths.iter().any(|p| p == "sh.shift"),
        "plain config field traces as before: {paths:?}"
    );
    let stored = snap
        .trace_signals
        .iter()
        .find(|d| d.path.join(".") == "sh.stored")
        .unwrap();
    assert_eq!(stored.width, 64);
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Fast,
    Slow,
}

/// Named `Copy` config type: the accessor is opt-in via
/// `#[const_cfg]` (the macro cannot prove `Copy` for a named type,
/// and generating the accessor unconditionally would break
/// existing models with non-`Copy` plain fields).
#[cl_component]
pub struct ModeCL {
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[const_cfg]
    pub mode: Mode,
}

impl ModeCL {
    pub fn construct(mode: Mode) -> Self {
        Self::cl_new(mode)
    }
}

#[cl_impl]
impl ModeCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let step = if self.cfg_mode().get() == Mode::Fast {
                2
            } else {
                1
            };
            self.seen_next.set(v + step);
        }
    }
}

#[test]
fn const_cfg_named_config_type() {
    let mut sim = Sim::new();
    let m = sim.add(ModeCL::construct(Mode::Fast));
    sim.elaborate().expect("elaborate");
    m.borrow_mut().recv(40);
    sim.tick();
    sim.tick();
    assert_eq!(m.borrow().seen, 42);
}
