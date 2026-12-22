//! Bits<N> in a CL model (§1): Bits state with auto-commit via
//! Next<Bits<N>>, Pending<Bits<37>> payload, and slice/concat/
//! arithmetic temporaries inside a #[once] body under purity
//! enforcement.

use ratchet::{bind, Bits, Caller, Next, Pending, Sim};

/// Accumulates 37-bit values: on each request, adds the low 20 bits
/// to a running sum and records a re-concatenated tag.
#[ratchet::cl_component]
pub struct BitsAccumCL {
    #[ratchet::state(default = Bits::<37>::ZERO)]
    pub sum: Bits<37>,
    #[ratchet::next]
    pub sum_next: Next<Bits<37>>,
    #[ratchet::state(default = Bits::<37>::ZERO)]
    pub tag: Bits<37>,
    #[ratchet::next]
    pub tag_next: Next<Bits<37>>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<Bits<37>>,
}

impl BitsAccumCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl BitsAccumCL {
    #[callee(vis = bypass)]
    pub fn send(&mut self, v: Bits<37>) {
        self.req.set(v);
    }

    #[once]
    pub fn up_accum(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            // Temporaries: slice, zero-extend, arithmetic, concat.
            let lo: Bits<20> = v.slice::<20>(0);
            let hi: Bits<17> = v.slice::<17>(20);
            let addend: Bits<37> = lo.zext::<37>();
            let mut next_sum = self.sum + addend;
            next_sum.set(36, hi.get(16));
            self.sum_next.set(next_sum);
            let rejoined: Bits<37> = hi.concat(lo);
            self.tag_next.set(rejoined ^ Bits::<37>::from_u64(0x5a5));
        }
    }
}

fn run(seed: Option<u64>) -> (Bits<37>, Bits<37>) {
    let mut sim = Sim::new();
    if let Some(s) = seed {
        sim.set_sched_seed(s);
    }
    let acc = sim.add(BitsAccumCL::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &acc, BitsAccumCL::send_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");

    // v1: hi = 0x1_0000 (bit36 set via hi bit16), lo = 100
    let v1 = Bits::<37>::from_u128((1u128 << 36) | 100);
    // v2: hi = 0, lo = 23
    let v2 = Bits::<37>::from_u64(23);
    sim.tick_with(|| assert!(prod.try_call(v1).is_some()));
    sim.tick(); // auto-commit lands
    assert_eq!(acc.borrow().sum.to_u128(), (1u128 << 36) | 100);
    assert_eq!(acc.borrow().tag, v1 ^ Bits::<37>::from_u64(0x5a5));
    sim.tick_with(|| assert!(prod.try_call(v2).is_some()));
    sim.tick();
    let out = { let a = acc.borrow(); (a.sum, a.tag) };
    out
}

#[test]
fn bits_model_end_to_end() {
    let (sum, tag) = run(None);
    // sum = ((1<<36)|100) + 23, bit36 forced from hi bit16 of v2 (=0),
    // so the second write clears bit36: sum = 123.
    assert_eq!(sum.to_u128(), 123);
    assert_eq!(tag, Bits::<37>::from_u64(23) ^ Bits::<37>::from_u64(0x5a5));
}

#[test]
fn bits_model_sched_seed_invariant() {
    let base = run(None);
    for seed in [Some(42), Some(7)] {
        assert_eq!(run(seed), base, "seed {seed:?}");
    }
}
