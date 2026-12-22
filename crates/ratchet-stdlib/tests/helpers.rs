//! Tests for `ratchet_stdlib::helpers` (Chisel `chisel3.util`
//! combinational helper pack translation).
//!
//! Equivalence judge: combinational spec formulas, exhaustive
//! over all inputs at small widths — every `Bits<N>` pattern for
//! N in 1..=8 for popcount/thresholds/encoders/one-hot checks,
//! every select pattern for the muxes at N in 1..=6 (including
//! zero-hot and multi-hot, where the translation matches the
//! upstream circuit's defined extension; see `helpers.rs`), and
//! every index 0..32 for `uint_to_oh` (including the upstream
//! truncation cases). A CL component at the bottom exercises the
//! helpers through `pure::` calls inside a `#[once]` body, as a
//! model would.

use ratchet::Bits;
use ratchet_stdlib::helpers::pure;

fn bits<const N: usize>(v: u64) -> Bits<N> {
    Bits::<N>::from_u64(v)
}

/// Exhaustive single-input helpers at width N (N <= 8 here).
fn exhaustive<const N: usize>() {
    for v in 0..(1u64 << N) {
        let x = bits::<N>(v);
        let ctx = format!("N={N} x={v:#b}");
        let pop = v.count_ones();
        assert_eq!(pure::pop_count(x), pop, "pop_count {ctx}");
        let bools: [bool; N] = std::array::from_fn(|i| v >> i & 1 != 0);
        assert_eq!(pure::pop_count_bools(bools), pop, "pop_count_bools {ctx}");
        for n in 0..=(N as u32 + 2) {
            assert_eq!(
                pure::pop_count_at_least(n, x),
                pop >= n,
                "at_least({n}) {ctx}"
            );
            assert_eq!(
                pure::pop_count_greater_than(n, x),
                pop > n,
                "greater_than({n}) {ctx}"
            );
            assert_eq!(
                pure::pop_count_equal_to(n, x),
                pop == n,
                "equal_to({n}) {ctx}"
            );
        }
        // Threshold extremes, including overflow-adjacent n.
        assert!(pure::pop_count_at_least(0, x), "at_least(0) {ctx}");
        assert!(
            !pure::pop_count_at_least(u32::MAX, x),
            "at_least(MAX) {ctx}"
        );
        assert!(
            !pure::pop_count_greater_than(u32::MAX, x),
            "greater_than(MAX) {ctx}"
        );
        assert!(
            !pure::pop_count_equal_to(u32::MAX, x),
            "equal_to(MAX) {ctx}"
        );

        let lsb = if v == 0 {
            None
        } else {
            Some(v.trailing_zeros())
        };
        // Chisel PriorityEncoder: zero-hot falls through to N-1.
        assert_eq!(
            pure::priority_encoder(x),
            lsb.unwrap_or(N as u32 - 1),
            "priority_encoder {ctx}"
        );
        // Migen form: (0, false) on zero-hot.
        assert_eq!(
            pure::priority_encode_valid(x),
            (lsb.unwrap_or(0), v != 0),
            "priority_encode_valid {ctx}"
        );
        assert_eq!(
            pure::priority_encoder_oh(x),
            bits::<N>(lsb.map_or(0, |i| 1u64 << i)),
            "priority_encoder_oh {ctx}"
        );
        // OHToUInt circuit extension: OR of set-bit indices.
        let or_of_indices = (0..N)
            .filter(|&i| v >> i & 1 != 0)
            .fold(0u32, |a, i| a | i as u32);
        assert_eq!(pure::oh_to_uint(x), or_of_indices, "oh_to_uint {ctx}");
        if pop == 1 {
            assert_eq!(
                pure::oh_to_uint(x),
                lsb.expect("one-hot"),
                "oh_to_uint one-hot {ctx}"
            );
        }
        assert_eq!(pure::is_onehot(x), pop == 1, "is_onehot {ctx}");
        assert_eq!(pure::is_onehot0(x), pop <= 1, "is_onehot0 {ctx}");
    }
    // uint_to_oh: upstream truncation to ceil(log2(N)) bits.
    let shift_bits = if N == 1 {
        0
    } else {
        (usize::BITS - (N - 1).leading_zeros()) as u32
    };
    for idx in 0..32u32 {
        let expected = if N == 1 {
            1u64
        } else {
            let truncated = idx & ((1u32 << shift_bits) - 1);
            if (truncated as usize) < N {
                1u64 << truncated
            } else {
                0
            }
        };
        assert_eq!(
            pure::uint_to_oh::<N>(idx),
            bits::<N>(expected),
            "uint_to_oh N={N} idx={idx}"
        );
        // In-range indices round-trip through oh_to_uint.
        if (idx as usize) < N && N > 1 {
            assert_eq!(pure::oh_to_uint(pure::uint_to_oh::<N>(idx)), idx);
            assert!(pure::is_onehot(pure::uint_to_oh::<N>(idx)));
        }
    }
}

#[test]
fn exhaustive_small_widths() {
    exhaustive::<1>();
    exhaustive::<2>();
    exhaustive::<3>();
    exhaustive::<4>();
    exhaustive::<5>();
    exhaustive::<6>();
    exhaustive::<7>();
    exhaustive::<8>();
}

/// Exhaustive muxes at select width N (N <= 6 here), with payload
/// values chosen so OR / priority / default outcomes all differ.
fn exhaustive_mux<const N: usize>() {
    let inputs: [u64; N] = std::array::from_fn(|i| 0x10u64 << (i * 4));
    let bits_inputs: [Bits<32>; N] = std::array::from_fn(|i| Bits::<32>::from_u64(inputs[i]));
    for sel_v in 0..(1u64 << N) {
        let sel = bits::<N>(sel_v);
        let ctx = format!("N={N} sel={sel_v:#b}");
        let lowest = (0..N).find(|&i| sel_v >> i & 1 != 0);
        // mux1h_bits: exact OR-of-masked tree.
        let or_all = (0..N)
            .filter(|&i| sel_v >> i & 1 != 0)
            .fold(0u64, |a, i| a | inputs[i]);
        assert_eq!(
            pure::mux1h_bits(sel, bits_inputs),
            Bits::<32>::from_u64(or_all),
            "mux1h_bits {ctx}"
        );
        // Generic mux1h: lowest wins, default on zero-hot; agrees
        // with the OR tree under the one-hot precondition.
        assert_eq!(
            pure::mux1h(sel, inputs, 0xdead),
            lowest.map_or(0xdead, |i| inputs[i]),
            "mux1h {ctx}"
        );
        if sel_v.count_ones() == 1 {
            assert_eq!(
                pure::mux1h(sel, inputs, 0xdead),
                or_all,
                "mux1h one-hot = OR tree {ctx}"
            );
        }
        // PriorityMux: lowest wins, last input on zero-hot.
        assert_eq!(
            pure::priority_mux(sel, inputs),
            lowest.map_or(inputs[N - 1], |i| inputs[i]),
            "priority_mux {ctx}"
        );
        assert_eq!(
            pure::priority_mux_or(sel, inputs, 0xbeef),
            lowest.map_or(0xbeef, |i| inputs[i]),
            "priority_mux_or {ctx}"
        );
    }
}

#[test]
fn exhaustive_muxes() {
    exhaustive_mux::<1>();
    exhaustive_mux::<2>();
    exhaustive_mux::<3>();
    exhaustive_mux::<4>();
    exhaustive_mux::<5>();
    exhaustive_mux::<6>();
}

#[test]
fn wide_spot_checks() {
    // Beyond exhaustive widths: 37-bit and 512-bit patterns.
    let x = Bits::<37>::from_u128((1u128 << 36) | (1u128 << 17) | 0b101);
    assert_eq!(pure::pop_count(x), 4);
    assert_eq!(pure::priority_encoder(x), 0);
    assert_eq!(pure::priority_encode_valid(x), (0, true));
    assert_eq!(pure::oh_to_uint(x), 36 | 17 | 2 | 0);
    assert!(!pure::is_onehot(x));
    assert!(pure::pop_count_at_least(4, x));
    assert!(!pure::pop_count_at_least(5, x));
    assert!(pure::pop_count_equal_to(4, x));

    let top = pure::uint_to_oh::<512>(511);
    assert!(top.get(511));
    assert!(pure::is_onehot(top));
    assert_eq!(pure::priority_encoder(top), 511);
    assert_eq!(pure::pop_count(Bits::<512>::ONES), 512);
    assert!(pure::pop_count_at_least(512, Bits::<512>::ONES));
    assert!(pure::pop_count_equal_to(512, Bits::<512>::ONES));
    assert!(pure::pop_count_equal_to(
        511,
        Bits::<512>::ONES - Bits::<512>::from_u64(1)
    ));
}

// ---- helpers inside a CL model, via pure:: calls ----

use ratchet::{bind, Caller, Next, Pending, Sim};

#[ratchet::cl_component(synth)]
pub struct HelperStageCL {
    #[ratchet::state(default = 0)]
    pub result: u64,
    #[ratchet::next]
    pub result_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<Bits<8>>,
}

impl HelperStageCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl HelperStageCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: Bits<8>) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_compute(&mut self) {
        if self.req.valid() {
            let x = self.req.consume();
            let pop = pure::pop_count(x) as u64;
            let (idx, any) = pure::priority_encode_valid(x);
            let oh = pure::priority_encoder_oh(x);
            let picked = pure::mux1h_bits(
                oh,
                [
                    Bits::<8>::from_u64(10),
                    Bits::<8>::from_u64(11),
                    Bits::<8>::from_u64(12),
                    Bits::<8>::from_u64(13),
                    Bits::<8>::from_u64(14),
                    Bits::<8>::from_u64(15),
                    Bits::<8>::from_u64(16),
                    Bits::<8>::from_u64(17),
                ],
            );
            let bonus = if pure::is_onehot(x) && pure::pop_count_at_least(1, x) {
                100u64
            } else {
                0u64
            };
            let any_bit = if any { 1u64 } else { 0u64 };
            self.result_next
                .set(pop * 1000 + idx as u64 * 100 + picked.to_u64() + bonus + any_bit);
        }
    }
}

#[test]
fn helpers_in_cl_model() {
    let mut sim = Sim::new();
    let stage = sim.add(HelperStageCL::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, HelperStageCL::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    // x = 0b0001_0100: pop=2, lsb idx=2, picked=12, not one-hot.
    sim.tick_with(|| assert!(prod.try_call(Bits::<8>::from_u64(0b0001_0100)).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().result, 2000 + 200 + 12 + 1);
    // x = 0b0010_0000: pop=1, idx=5, picked=15, one-hot bonus.
    sim.tick_with(|| assert!(prod.try_call(Bits::<8>::from_u64(0b0010_0000)).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().result, 1000 + 500 + 15 + 100 + 1);
    // x = 0: pop=0, idx=0, any=false, picked=0 (zero-hot OR tree).
    sim.tick_with(|| assert!(prod.try_call(Bits::<8>::ZERO).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().result, 0);
}
