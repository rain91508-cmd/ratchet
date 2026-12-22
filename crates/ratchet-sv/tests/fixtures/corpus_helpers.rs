// Fixture component exercising every `helpers::pure` combinational
// helper (tranche item 4) through one callee, for the SV corpus
// equivalence harness in `tests/corpus_tranche.rs`. This file is
// both compiled for the CL side (included by the test) and passed
// as source text to the emitter together with
// `crates/ratchet-stdlib/src/helpers.rs`, so both sides lower the
// identical definition. The `pure::` call spelling matches the
// emitter's qualified-name lookup for the helpers module.

use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
use ratchet_stdlib::helpers::pure;

#[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
pub struct HelperInputs {
    pub sel: Bits<6>,
    pub data: Bits<8>,
    pub idx: u32,
    pub flags: [bool; 6],
    pub words: [Bits<8>; 6],
    pub vals: [u64; 6],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
pub struct HelperOutputs {
    pub pop: u32,
    pub pop_bools: u32,
    pub at_least: bool,
    pub greater: bool,
    pub equal: bool,
    pub prio: u32,
    pub prio_valid_idx: u32,
    pub prio_valid_any: bool,
    pub prio_oh: Bits<6>,
    pub oh_uint: u32,
    pub uint_oh: Bits<6>,
    pub onehot: bool,
    pub onehot0: bool,
    pub mux_bits: Bits<8>,
    pub mux: u64,
    pub prio_mux: u64,
    pub prio_mux_or: u64,
}

#[cl_component(synth)]
pub struct HelpersStage {
    #[state(default = 0)]
    pub acc: u64,
    #[pending(vis = bypass)]
    pub req: Pending<HelperInputs>,
}

impl HelpersStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl HelpersStage {
    /// One combinational evaluation of the whole helper pack.
    /// `n` ranges over 0..=10 so the popcount threshold forms hit
    /// every special case (0, 1, 2, generic, N-1, N, >N for N=8).
    #[callee]
    pub fn compute(&mut self, inp: HelperInputs) -> HelperOutputs {
        self.req.set(inp);
        let n = inp.idx % 11;
        let (prio_valid_idx, prio_valid_any) = pure::priority_encode_valid(inp.sel);
        // Return-type unification: N appears only in the result.
        let uint_oh: Bits<6> = pure::uint_to_oh(inp.idx);
        HelperOutputs {
            pop: pure::pop_count(inp.data),
            pop_bools: pure::pop_count_bools(inp.flags),
            at_least: pure::pop_count_at_least(n, inp.data),
            greater: pure::pop_count_greater_than(n, inp.data),
            equal: pure::pop_count_equal_to(n, inp.data),
            prio: pure::priority_encoder(inp.sel),
            prio_valid_idx,
            prio_valid_any,
            prio_oh: pure::priority_encoder_oh(inp.sel),
            oh_uint: pure::oh_to_uint(inp.sel),
            uint_oh,
            onehot: pure::is_onehot(inp.sel),
            onehot0: pure::is_onehot0(inp.sel),
            mux_bits: pure::mux1h_bits(inp.sel, inp.words),
            mux: pure::mux1h(inp.sel, inp.vals, 0xdead_u64),
            prio_mux: pure::priority_mux(inp.sel, inp.vals),
            prio_mux_or: pure::priority_mux_or(inp.sel, inp.vals, 0xbeef_u64),
        }
    }

    #[callee]
    pub fn acc(&self) -> u64 {
        self.acc
    }

    #[commit]
    pub fn up_state(&mut self) {
        if self.req.valid() {
            let inp = self.req.consume();
            self.acc = self
                .acc
                .wrapping_add(pure::pop_count(inp.data) as u64)
                .wrapping_add(pure::oh_to_uint(inp.sel) as u64);
        }
    }
}
