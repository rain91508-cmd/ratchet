// Fixture component exercising the SECDED ECC pure helpers
// (tranche item 6, `crc_ecc::pure::ecc_encode` / `ecc_decode`)
// at two data widths, for the SV corpus equivalence harness in
// `tests/corpus_tranche.rs`. Compiled for the CL side and passed
// as source text to the emitter together with
// `crates/ratchet-stdlib/src/crc_ecc.rs`. The stimulus flips
// codeword/parity bits between encode and decode, so single,
// parity, double, and syndrome-past-codeword cases all occur.

use ratchet::{cl_component, cl_impl, Bits, ClTrace, Pending};
use ratchet_stdlib::crc_ecc::{pure, EccDecoded, EccEncoded};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
pub struct EccInputs {
    pub data: Bits<8>,
    pub cw_mask: Bits<12>,
    pub parity_flip: bool,
    pub data2: Bits<16>,
    pub cw_mask2: Bits<21>,
    pub parity_flip2: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ClTrace)]
pub struct EccOutputs {
    pub enc_parity: bool,
    pub enc_code: Bits<12>,
    pub dec_data: Bits<8>,
    pub syndrome: Bits<4>,
    pub single_error: bool,
    pub parity_error: bool,
    pub double_error: bool,
    pub enc2_parity: bool,
    pub enc2_code: Bits<21>,
    pub dec2_data: Bits<16>,
    pub syndrome2: Bits<5>,
    pub single2_error: bool,
    pub parity2_error: bool,
    pub double2_error: bool,
}

#[cl_component(synth)]
pub struct EccStage {
    #[state(default = 0)]
    pub acc: u64,
    #[pending(vis = bypass)]
    pub req: Pending<EccInputs>,
}

impl EccStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl EccStage {
    #[callee]
    pub fn compute(&mut self, inp: EccInputs) -> EccOutputs {
        self.req.set(inp);
        // Turbofish specialization: PW/CW appear only in the
        // return type and helper body, not in the argument.
        let enc = pure::ecc_encode::<8, 4, 12>(inp.data);
        let corrupted: EccEncoded<12> = EccEncoded {
            parity: enc.parity != inp.parity_flip,
            code_word: enc.code_word ^ inp.cw_mask,
        };
        let dec = pure::ecc_decode::<8, 4, 12>(corrupted);
        // Second width, annotated return type plus turbofish
        // (PW is not inferable from the argument or result alone).
        let enc2: EccEncoded<21> = pure::ecc_encode::<16, 5, 21>(inp.data2);
        let corrupted2: EccEncoded<21> = EccEncoded {
            parity: enc2.parity != inp.parity_flip2,
            code_word: enc2.code_word ^ inp.cw_mask2,
        };
        let dec2: EccDecoded<16, 5> = pure::ecc_decode::<16, 5, 21>(corrupted2);
        EccOutputs {
            enc_parity: enc.parity,
            enc_code: enc.code_word,
            dec_data: dec.data,
            syndrome: dec.syndrome,
            single_error: dec.single_error,
            parity_error: dec.parity_error,
            double_error: dec.double_error,
            enc2_parity: enc2.parity,
            enc2_code: enc2.code_word,
            dec2_data: dec2.data,
            syndrome2: dec2.syndrome,
            single2_error: dec2.single_error,
            parity2_error: dec2.parity_error,
            double2_error: dec2.double_error,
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
                .wrapping_add(inp.data.to_u64())
                .wrapping_add(inp.cw_mask.to_u64());
        }
    }
}
