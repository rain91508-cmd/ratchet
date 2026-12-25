//! SV size folding: sound-constant propagation, helper CSE,
//! and dead-temp elimination. Constant helper calls collapse
//! to literals, repeated identical pure calls emit once, and
//! fault assertions for constant faults are never folded away.

use ratchet_sv::{emit, EmitConfig, SourceFile};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, cl_pure, Bits, Pending};

#[cl_pure]
pub mod pure {
    use super::Bits;

    pub fn mask(nbits: usize) -> Bits<32> {
        let mut result: Bits<32> = Bits::ZERO;
        let mut i: usize = 0;
        while i < 32 {
            if i < nbits {
                result.set(i, true);
            }
            i += 1;
        }
        result
    }

    pub fn ceil_log2(x: usize) -> usize {
        if x <= 1 {
            return 0;
        }
        let mut bits: usize = 0;
        let mut covered: usize = 1;
        let mut iter: usize = 0;
        while iter < 6 {
            if covered < x {
                covered = covered * 2;
                bits += 1;
            }
            iter += 1;
        }
        bits
    }
}

#[cl_component(synth)]
pub struct FoldStage {
    #[state(default = 0)]
    pub total: u64,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl FoldStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FoldStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[commit]
    pub fn process(&mut self) {
        if self.req.valid() {
            let m = pure::mask(3);
            let a = pure::ceil_log2(4);
            let b = pure::ceil_log2(4);
            let c = pure::ceil_log2(4);
            self.total = self
                .total
                .wrapping_add(m.to_u64())
                .wrapping_add((a + b + c) as u64);
        }
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
        }
    }
}
"#;

#[test]
fn constant_helpers_fold_and_cse() {
    let emitted = emit(
        &[SourceFile {
            name: "fold.rs".to_string(),
            text: SRC.to_string(),
        }],
        &EmitConfig {
            component: "FoldStage".to_string(),
            ..Default::default()
        },
    )
    .expect("emit FoldStage");
    // mask(3) = 7 and ceil_log2(4) = 2 fold to literals; the
    // three identical ceil_log2(4) calls CSE to one lowering
    // whose constant return propagates, so no bounds assertion
    // temps survive for the constant-index mask loop.
    assert!(
        emitted.sv.contains("32'h7"),
        "mask(3) literal missing:\n{}",
        emitted.sv
    );
    assert!(
        !emitted.sv.contains("a_bounds"),
        "constant-index bounds assert survived:\n{}",
        emitted.sv
    );
    assert!(
        emitted.shapes.contains("dead-temp-elimination"),
        "shapes: {:?}",
        emitted.shapes
    );
    // The whole module stays small: unrolled mask/ceil loops
    // would add hundreds of lines.
    assert!(
        emitted.sv.lines().count() < 1300,
        "emitted {} lines",
        emitted.sv.lines().count()
    );
}

const FAULT_SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Pending};

#[cl_component(synth)]
pub struct FaultFold {
    #[state(default = 0)]
    pub total: i32,
    #[pending(vis = bypass)]
    pub req: Pending<i32>,
}

impl FaultFold {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FaultFold {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: i32) {
        self.req.set(v);
    }

    #[commit]
    pub fn process(&mut self) {
        if self.req.valid() {
            let big: i32 = 2147483647;
            let over: i32 = big + 1;
            let zero: i32 = 0;
            let div: i32 = big / zero;
            self.total = over + div;
        }
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
        }
    }
}
"#;

#[test]
fn constant_faults_keep_assertions() {
    let emitted = emit(
        &[SourceFile {
            name: "fault_fold.rs".to_string(),
            text: FAULT_SRC.to_string(),
        }],
        &EmitConfig {
            component: "FaultFold".to_string(),
            ..Default::default()
        },
    )
    .expect("emit FaultFold");
    // Constant overflow and div-by-zero must not fold away:
    // their fault assertion temps remain.
    assert!(
        emitted.sv.contains("a_overflow"),
        "overflow assert folded away:\n{}",
        emitted.sv
    );
    assert!(
        emitted.sv.contains("a_div_zero"),
        "div-zero assert folded away:\n{}",
        emitted.sv
    );
}
