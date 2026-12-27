//! Constant-expression / parameter bounds (2026-12-27):
//! IEEE 1800 constant expressions in delay, repetition,
//! goto/non-consecutive, ranged, nexttime, quantifier,
//! and family-index bounds, evaluated at macro time.
//! Parameters are declared in-block
//! (`parameter int LAT = 2;` / `localparam`) or arrive
//! by sequence/property formal substitution; an
//! undeclared identifier refuses by name (the macro
//! cannot see Rust const items). Differential: every
//! const-expr form must build the identical AST to its
//! literal spelling. Mutation controls: precedence
//! (1+2*3 = 7, not 9), ternary branch, $clog2, based
//! literal width truncation, short-circuit division.

use std::collections::BTreeMap;

fn expand(src: &str) -> Result<String, String> {
    let ts: proc_macro2::TokenStream = src.parse().expect("tokenizes");
    ratchet_derive::expand_sva(ts)
        .map(|out| out.to_string())
        .map_err(|e| e.to_string())
}

#[test]
fn const_bounds_ast_equals_literal() {
    let got = ratchet::sva! {
        census(req, grant, busy, count);
        parameter int LAT = 1 + 1;
        localparam HI = LAT * 3, LO = $clog2(8);
        a: assert property (@(posedge clk) req |-> ##[LO:HI] grant);
        b: assert property (@(posedge clk) req ##(LAT) grant);
        c: cover property (@(posedge clk) busy[*LAT:HI - 2]);
        d: cover property (@(posedge clk) grant[->LAT:HI - 2]);
        e: cover property (@(posedge clk) grant[=LAT within HI]);
        f: assert property (@(posedge clk) always [LO:HI] (count >= 0));
        g: assert property (@(posedge clk) nexttime [LAT] grant);
        h: assert property (@(posedge clk) req |-> ##[1:2 ** 3] grant);
        i: assert property (@(posedge clk) req |-> ##[1:4'd6] grant);
        j: assert property (@(posedge clk) req |-> ##[1:(1 < 2) ? 5 : 9] grant);
        k: assert property (@(posedge clk) req |-> ##[0:1 + 2 * 3] grant);
        l: assert property (@(posedge clk) forall(i, 0..LAT, count >= i));
        m: assert property (@(posedge clk) req[1 + 1] |-> grant);
        n: assert property (@(posedge clk) (count)[HI - 1:0] >= 0);
    };
    let want = ratchet::sva! {
        census(req, grant, busy, count);
        a: assert property (@(posedge clk) req |-> ##[3:6] grant);
        b: assert property (@(posedge clk) req ##2 grant);
        c: cover property (@(posedge clk) busy[*2:4]);
        d: cover property (@(posedge clk) grant[->2:4]);
        e: cover property (@(posedge clk) grant[=2 within 6]);
        f: assert property (@(posedge clk) always [3:6] (count >= 0));
        g: assert property (@(posedge clk) nexttime [2] grant);
        h: assert property (@(posedge clk) req |-> ##[1:8] grant);
        i: assert property (@(posedge clk) req |-> ##[1:6] grant);
        j: assert property (@(posedge clk) req |-> ##[1:5] grant);
        k: assert property (@(posedge clk) req |-> ##[0:7] grant);
        l: assert property (@(posedge clk) forall(i, 0..2, count >= i));
        m: assert property (@(posedge clk) req[2] |-> grant);
        n: assert property (@(posedge clk) (count)[5:0] >= 0);
    };
    assert_eq!(got.len(), want.len());
    for (g, w) in got.iter().zip(want.iter()) {
        assert_eq!(g.prop, w.prop, "const-expr AST != literal AST");
    }
    println!("const bounds: {} props AST-identical to literal", got.len());
}

#[test]
fn const_bounds_evaluator_and_formal_actual() {
    // Formal actual spelled as a const-expr substitutes
    // into the bound; evaluator deciding cycle exact.
    let props = ratchet::sva! {
        census(req, grant);
        sequence resp(int bound = 3);
            req |-> ##[1:bound] grant;
        endsequence
        p: assert property (@(posedge clk) resp(1 + 1));
    };
    let rows: Vec<BTreeMap<String, u128>> = (0..5)
        .map(|c| {
            BTreeMap::from([
                ("req".to_string(), u128::from(c == 0)),
                ("grant".to_string(), u128::from(c == 2)),
            ])
        })
        .collect();
    assert_eq!(props[0].prop.eval(&rows, 0), Some(true));
    // Mutation: grant at cycle 3 is outside ##[1:2].
    let late: Vec<BTreeMap<String, u128>> = (0..5)
        .map(|c| {
            BTreeMap::from([
                ("req".to_string(), u128::from(c == 0)),
                ("grant".to_string(), u128::from(c == 3)),
            ])
        })
        .collect();
    assert_eq!(props[0].prop.eval(&late, 0), Some(false));
    println!("const bounds evaluator: bound=2 exact, late grant false");
}

#[test]
fn const_bounds_refusals_named() {
    let census = "census(req, grant, count); ";
    for (src, needle) in [
        // Undeclared parameter: macro cannot see Rust consts.
        ("assert property (@(posedge clk) req ##N grant);",
         "constant-expression/parameter bound `N`"),
        ("assert property (@(posedge clk) req[*N]);",
         "constant-expression/parameter bound `N`"),
        // Division by zero, incl. in a parameter initializer.
        ("assert property (@(posedge clk) req |-> ##[1:4/0] grant);",
         "division by zero in a constant-expression bound"),
        ("parameter LAT = 1/0; assert property (@(posedge clk) req);",
         "division by zero in a constant-expression bound"),
        // Overflow / bad shift / x digits / real literal.
        ("assert property (@(posedge clk) req |-> ##[1:2**127] grant);",
         "overflow"),
        ("assert property (@(posedge clk) req |-> ##[1:1<<128] grant);",
         "shift by 128"),
        ("assert property (@(posedge clk) req |-> ##[1:4'bx010] grant);",
         "x/z digits"),
        // Parameter shadowing / redefinition / no initializer.
        ("parameter req = 2; assert property (@(posedge clk) req);",
         "shadows an existing binding"),
        ("parameter LAT = 2; localparam LAT = 3; \
          assert property (@(posedge clk) req);",
         "shadows an existing binding"),
        ("parameter LAT; assert property (@(posedge clk) req);",
         "needs `= <const-expr>`"),
        // Negative bound still refuses at the use site.
        ("parameter LAT = 0 - 1; \
          assert property (@(posedge clk) req ##LAT grant);",
         "negative ## delay"),
        // Dynamic quantifier bound.
        ("assert property (@(posedge clk) forall(i, 0..count, count >= i));",
         "dynamic quantification range bound"),
    ] {
        let e = expand(&format!("{census}{src}"))
            .expect_err("must refuse by name");
        assert!(e.contains(needle), "{src}: {e} lacks {needle:?}");
        assert!(
            e.contains("named refusal") || e.contains("outside the supported fragment"),
            "{src}: {e}"
        );
    }
    // Short-circuit: untaken division by zero is not evaluated.
    expand(&format!(
        "{census}assert property (@(posedge clk) \
         req |-> ##[1:(1 ? 4 : 1/0)] grant);"
    ))
    .expect("short-circuit ternary parses");
    println!("const bounds refusals: all named, short-circuit ok");
}
