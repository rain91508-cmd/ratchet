//! Local closure calls and derived-`Default` values in
//! the formal encoder: a locally bound closure
//! inline-expands at its direct call sites (captures
//! resolve in the enclosing environment, parameters
//! and closure-local bindings are scoped, `FnMut`
//! capture mutation persists, `move` captures snapshot
//! at the definition), and `Type::default()` expands
//! the derived-Default value of a plain-data type
//! (including a non-first `#[default]` enum variant).
//! A `let g = f;` alias calls like `f`, and a
//! non-closure binding shadows a same-named closure.
//! Closure-as-value otherwise, and hand-written/unknown
//! `Default`, refuse by name. Each positive model is checked
//! against its hand-inlined equivalent by concrete
//! tick evaluation.

use ratchet_formal::{encode, EncodeConfig, Encoded};
use std::collections::BTreeMap;

fn src(extra: &str, body: &str) -> String {
    format!(
        r#"
use ratchet::{{cl_component, cl_impl, Next, Pending}};
{extra}
#[cl_component]
pub struct ClosureCL {{
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    pub base: u64,
}}
impl ClosureCL {{
    pub fn construct() -> Self {{ Self::cl_new(10) }}
}}
#[cl_impl]
impl ClosureCL {{
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {{ self.req.set(v); }}
    #[once]
    pub fn step(&mut self) {{
        if self.req.valid() {{
            let v = self.req.consume();
            {body}
        }}
    }}
}}
"#
    )
}

fn encode_src(extra: &str, body: &str) -> Encoded {
    let s = src(extra, body);
    let cfg = EncodeConfig::new("ClosureCL").config_value("base", "10");
    encode(&[&s], &cfg).expect("encode ClosureCL")
}

fn encode_err(extra: &str, body: &str) -> String {
    let s = src(extra, body);
    let cfg = EncodeConfig::new("ClosureCL").config_value("base", "10");
    match encode(&[&s], &cfg) {
        Ok(_) => panic!("model must refuse by name:\n{s}"),
        Err(e) => e,
    }
}

/// Concrete differential: both encodings take the
/// same input sequence and must agree on next state,
/// outputs, legality, and obligation violations.
fn assert_equivalent(a: &Encoded, b: &Encoded) {
    let mut state_a = a.ts.initial_state();
    let mut state_b = b.ts.initial_state();
    for (cycle, value) in [0u128, 1, 5, 50, 200, 3, 0].iter().enumerate() {
        let inputs = |enc: &Encoded| -> BTreeMap<String, u128> {
            enc.ts
                .inputs
                .iter()
                .map(|v| {
                    let val = if v.name.ends_with("_called") {
                        u128::from(cycle != 6)
                    } else {
                        *value
                    };
                    (v.name.clone(), val)
                })
                .collect()
        };
        let (_, next_a, out_a, legal_a, viol_a) =
            a.ts.eval_tick(&state_a, &inputs(a));
        let (_, next_b, out_b, legal_b, viol_b) =
            b.ts.eval_tick(&state_b, &inputs(b));
        assert_eq!(next_a, next_b, "next state, cycle {cycle}");
        assert_eq!(out_a, out_b, "outputs, cycle {cycle}");
        assert_eq!(legal_a, legal_b, "legality, cycle {cycle}");
        assert_eq!(viol_a, viol_b, "violations, cycle {cycle}");
        assert!(viol_a.is_empty(), "violations, cycle {cycle}: {viol_a:?}");
        state_a = next_a;
        state_b = next_b;
    }
}

#[test]
fn closure_capture_param_scope_and_helper() {
    // Capture of a config field, parameter shadowing
    // an outer local (restored after the call), a
    // closure inside a free helper, and an immediate
    // closure call.
    let with = encode_src(
        "pub fn bump(v: u64, base: u64) -> u64 { let f = |x: u64| x + base; f(v) }",
        "let x = 7u64; \
         let f = |x: u64| x + self.base; \
         let a = f(v); \
         let b = bump(v, self.base); \
         let c = (|y: u64| y + 1)(v); \
         self.acc_next.set(a + b + c + x);",
    );
    let hand = encode_src(
        "",
        "let x = 7u64; \
         let a = v + self.base; \
         let b = v + self.base; \
         let c = v + 1; \
         self.acc_next.set(a + b + c + x);",
    );
    assert!(with.ts.shapes.iter().any(|s| s == "local-closure"));
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_fnmut_block_return_and_local_scope() {
    // FnMut capture mutation persists across calls and
    // is visible after; a closure-local `return` exits
    // only the closure; a closure-local binding
    // shadows the captured name for the call only.
    let with = encode_src(
        "",
        "let mut n = v; \
         let mut f = |x: u64| { \
             n += x; \
             let v = n + 1; \
             if n > 100 { return n; } \
             v \
         }; \
         let a = f(1); \
         let b = f(2); \
         self.acc_next.set(a + b + n + v);",
    );
    let hand = encode_src(
        "",
        "let mut n = v; \
         n += 1; \
         let a = if n > 100 { n } else { n + 1 }; \
         n += 2; \
         let b = if n > 100 { n } else { n + 1 }; \
         self.acc_next.set(a + b + n + v);",
    );
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_move_snapshot() {
    // A move closure captures by value at the
    // definition: later assignment to the outer local
    // does not reach it, and its FnMut state carries
    // across calls without touching the outer local.
    let with = encode_src(
        "",
        "let mut n = v; \
         let mut f = move || { n += 1; n }; \
         n = 1000; \
         let a = f(); \
         let b = f(); \
         self.acc_next.set(a + b + n);",
    );
    let hand = encode_src(
        "",
        "let mut captured = v; \
         captured += 1; \
         let a = captured; \
         captured += 1; \
         let b = captured; \
         self.acc_next.set(a + b + 1000);",
    );
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_slot_op_orders_at_call_site() {
    // A slot set inside a closure body charges the
    // action summary, and the derived readiness sees
    // the consume that precedes the call.
    let with = encode_src(
        "",
        "let f = |x: u64| { self.acc_next.set(x + self.base); }; \
         f(v);",
    );
    let hand = encode_src("", "self.acc_next.set(v + self.base);");
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_alias_and_shadowing_by_non_closure() {
    // `let g = f; g(v)` aliases a locally bound closure
    // (including alias-of-alias and self-alias), an
    // `FnMut` alias keeps mutating the captured local, a
    // `move` alias starts from the source's current
    // snapshot and then evolves independently, and a
    // non-closure binding shadows a closure (same block,
    // inner block with the outer closure restored after,
    // pattern binding, and a binding initialized by
    // calling the closure it shadows).
    let with = encode_src(
        "",
        "let f = |x: u64| x + self.base; \
         let g = f; \
         let h = g; \
         let mut total = g(v) + h(v) + f(v); \
         let f = f; \
         total += f(v); \
         let mut n = v; \
         let mut inc = || { n += 1; n }; \
         let mut inc2 = inc; \
         total += inc2() + inc2() + n; \
         let mut m = v; \
         let mut mv = move || { m += 1; m }; \
         total += mv(); \
         let mut mv2 = mv; \
         total += mv2() + mv() + m; \
         let sh = |x: u64| x + 100; \
         total += sh(v); \
         let sh = v + 1; \
         total += sh; \
         let blk = |x: u64| x + 2; \
         { let blk = v + 3; total += blk; } \
         total += blk(v); \
         let pat = |x: u64| x + 4; \
         total += pat(v); \
         let (pat, _) = (v + 5, 0u64); \
         total += pat; \
         let selfsh = |x: u64| x + 6; \
         let selfsh = selfsh(v); \
         total += selfsh; \
         let mut rebind = |x: u64| x + 7; \
         rebind = f; \
         total += rebind(v); \
         self.acc_next.set(total);",
    );
    let hand = encode_src(
        "",
        "let mut total = (v + self.base) * 4; \
         let mut n = v; \
         n += 1; total += n; \
         n += 1; total += n + n; \
         let mut m = v; \
         m += 1; total += m; \
         let mut m2 = m; \
         m2 += 1; total += m2; \
         m += 1; total += m + v; \
         total += v + 100; \
         total += v + 1; \
         total += v + 3; \
         total += v + 2; \
         total += v + 4; \
         total += v + 5; \
         total += v + 6; \
         total += v + self.base; \
         self.acc_next.set(total);",
    );
    assert_equivalent(&with, &hand);

    // An aliased closure's slot op orders at the alias
    // call site, exactly as the source closure's does.
    let with = encode_src(
        "",
        "let f = |x: u64| { self.acc_next.set(x + self.base); }; \
         let g = f; \
         g(v);",
    );
    let hand = encode_src("", "self.acc_next.set(v + self.base);");
    assert_equivalent(&with, &hand);
}

const TYPES: &str = r#"
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Mode {
    Run(u64),
    #[default]
    Idle,
    Done,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Inner {
    pub a: u64,
    pub flag: bool,
    pub opt: Option<u32>,
    pub arr: [u16; 3],
    pub pair: (u8, bool),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Packet {
    pub inner: Inner,
    pub mode: Mode,
    pub n: u32,
}
"#;

#[test]
fn default_nested_plain_data_and_enum_variant() {
    // Derived Default over nested struct/tuple/array/
    // Option/numeric/bool, with the #[default] enum
    // variant at index 1 (non-zero tag).
    let with = encode_src(
        TYPES,
        "let p = Packet::default(); \
         let tag = p.mode as u64; \
         let none_bonus = if p.inner.opt.is_none() { 10u64 } else { 0u64 }; \
         let flag_bonus = if p.inner.flag { 100u64 } else { 0u64 }; \
         let arr_sum = p.inner.arr[0] as u64 + p.inner.arr[2] as u64; \
         let q: Packet = Default::default(); \
         let r = Packet { n: 5, ..Default::default() }; \
         self.acc_next.set(v + tag + none_bonus + flag_bonus + arr_sum \
             + p.inner.a + p.inner.pair.0 as u64 + p.n as u64 \
             + (q.mode as u64) + r.n as u64 + (r.mode as u64) \
             + u64::default() + Option::<u64>::default().unwrap_or(3));",
    );
    let hand = encode_src(
        TYPES,
        "let p = Packet { \
             inner: Inner { a: 0, flag: false, opt: None, \
                 arr: [0, 0, 0], pair: (0, false) }, \
             mode: Mode::Idle, n: 0 }; \
         let tag = p.mode as u64; \
         let none_bonus = if p.inner.opt.is_none() { 10u64 } else { 0u64 }; \
         let flag_bonus = if p.inner.flag { 100u64 } else { 0u64 }; \
         let arr_sum = p.inner.arr[0] as u64 + p.inner.arr[2] as u64; \
         let q = p; \
         let r = Packet { n: 5, ..p }; \
         self.acc_next.set(v + tag + none_bonus + flag_bonus + arr_sum \
             + p.inner.a + p.inner.pair.0 as u64 + p.n as u64 \
             + (q.mode as u64) + r.n as u64 + (r.mode as u64) \
             + 0 + 3);",
    );
    assert!(with.ts.shapes.iter().any(|s| s == "default-value"));
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_and_default_refusals_are_named() {
    // Closure used as a value / passed / stored.
    let e = encode_err(
        "",
        "let f = |x: u64| x + 1; self.acc_next.set(f);",
    );
    assert!(e.contains("closure `f` used as a value"), "{e}");
    let e = encode_err(
        "pub fn id(v: u64) -> u64 { v }",
        "let f = |x: u64| x + 1; self.acc_next.set(id(f));",
    );
    assert!(e.contains("used as a value"), "{e}");
    let e = encode_err(
        TYPES,
        "let p = Packet { n: |x: u32| x, ..Packet::default() }; \
         self.acc_next.set(v + p.n as u64);",
    );
    assert!(e.contains("closure used as a value"), "{e}");
    // Adapter closures keep their existing refusal.
    let e = encode_err(
        "",
        "let y = Some(v).map(|x: u64| x + 1); \
         self.acc_next.set(y.unwrap_or(0));",
    );
    assert!(e.contains("closure method map"), "{e}");

    // Hand-written impl Default visible in the source.
    let e = encode_err(
        "pub struct Hand { pub n: u64 } \
         impl Default for Hand { fn default() -> Self { Hand { n: 42 } } }",
        "let h = Hand::default(); self.acc_next.set(v + h.n);",
    );
    assert!(e.contains("hand-written `impl Default for Hand`"), "{e}");
    // Nested hand-written field under a derived outer.
    let e = encode_err(
        "pub struct Hand { pub n: u64 } \
         impl Default for Hand { fn default() -> Self { Hand { n: 42 } } } \
         #[derive(Default)] pub struct Outer { pub inner: Hand }",
        "let o = Outer::default(); self.acc_next.set(v + o.inner.n);",
    );
    assert!(e.contains("hand-written `impl Default for Hand`"), "{e}");
    // Unknown / foreign type.
    let e = encode_err(
        "",
        "let h = Foreign::default(); self.acc_next.set(v);",
    );
    assert!(e.contains("unknown type"), "{e}");
    // Named type without a derived Default visible.
    let e = encode_err(
        "pub struct Plain { pub n: u64 }",
        "let h = Plain::default(); self.acc_next.set(v + h.n);",
    );
    assert!(e.contains("no derived Default visible for Plain"), "{e}");
    // Derived enum without a #[default] variant.
    let e = encode_err(
        "#[derive(Default)] pub enum E { A, B }",
        "let h = E::default(); self.acc_next.set(v + h as u64);",
    );
    assert!(e.contains("no #[default] variant"), "{e}");
    // Default::default() with no type anywhere.
    let e = encode_err(
        "",
        "let h = Default::default(); self.acc_next.set(v);",
    );
    assert!(e.contains("unknown Default impl"), "{e}");
}

#[test]
fn closure_nested_conditional_rebind_and_loop() {
    let with = encode_src(
        "",
        "let mut total = 0u64; \
         let f = |x: u64| { let g = |y: u64| x + y; g(1) }; \
         total += f(v); \
         if v > 10 { let f = |x: u64| x + 100; total += f(v); } \
         total += f(v); \
         let mut h = |x: u64| x + 1; \
         total += h(v); \
         h = |x: u64| x + 2; \
         total += h(v); \
         let mut n = 0u64; \
         let mut counter = || { n += 1; n }; \
         for i in 0..3 { \
             total += counter(); \
             let g = |x: u64| x + i; \
             total += g(v); \
         } \
         self.acc_next.set(total + n);",
    );
    let hand = encode_src(
        "",
        "let mut total = 0u64; \
         total += v + 1; \
         if v > 10 { total += v + 100; } \
         total += v + 1; \
         total += v + 1; \
         total += v + 2; \
         let mut n = 0u64; \
         for i in 0..3 { \
             n += 1; \
             total += n; \
             total += v + i; \
         } \
         self.acc_next.set(total + n);",
    );
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_reference_tuple_param_and_try() {
    let with = encode_src(
        "",
        "let mut n = v; \
         let mut f = |r: &mut u64| { *r += 1; *r }; \
         let a = f(&mut n); \
         let g = |(x, y): (u64, u64)| x + y; \
         let b = g((v, 2)); \
         let h = |x: Option<u64>| -> Option<u64> { Some(x? + 1) }; \
         let c = h(Some(v)).unwrap_or(0); \
         let d = h(None).unwrap_or(9); \
         self.acc_next.set(a + n + b + c + d);",
    );
    let hand = encode_src(
        "",
        "let mut n = v; \
         n += 1; \
         let a = n; \
         let b = v + 2; \
         let c = v + 1; \
         let d = 9u64; \
         self.acc_next.set(a + n + b + c + d);",
    );
    assert_equivalent(&with, &hand);
}

#[test]
fn closure_in_callee_and_plain_method() {
    let with = r#"
use ratchet::{cl_component, cl_impl, Next, Pending};
#[cl_component]
pub struct ClosureCL {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    pub base: u64,
}
impl ClosureCL {
    pub fn construct() -> Self { Self::cl_new(10) }
}
#[cl_impl]
impl ClosureCL {
    fn compute(&mut self, v: u64) -> u64 {
        let f = |x: u64| x + self.base;
        f(v)
    }
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        let f = |x: u64| x + 1;
        self.req.set(f(v));
    }
    #[once]
    pub fn step(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let a = self.compute(v);
            self.acc_next.set(a);
        }
    }
}
"#;
    let hand = with
        .replace("let f = |x: u64| x + self.base;\n        f(v)", "v + self.base")
        .replace("let f = |x: u64| x + 1;\n        self.req.set(f(v));", "self.req.set(v + 1);");
    let cfg = EncodeConfig::new("ClosureCL").config_value("base", "10");
    let with = encode(&[with], &cfg).expect("encode with closures");
    let hand = encode(&[&hand], &cfg).expect("encode hand-inlined");
    assert_equivalent(&with, &hand);
}

#[test]
fn default_generic_tuple_struct_inherent_and_expected_positions() {
    let extra = format!(
        "{TYPES}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Wrap<T> {{ pub v: T, pub n: u64 }}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Pair(pub Mode, pub u64);
pub struct Hand {{ pub n: u64 }}
impl Default for Hand {{ fn default() -> Self {{ Hand {{ n: 42 }} }} }}
pub struct Inherent {{ pub n: u64 }}
impl Inherent {{ pub fn default() -> Self {{ Inherent {{ n: 7 }} }} }}
impl Packet {{
    pub fn fresh() -> Packet {{ Self::default() }}
    pub fn fresh_tag() -> u64 {{ let p = Self::default(); p.mode as u64 }}
}}
pub fn make_packet() -> Packet {{ Default::default() }}
pub fn make_mode() -> Mode {{ match 1u64 {{ _ => Default::default() }} }}
"
    );
    let with = encode_src(
        &extra,
        "let w = Wrap::<Mode>::default(); \
         let pair = Pair::default(); \
         let arr = <[Mode; 2]>::default(); \
         let m: Option<Mode> = None; \
         let mut p = Packet::default(); \
         let mut f = || { p.n += 1; p.n as u64 }; \
         let a = f(); \
         let b = f(); \
         p = Default::default(); \
         self.acc_next.set(v + (w.v as u64) + w.n + (pair.0 as u64) + pair.1 \
             + (arr[1] as u64) + (m.unwrap_or_default() as u64) \
             + Inherent::default().n + (Packet::fresh().mode as u64) \
             + Packet::fresh_tag() + (make_packet().mode as u64) \
             + (make_mode() as u64) \
             + if Option::<Hand>::default().is_none() { 5u64 } else { 0u64 } \
             + a + b + p.n as u64 + (p.mode as u64) \
             + if bool::default() { 100u64 } else { 0u64 });",
    );
    let hand = encode_src(
        &extra,
        "self.acc_next.set(v + 1 + 0 + 1 + 0 + 1 + 1 + 7 + 1 + 1 + 1 + 1 + 5 + 1 + 2 + 0 + 1 + 0);",
    );
    assert_equivalent(&with, &hand);
}

#[test]
fn default_state_field_init_tag() {
    let s = format!(
        r#"
use ratchet::{{cl_component, cl_impl, Next, Pending}};
{TYPES}
#[cl_component]
pub struct ClosureCL {{
    #[state(default = Mode::default())]
    pub mode: Mode,
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    pub base: u64,
}}
impl ClosureCL {{
    pub fn construct() -> Self {{ Self::cl_new(10) }}
}}
#[cl_impl]
impl ClosureCL {{
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {{ self.req.set(v); }}
    #[once]
    pub fn step(&mut self) {{
        if self.req.valid() {{
            let v = self.req.consume();
            self.acc_next.set(v + self.mode as u64);
        }}
    }}
}}
"#
    );
    let cfg = EncodeConfig::new("ClosureCL").config_value("base", "10");
    let enc = encode(&[&s], &cfg).expect("encode state default");
    let init = enc.ts.initial_state();
    assert_eq!(
        init.get("mode.tag"),
        Some(&1),
        "initial state carries the #[default] variant tag: {init:?}"
    );
}
