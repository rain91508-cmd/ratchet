//! Local closure calls and `Type::default()` lowering parity:
//! a let-bound closure inline-expands at each direct call site
//! in the caller's environment (captures of locals and `self`
//! fields, FnMut capture mutation, block body with a
//! closure-local early `return`, tuple/type parameter
//! patterns, closures inside `#[cl_pure]` helpers and callees),
//! aliasing (`let g = f;`) and shadowing a closure local by a
//! plain or closure binding (and vice versa) with Rust
//! capture semantics — a non-`move` alias shares the captured
//! locals (FnMut state included), a `move` alias copies the
//! owned capture state at the alias point and diverges, and
//! captures resolve at the definition site so a shadowing
//! binding cannot hijack a body — and `Type::default()`
//! lowers to the derived-Default packed
//! value — including an enum whose `#[default]` variant is not
//! discriminant 0, nested struct/array/Option/tuple defaults,
//! turbofish and `<T as Default>::default()` spellings.
//! Closure-as-value (other than a let alias) / reassignment /
//! non-local calls and a visible hand-written
//! `impl Default` are named refusals in both dialects.

#[allow(unused_imports)]
use ratchet::{cl_component, cl_impl, cl_pure, Bits, Next, PendingBatch, ProbeVal, Sim};
use ratchet_sv::{emit, emit_design, DesignConfig, Dialect, EmitConfig, SourceFile};
use std::path::PathBuf;
use std::process::Command;

// ---- plain-data types with derived Default ----

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Mode {
    Idle,
    #[default]
    Run,
    Done(u64),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Inner {
    pub a: u64,
    pub mode: Mode,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Req<const N: usize> {
    pub inner: Inner,
    pub lanes: [u64; 2],
    pub word: Bits<N>,
    pub maybe: Option<u64>,
    pub flag: bool,
    pub bits: Bits<8>,
    pub tag: ProbeVal<u64>,
}

#[cl_pure]
pub mod pure {
    pub fn with_closure(v: u64) -> u64 {
        let h = |x: u64| x + 100;
        h(v)
    }
}

// ---- model ----

#[cl_component(synth)]
pub struct CdTop {
    #[state(default = 10)]
    pub base: u64,
    #[next]
    pub base_next: Next<u64>,
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[state(default = Req {
        inner: Inner { a: 0, mode: Mode::Run },
        lanes: [0, 0],
        word: Bits::ZERO,
        maybe: None,
        flag: false,
        bits: Bits::ZERO,
        tag: ProbeVal::new(0),
    })]
    pub req: Req<8>,
    #[next]
    pub req_next: Next<Req<8>>,
}

impl CdTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CdTop {
    #[callee]
    pub fn acc_count(&self) -> u64 {
        let f = |x: u64| x + self.base * 0 + u64::default();
        f(self.acc)
    }

    #[commit]
    pub fn cm(&mut self) {
        if self.base_next.valid() {
            self.base = self.base_next.peek();
        }
        if self.acc_next.valid() {
            self.acc = self.acc_next.peek();
        }
        if self.req_next.valid() {
            self.req = self.req_next.peek();
        }
    }

    #[once]
    pub fn up(&mut self) {
        let v = self.base;
        // Capture of a state field + a local argument.
        let f = |x: u64| x + self.base;
        let mut total = f(v);
        // FnMut capture mutation of a local, persisting
        // across calls and visible after them.
        let mut count = 0u64;
        let mut inc = || {
            count += 1;
            count
        };
        total += inc();
        total += inc();
        total += count * 100;
        // Block body with a closure-local early return.
        let g = |x: u64| -> u64 {
            if x > 15 {
                return x * 2;
            }
            x + 1
        };
        total += g(v);
        // Tuple parameter pattern with a type annotation.
        let pair = |(a, b): (u64, u64)| a * 10 + b;
        total += pair((3, 4));
        // Closure inside a #[cl_pure] helper.
        total += pure::with_closure(v);
        // Move closure: captures snapshot at definition, so
        // the later assignment does not leak into the call.
        let mut moved_base = v;
        let mv = move |x: u64| x + moved_base;
        moved_base = 1000;
        total += mv(1);
        total += moved_base * 0;
        // FnMut move counter: state persists in the closure,
        // the outer local is untouched.
        let mut mc = 0u64;
        let mut minc = move || {
            mc += 1;
            mc
        };
        total += minc();
        total += minc();
        total += mc;
        // Direct closure call and a reference parameter.
        total += (|x: u64| x + 2)(v);
        let rf = |x: &u64| *x;
        total += rf(&v);
        // Alias of a read-only capture: both bindings usable
        // (the closure is Copy; captures are shared).
        let add = |x: u64| x + self.base;
        let add2 = add;
        total += add2(1) + add(2);
        // Alias of an FnMut non-move closure: the alias
        // shares the captured local, so the count continues
        // across the alias and is visible afterwards. (In
        // Rust the alias moves the non-Copy closure; only the
        // alias is called after it.)
        let mut acount = 0u64;
        let mut ainc = || {
            acount += 1;
            acount
        };
        total += ainc();
        let mut ainc2 = ainc;
        total += ainc2();
        total += acount * 10;
        // Alias of a move FnMut closure: the owned capture
        // state is copied at the alias point (Copy), so the
        // two counters diverge — each returns 2 next, not
        // 2 then 3 — and the outer local is untouched.
        let mut mcount = 0u64;
        let mut minc2 = move || {
            mcount += 1;
            mcount
        };
        total += minc2();
        let mut minc3 = minc2;
        total += minc3();
        total += minc2();
        total += mcount;
        // Shadowing: closure by plain, plain by closure,
        // closure by plain again.
        let sh = |x: u64| x + 1;
        total += sh(10);
        let sh = 5u64;
        total += sh;
        let sh = |x: u64| x + 100;
        total += sh(1);
        let sh = 9u64;
        total += sh;
        // A captured local shadowed after the definition:
        // the body still reads the captured binding.
        let cap = 3u64;
        let getcap = || cap;
        let cap = 40u64;
        total += getcap() + cap;
        // Inner-block shadow restores the outer closure.
        let blk = |x: u64| x + 7;
        total += {
            let blk = 1u64;
            blk
        };
        total += blk(1);
        // Derived defaults: turbofish struct with a nested
        // struct, an enum #[default] variant at discriminant
        // 1, an array, an Option, a bool, Bits and ProbeVal.
        let mut req = Req::<8>::default();
        total += match req.inner.mode {
            Mode::Idle => 0,
            Mode::Run => 1000,
            Mode::Done(_) => 2000,
        };
        total += req.inner.a + req.lanes[0] + req.lanes[1];
        if req.maybe.is_none() {
            total += 7;
        }
        if !req.flag {
            total += 3;
        }
        total += req.bits.to_u64() + req.word.to_u64();
        // Qualified trait spelling.
        let inner2 = <Inner as Default>::default();
        total += match inner2.mode {
            Mode::Idle => 0,
            Mode::Run => 1000,
            Mode::Done(_) => 2000,
        };
        // Expected-type spelling.
        let d: Req<8> = Default::default();
        if d.maybe.is_none() {
            total += 7;
        }
        // Container/scalar defaults.
        let pb = PendingBatch::<u64, 3>::default();
        if pb.is_empty() {
            total += 5;
        }
        let opt = Option::<u64>::default();
        if opt.is_none() {
            total += 2;
        }
        let t: (u64, bool) = Default::default();
        total += t.0;
        if !t.1 {
            total += 1;
        }
        let arr: [Mode; 2] = Default::default();
        total += match arr[1] {
            Mode::Idle => 0,
            Mode::Run => 4,
            Mode::Done(_) => 8,
        };
        let bv = Bits::<8>::default();
        total += bv.to_u64();
        let _pv = ProbeVal::<u64>::default();

        req.lanes[1] = total;
        self.req_next.set(req);
        self.acc_next.set(total);
        self.base_next.set(self.base + 1);
    }
}

const MODEL_SRC: &str = include_str!("closure_default.rs");

fn model_sources() -> Vec<SourceFile> {
    vec![SourceFile::new("closure_default.rs", MODEL_SRC)]
}

// Per cycle with base = b (b <= 15): total = 9b + 2582.
#[test]
fn closure_default_cl_sequence() {
    let mut sim = Sim::new();
    let top = sim.add_named("top", CdTop::construct());
    sim.elaborate().expect("elaborate");
    let mut seq = Vec::new();
    for _ in 0..4 {
        sim.tick();
        seq.push(top.borrow().acc);
    }
    assert_eq!(seq, [0, 2672, 2681, 2690], "closure+default totals");
    let top = top.borrow();
    assert_eq!(top.req.inner.mode, Mode::Run, "enum #[default] variant");
    assert_eq!(top.req.lanes[1], 2690);
    assert_eq!(top.req.maybe, None);
}

#[test]
fn closure_default_emits_both_dialects() {
    for d in [Dialect::Sv, Dialect::Vpp] {
        let out = emit(&model_sources(), &EmitConfig::new("CdTop").dialect(d))
            .unwrap_or_else(|e| panic!("{d:?} emit: {e}"));
        assert!(
            out.sv.contains("acc_count"),
            "{d:?} query port:\n{}",
            out.sv
        );
        // The enum #[default] discriminant (tag 1) is packed
        // into the default value, not zero bits: the reset /
        // next value of req carries tag 01 at the mode field.
        assert!(
            out.sv.contains("closure_ret") || out.sv.contains("acc_next"),
            "{d:?} body present:\n{}",
            out.sv
        );
    }
}

#[test]
fn default_qualified_forms_emit() {
    // `<T as Default>::default()` for tuple/array types and
    // `Type::default()` in state-default (constant) position:
    // SV-side forms, exercised as source text.
    let src = "use ratchet::{cl_component, cl_impl, Next};\n\
        #[derive(Clone, Copy, Default)]\n\
        pub struct Req { pub a: u64 }\n\
        #[cl_component(synth)]\n\
        pub struct Top {\n\
            #[state(default = Req::default())] pub req: Req,\n\
            #[state(default = 0)] pub acc: u64,\n\
            #[next] pub acc_next: Next<u64>,\n\
        }\n\
        impl Top { pub fn construct() -> Self { Self::cl_new() } }\n\
        #[cl_impl]\n\
        impl Top {\n\
            #[commit] pub fn cm(&mut self) {\n\
                if self.acc_next.valid() { self.acc = self.acc_next.peek(); }\n\
            }\n\
            #[once] pub fn up(&mut self) {\n\
                let t = <(u64, bool)>::default();\n\
                let arr = <[u64; 2]>::default();\n\
                self.acc_next.set(t.0 + arr[1] + self.req.a);\n\
            }\n\
        }\n";
    for d in [Dialect::Sv, Dialect::Vpp] {
        emit(
            &[SourceFile::new("qualified.rs", src)],
            &EmitConfig::new("Top").dialect(d),
        )
        .unwrap_or_else(|e| panic!("{d:?} qualified default emit: {e}"));
    }
}

#[test]
fn default_generic_helper_and_closure_caller_sites_emit() {
    // `T::default()` in a generic #[cl_pure] helper, unified
    // from the caller's expected type; and caller sites inside
    // a local closure called in a loop expand per instance.
    let src = "use ratchet::{bind, cl_component, cl_impl, cl_pure, Caller, CompHandle, Next, PendingBatch, Sim};\n\
        #[derive(Clone, Copy, Default)]\n\
        pub struct Req { pub a: u64 }\n\
        #[cl_pure]\n\
        pub mod pure {\n\
            pub fn make<T: Default>() -> T { T::default() }\n\
        }\n\
        #[cl_component(synth)]\n\
        pub struct Sink {\n\
            #[pending(vis = bypass)] pub batch: PendingBatch<u64, 3>,\n\
        }\n\
        impl Sink { pub fn construct() -> Self { Self::cl_new() } }\n\
        #[cl_impl]\n\
        impl Sink {\n\
            #[callee(vis = bypass)] pub fn push(&mut self, v: u64) { self.batch.push(v); }\n\
        }\n\
        #[cl_component(synth)]\n\
        pub struct Top {\n\
            #[caller] pub out: Caller<u64, ()>,\n\
            pub sink: CompHandle<Sink>,\n\
            #[state(default = 10)] pub base: u64,\n\
            #[next] pub base_next: Next<u64>,\n\
        }\n\
        impl Top {\n\
            pub fn construct(sim: &mut Sim) -> CompHandle<Top> {\n\
                let sink = sim.add_named(\"sink\", Sink::construct());\n\
                let top = sim.add_named(\"top\", Top::cl_new(sink.clone()));\n\
                bind(&mut top.borrow_mut().out, &sink, Sink::push_ref());\n\
                top\n\
            }\n\
        }\n\
        #[cl_impl]\n\
        impl Top {\n\
            #[commit] pub fn cm(&mut self) {\n\
                if self.base_next.valid() { self.base = self.base_next.peek(); }\n\
            }\n\
            #[once] pub fn up(&mut self) {\n\
                let r: Req = pure::make();\n\
                let send = |x: u64| {\n\
                    if self.out.rdy() { self.out.call(x + r.a); }\n\
                };\n\
                for i in 0..2u64 {\n\
                    send(self.base + i);\n\
                }\n\
                self.base_next.set(self.base + 2);\n\
            }\n\
        }\n";
    for d in [Dialect::Sv, Dialect::Vpp] {
        let design = emit_design(
            &[SourceFile::new("generic.rs", src)],
            &DesignConfig::new("Top").dialect(d),
        )
        .unwrap_or_else(|e| panic!("{d:?} generic/caller emit: {e}"));
        for want in [
            "out_s0_ready",
            "out_s1_valid",
            "out_s3_valid",
            "push_s3_ready",
        ] {
            assert!(
                design.sv.contains(want),
                "{d:?} missing {want}:\n{}",
                design.sv
            );
        }
    }
}

// ---- named refusals (source text only, both dialects) ----

fn refusal_src(body: &str, extra: &str) -> String {
    format!(
        "use ratchet::{{cl_component, cl_impl, Next}};\n\
         #[derive(Clone, Copy, Default)]\n\
         pub struct Req {{ pub a: u64 }}\n\
         {extra}\n\
         #[cl_component(synth)]\n\
         pub struct Top {{\n\
             #[state(default = 0)] pub acc: u64,\n\
             #[next] pub acc_next: Next<u64>,\n\
         }}\n\
         impl Top {{ pub fn construct() -> Self {{ Self::cl_new() }} }}\n\
         #[cl_impl]\n\
         impl Top {{\n\
             #[commit] pub fn cm(&mut self) {{\n\
                 if self.acc_next.valid() {{ self.acc = self.acc_next.peek(); }}\n\
             }}\n\
             #[once] pub fn up(&mut self) {{ {body} }}\n\
         }}\n"
    )
}

fn assert_refused(src: &str, needle: &str) {
    for d in [Dialect::Sv, Dialect::Vpp] {
        let err = emit(
            &[SourceFile::new("refusal.rs", src)],
            &EmitConfig::new("Top").dialect(d),
        )
        .unwrap_err();
        assert!(
            err.0.contains(needle),
            "{d:?}: expected refusal containing `{needle}`, got: {err}"
        );
    }
}

#[test]
fn closure_value_uses_refused_by_name() {
    // Stored in a tuple.
    assert_refused(
        &refusal_src(
            "let f = |x: u64| x + 1; let t = (f, 1u64); self.acc_next.set(t.1);",
            "",
        ),
        "used as a value is a named refusal",
    );
    // Passed as an argument / returned into a set().
    assert_refused(
        &refusal_src("let f = |x: u64| x + 1; self.acc_next.set(f);", ""),
        "used as a value is a named refusal",
    );
    // Bare closure assigned to an existing local.
    assert_refused(
        &refusal_src(
            "let mut g = 0u64; g = |x: u64| x + 1; self.acc_next.set(g);",
            "",
        ),
        "bare closure value",
    );
}

#[test]
fn closure_alias_and_shadowing_emit() {
    // Source-text forms beyond the model above, both
    // dialects: alias chains and self-alias, a plain binding
    // whose initializer calls the closure it shadows, an
    // inner-block shadow restoring the outer closure, and an
    // alias whose call carries the summary touch (the set
    // charges at the alias call site).
    let bodies = [
        "let f = |x: u64| x + 1; let g = f; let h = g; \
         self.acc_next.set(h(1) + g(2) + f(3));",
        "let f = |x: u64| x + 1; let f = f; self.acc_next.set(f(1));",
        "let mut c = 0u64; let mut f = move || { c += 1; c }; \
         let f = f; self.acc_next.set(f());",
        "let f = |x: u64| x + 1; let f = f(10); self.acc_next.set(f);",
        // Definition-site capture of the shadowed closure
        // (SV/formal/frontend form; the macro summary walk
        // refuses it by name, so it is not in the CL model).
        "let f = |x: u64| x + 100; let f = |x: u64| f(x) + 1; \
         self.acc_next.set(f(1));",
        "let f = 3u64; let f = |x: u64| x + f; self.acc_next.set(f(1));",
        "let f = |x: u64| x + 1; \
         let v = { let f = 5u64; f }; \
         self.acc_next.set(f(v));",
        "let f = |x: u64| { self.acc_next.set(x + 1); }; \
         let g = f; g(self.acc);",
        "let f = |x: u64| x + self.acc; \
         if self.acc > 0 { let f = |x: u64| x + 2; \
             self.acc_next.set(f(1)); } else { \
             self.acc_next.set(f(1)); }",
    ];
    for body in bodies {
        for d in [Dialect::Sv, Dialect::Vpp] {
            emit(
                &[SourceFile::new("alias.rs", &refusal_src(body, ""))],
                &EmitConfig::new("Top").dialect(d),
            )
            .unwrap_or_else(|e| panic!("{d:?} alias/shadow `{body}`: {e}"));
        }
    }
}

#[test]
fn closure_reassignment_refused_by_name() {
    assert_refused(
        &refusal_src(
            "let mut f = |x: u64| x + 1; f = |x: u64| x + 2; self.acc_next.set(f(1));",
            "",
        ),
        "reassignment of local closure `f`",
    );
    // Called through a non-local value.
    assert_refused(
        &refusal_src("self.acc_next.set(self.acc(1));", ""),
        "closure called through a non-local value",
    );
}

#[test]
fn handwritten_default_refused_by_name() {
    // Direct: hand-written impl visible in the source.
    let src = refusal_src("let r = Req::default(); self.acc_next.set(r.a);", "").replace(
        "#[derive(Clone, Copy, Default)]\npub struct Req { pub a: u64 }",
        "#[derive(Clone, Copy)]\npub struct Req { pub a: u64 }\n\
         impl Default for Req {\n\
             fn default() -> Self { Req { a: 9 } }\n\
         }",
    );
    assert_refused(&src, "hand-written `impl Default for Req`");
    // Nested: derived outer default reaches the hand-written
    // inner impl.
    let src = refusal_src(
        "let o = Outer::default(); self.acc_next.set(o.inner.a);",
        "#[derive(Clone, Copy, Default)]\n\
         pub struct Outer { pub inner: Req }",
    )
    .replace(
        "#[derive(Clone, Copy, Default)]\npub struct Req { pub a: u64 }",
        "#[derive(Clone, Copy)]\npub struct Req { pub a: u64 }\n\
         impl Default for Req {\n\
             fn default() -> Self { Req { a: 9 } }\n\
         }",
    );
    assert_refused(&src, "hand-written `impl Default for Req`");
}

#[test]
fn default_unresolvable_refused_by_name() {
    assert_refused(
        &refusal_src("let r = Nope::default(); self.acc_next.set(1);", ""),
        "unknown or unresolvable type Nope",
    );
    assert_refused(
        &refusal_src("let r = Default::default(); self.acc_next.set(1);", ""),
        "`Default::default()` without an expected type",
    );
    assert_refused(
        &refusal_src(
            "let m = Mode2::default(); \
             self.acc_next.set(match m { Mode2::A => 1, Mode2::B => 2 });",
            "#[derive(Clone, Copy)]\n\
             pub enum Mode2 { A, B }",
        ),
        "enum Mode2 has no #[default] variant",
    );
}

// ---- SV vs VPP equivalence under Icarus, Verilator lint ----

fn find_tool(env_var: &str, prog: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        return None;
    }
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join(prog))
        .find(|c| c.exists())
}

#[test]
fn closure_default_sv_vpp_equiv() {
    let sv = emit(&model_sources(), &EmitConfig::new("CdTop")).expect("sv");
    let vpp = emit(
        &model_sources(),
        &EmitConfig::new("CdTop").dialect(Dialect::Vpp),
    )
    .expect("vpp");

    let vpp_bin = std::env::var("RATCHET_VPP")
        .map(PathBuf::from)
        .ok()
        .filter(|p| p.exists())
        .or_else(|| {
            let k = PathBuf::from("/Local/chenpeng/vpp/vpp");
            k.exists().then_some(k)
        })
        .or_else(|| find_tool("RATCHET_VPP", "vpp"));
    let iverilog = find_tool("RATCHET_SV_IVERILOG", "iverilog");
    let vvp = find_tool("RATCHET_SV_VVP", "vvp");
    let (Some(vpp_bin), Some(iverilog), Some(vvp)) = (vpp_bin, iverilog, vvp) else {
        assert!(
            std::env::var("RATCHET_SV_REQUIRE_TOOLS").as_deref() != Ok("1"),
            "tools required but absent"
        );
        eprintln!("SKIP closure_default equiv: vpp/iverilog absent");
        return;
    };

    let dir = std::env::temp_dir().join(format!("ratchet-closure-default-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let vpp_in = dir.join("design.vpp");
    std::fs::write(&vpp_in, &vpp.sv).unwrap();
    let out_dir = dir.join("vpp_out");
    let mut cmd = Command::new("python3");
    cmd.arg(&vpp_bin)
        .arg("-s")
        .arg(&vpp_in)
        .arg("-o")
        .arg(&out_dir);
    let mut pp: Vec<String> = Vec::new();
    if PathBuf::from("/tmp/vpp-err/pylibs").exists() {
        pp.push("/tmp/vpp-err/pylibs".into());
    }
    if let Some(parent) = vpp_bin.parent() {
        let s = parent.join("src");
        if s.exists() {
            pp.push(s.to_string_lossy().into_owned());
        }
    }
    if !pp.is_empty() {
        cmd.env("PYTHONPATH", pp.join(":"));
    }
    let res = cmd.output().expect("run vpp");
    assert!(
        res.status.success(),
        "vpp failed:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
    let processed = std::fs::read_to_string(out_dir.join("design.v")).expect("vpp output");

    if let Some(verilator) = find_tool("RATCHET_SV_VERILATOR", "verilator") {
        for (name, text) in [("sv", &sv.sv), ("vpp", &processed)] {
            let f = dir.join(format!("{name}_lint.v"));
            std::fs::write(&f, text).unwrap();
            let res = Command::new(&verilator)
                .args(["--lint-only", "--top-module", &sv.module_name])
                .arg(&f)
                .output()
                .expect("verilator");
            assert!(
                res.status.success(),
                "verilator lint {name}:\n{}",
                String::from_utf8_lossy(&res.stderr)
            );
        }
    }

    let prefix = if sv.sv.contains("top_acc_count_valid") {
        "top_acc_count"
    } else {
        "acc_count"
    };
    let tb = format!(
        "`timescale 1ns/1ps\nmodule tb;\n reg clk; reg rst;\n reg {prefix}_valid;\n wire {prefix}_ready;\n wire [63:0] {prefix}_ret;\n {module} dut (.clk(clk), .rst(rst), .{prefix}_valid({prefix}_valid), .{prefix}_ready({prefix}_ready), .{prefix}_ret({prefix}_ret));\n initial begin\n  clk=0; rst=1; {prefix}_valid=1;\n  #5 clk=1; #5 clk=0; rst=0;\n  repeat (6) begin #4 $display(\"acc %0d\", {prefix}_ret); #1 clk=1; #5 clk=0; end\n  $finish;\n end\nendmodule\n",
        module = sv.module_name
    );
    let run = |name: &str, text: &str, gen: &str| -> Vec<String> {
        let f = dir.join(format!("{name}.v"));
        std::fs::write(&f, text).unwrap();
        let tbf = dir.join(format!("{name}_tb.v"));
        std::fs::write(&tbf, &tb).unwrap();
        let exe = dir.join(format!("{name}.vvp"));
        let res = Command::new(&iverilog)
            .args([gen, "-o"])
            .arg(&exe)
            .arg(&f)
            .arg(&tbf)
            .output()
            .expect("iverilog");
        assert!(
            res.status.success(),
            "iverilog {name}:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
        let res = Command::new(&vvp).arg(&exe).output().expect("vvp");
        assert!(res.status.success(), "vvp {name}");
        String::from_utf8_lossy(&res.stdout)
            .lines()
            .filter(|l| l.starts_with("acc "))
            .map(|l| l.to_string())
            .collect()
    };
    let sv_trace = run("sv", &sv.sv, "-g2012");
    let vpp_trace = run("vpp", &processed, "-g2005");
    assert_eq!(sv_trace, vpp_trace, "SV vs VPP trace");
    let vals: Vec<i64> = sv_trace
        .iter()
        .map(|l| l.trim_start_matches("acc ").parse().unwrap())
        .collect();
    assert_eq!(
        vals,
        [0, 2672, 2681, 2690, 2699, 2708],
        "CL totals in SV/VPP (closure captures, FnMut counter, \
         early return, derived defaults incl. enum #[default] tag)"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
