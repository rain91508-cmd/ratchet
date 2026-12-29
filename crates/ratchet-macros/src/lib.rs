//! Proc-macro shell for Ratchet.
//!
//! All analysis and code generation live in `ratchet-derive` (pure
//! `syn` syntax-tree work, no proc-macro dependency) so a future
//! compiler driver can reuse it; see `compiler/README.md`. This crate
//! only converts between `proc_macro::TokenStream` and the derive
//! crate's item entry points.
//!
//! `#[cl_component]` on a struct, `#[cl_impl]` on an impl block,
//! `#[cl_pure]` on a module or impl block (spec §2). Attribute names
//! name the CL level, not the project.

use proc_macro::TokenStream;

fn run(
    item: TokenStream,
    expand: fn(proc_macro2::TokenStream) -> syn::Result<proc_macro2::TokenStream>,
) -> TokenStream {
    match expand(item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn cl_component(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_component_item(attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn cl_impl(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_impl_item(attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// API/impl split (spec §3): interface contract trait with
/// per-method summary bounds.
#[proc_macro_attribute]
pub fn cl_interface(_attr: TokenStream, item: TokenStream) -> TokenStream {
    run(item, ratchet_derive::expand_interface_item)
}

#[proc_macro_attribute]
pub fn cl_pure(_attr: TokenStream, item: TokenStream) -> TokenStream {
    run(item, ratchet_derive::expand_pure_item)
}

/// Derive waveform-trace flattening for a payload/state struct or
/// enum (spec §9.1): fields become leaf signals, enums a tag plus
/// per-variant payload sections. Without it, the type still traces
/// as one opaque raw-image signal.
#[proc_macro_derive(ClTrace)]
pub fn cl_trace_derive(item: TokenStream) -> TokenStream {
    run(item, ratchet_derive::expand_trace_derive_item)
}

/// Formal-layer attributes (hybrid path): census-validated at
/// macro time in ratchet-derive; read from source text by the
/// formal crate. Place above `#[cl_component]`.
#[proc_macro_attribute]
pub fn invariant(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_formal_attr_item("invariant", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn assert_prop(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_formal_attr_item("assert_prop", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn assume_prop(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_formal_attr_item("assume_prop", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn cover_prop(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_formal_attr_item("cover_prop", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// SVA-style assertion DSL (primary surface): near-verbatim SVA
/// statements lowering to the ratchet-formal property AST.
/// Canonical clock `@(posedge clk)`; leaf census declared with
/// `census(...);` and validated at macro time.
#[proc_macro]
pub fn sva(input: TokenStream) -> TokenStream {
    match ratchet_derive::expand_sva(input.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// Formal-layer contract attributes (C2): `#[requires(pred)]` /
/// `#[ensures(pred)]` on `#[callee]` methods. Inside
/// `#[cl_impl]` the derive expander census-validates and
/// strips them; the formal crate reads them from source
/// text. Outside `#[cl_impl]` they are inert pass-throughs
/// (validation happens in the derive expander / encoder).
#[proc_macro_attribute]
pub fn requires(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_contract_attr_item("requires", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_contract_attr_item("ensures", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// Tier 2 totality markers: `#[never_panics]` (no fault
/// under requires + invariant, discharged as a contract
/// verdict) and `#[total]` (never_panics plus a bounded-loop
/// census) on `#[callee]`/`#[once]`/`#[commit]` methods;
/// `#[total(variant = <expr>)]` instead carries a
/// per-iteration decrease + bounded-below termination
/// obligation for data-dependent loops (also allowed on a
/// pure/free helper, marking its loops only). Inside
/// `#[cl_impl]` the derive expander kind-validates and strips
/// them; the formal crate reads them from source text.
#[proc_macro_attribute]
pub fn never_panics(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_totality_attr_item("never_panics", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

#[proc_macro_attribute]
pub fn total(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_totality_attr_item("total", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// Tier 2 axiom contract: `#[axiom]` /
/// `#[axiom(name = "...")]` on a `#[callee]` method with
/// `#[ensures]` — the ensures is assumed without discharge,
/// opt-in only, and every verdict depending on it lists the
/// axiom name. Inside `#[cl_impl]` the derive expander
/// kind-validates and strips it; the formal crate reads it
/// from source text.
#[proc_macro_attribute]
pub fn axiom(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_totality_attr_item("axiom", attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// Spec reuse: `#[spec]` pure helper returning bool (Tier 1
/// predicate) or an integer value (Tier 2 value spec),
/// callable from contract/invariant/property predicates and
/// expanded at census time by the formal crate from source
/// text. Signature-validated here; emitted unchanged
/// otherwise.
#[proc_macro_attribute]
pub fn spec(_attr: TokenStream, item: TokenStream) -> TokenStream {
    run(item, ratchet_derive::expand_spec_item)
}

/// Tier 2 ghost update: `ghost!(self.<ghost-field> = <expr>)`
/// (also `+=`/`-=`/`*=`), the only model-code write to a
/// `#[ghost]` field. Expands to the plain assignment so the
/// simulator tracks the ghost value concretely; the derive
/// expander validates the form inside `#[cl_impl]` (pure RHS,
/// no schedule touches) and the formal encoder reads it from
/// source text as the ghost transition at that schedule
/// point. SV emission strips it.
#[proc_macro]
pub fn ghost(input: TokenStream) -> TokenStream {
    input
}

/// Stateful probe update: `probe!(self.<probe-state-field>
/// += <expr>)` (also `=`/`-=`/`*=`), the only design-code
/// write to a `#[probe(state, layer = "...", default = ..)]`
/// `ProbeState<T>` accumulator field. Expands to a
/// layer-gated hidden update (a disabled layer skips the
/// update without evaluating the RHS; a bare
/// `self.<field>` in the RHS spells the current accumulated
/// value). The derive expander validates the form inside
/// `#[cl_impl]` (target class, pure RHS, read ban, no
/// schedule touches); SV/formal emission strip it.
#[proc_macro]
pub fn probe(input: TokenStream) -> TokenStream {
    match ratchet_derive::expand_probe_macro(input.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// Per-loop invariant: `loop_invariant!(<bool pred>);` as a
/// leading statement of a loop body. Formal-only annotation:
/// expands to nothing for simulator/SV; the formal encoder
/// reads it from source text and emits entry + preservation
/// obligations (class `loop-invariant`), discharged
/// pair-required. Outside a loop body head it refuses by
/// name in the formal encoder.
#[proc_macro]
pub fn loop_invariant(_input: TokenStream) -> TokenStream {
    TokenStream::new()
}

/// Latency unit annotation: only meaningful inside
/// `#[cl_impl]` (the derive expander strips and transforms
/// it there). Outside, it is a named misuse — a latency
/// function is not a free function, action, or pure helper.
#[proc_macro_attribute]
pub fn latency(attr: TokenStream, item: TokenStream) -> TokenStream {
    match ratchet_derive::expand_latency_attr_item(attr.into(), item.into()) {
        Ok(ts) => ts.into(),
        Err(e) => e.to_compile_error().into(),
    }
}
