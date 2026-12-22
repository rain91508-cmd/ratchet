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
pub fn cl_impl(_attr: TokenStream, item: TokenStream) -> TokenStream {
    run(item, ratchet_derive::expand_impl_item)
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
