//! Ratchet derivation: syntactic summary derivation, body analysis, and
//! code generation for the CL modeling library.
//!
//! This crate is deliberately **not** a proc-macro crate. It is pure
//! analysis over `syn` syntax trees: given a component struct, an impl
//! block, or a `#[cl_pure]` module/impl, it derives action summaries
//! (spec §4), checks the call restriction and purity rules (§2), and
//! emits the registration/guard code the runtime elaborator consumes.
//!
//! The split exists for a future compiler integration (see
//! `compiler/README.md` in the workspace): a `rustc_private` driver or
//! rustc fork would depend on this crate directly, replacing syntactic
//! derivation with typed derivation while reusing the summary model,
//! the checks, and the code generation. `ratchet-macros` is only the
//! thin proc-macro shell that feeds token streams in and out.

use proc_macro2::TokenStream as TokenStream2;
use quote::{format_ident, quote, ToTokens};
use syn::parse::Parser as _;
use std::collections::HashMap;
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{
    Attribute, Error, Expr, Generics, Ident, ImplItem, ItemImpl, Lit, Token, Type, Visibility,
    WhereClause,
};

// ============================ shared helpers ============================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VisKind {
    Bypass,
    Pipe,
}

impl VisKind {
    fn tokens(&self) -> TokenStream2 {
        match self {
            VisKind::Bypass => quote!(::ratchet::Vis::Bypass),
            VisKind::Pipe => quote!(::ratchet::Vis::Pipe),
        }
    }
}

fn parse_vis_value(expr: &Expr) -> syn::Result<VisKind> {
    if let Expr::Path(p) = expr {
        if let Some(ident) = p.path.get_ident() {
            return match ident.to_string().as_str() {
                "bypass" => Ok(VisKind::Bypass),
                "pipe" => Ok(VisKind::Pipe),
                _ => Err(Error::new_spanned(expr, "vis must be `bypass` or `pipe`")),
            };
        }
    }
    Err(Error::new_spanned(expr, "vis must be `bypass` or `pipe`"))
}

/// Parse `key = expr, flag, ...` attribute arguments.
fn parse_attr_args(
    attr: &Attribute,
) -> syn::Result<Vec<(Ident, Option<Expr>)>> {
    if matches!(attr.meta, syn::Meta::Path(_)) {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    attr.parse_args_with(|input: ParseStream| {
        while !input.is_empty() {
            let key: Ident = input.parse()?;
            let value = if input.peek(Token![=]) {
                input.parse::<Token![=]>()?;
                // Parse an expression but stop at a top-level comma that
                // begins the next key. syn's Expr parser stops before a
                // comma it cannot consume; struct literals in guards are
                // not supported.
                let expr: Expr = input.parse()?;
                Some(expr)
            } else {
                None
            };
            out.push((key, value));
            if input.peek(Token![,]) {
                input.parse::<Token![,]>()?;
            }
        }
        Ok(())
    })?;
    Ok(out)
}

fn attr_ident(attr: &Attribute) -> Option<String> {
    // Last segment, so #[ratchet::pending] and #[pending] both work.
    attr.path().segments.last().map(|seg| seg.ident.to_string())
}

// ============================ summary derivation ============================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ElemKind {
    Whole,
    Index(usize),
    Family,
}

impl ElemKind {
    fn tokens(&self) -> TokenStream2 {
        match self {
            ElemKind::Whole => quote!(::ratchet::Elem::Whole),
            ElemKind::Index(i) => quote!(::ratchet::Elem::Index(#i)),
            ElemKind::Family => quote!(::ratchet::Elem::Family),
        }
    }
}

#[derive(Default)]
struct Derived {
    valid_tests: Vec<(String, ElemKind)>,
    peeks: Vec<(String, ElemKind)>,
    consumed_tests: Vec<(String, ElemKind)>,
    set_writes: Vec<(String, ElemKind)>,
    consume_writes: Vec<(String, ElemKind)>,
    payload_writes: Vec<(String, ElemKind)>,
    takes: Vec<(String, ElemKind)>,
    gets: Vec<(String, ElemKind)>,
    field_reads: Vec<String>,
    field_writes: Vec<String>,
    helper_mut: Vec<String>,
    helper_ref: Vec<String>,
    calls: Vec<(String, ElemKind, &'static str)>, // field, elem, form
    // Checked-helper calls naming a field (§2 single-field form):
    // (field, elem, summary-descriptor path). Generated summary code
    // invokes the descriptor to charge the helper's derived ops.
    helper_calls: Vec<(String, ElemKind, TokenStream2)>,
    consume_before_set: Vec<(String, ElemKind)>,
    // (field, elem, op, top_level, order) for dominance approximation
    op_seq: Vec<(String, ElemKind, &'static str, bool, usize)>,
    order: usize,
}

impl Derived {
    fn push_unique<T: PartialEq>(v: &mut Vec<T>, x: T) {
        if !v.contains(&x) {
            v.push(x);
        }
    }

    fn summary_tokens(&self) -> TokenStream2 {
        let mut parts: Vec<TokenStream2> = Vec::new();
        let slot_vec = |name: &str, v: &[(String, ElemKind)]| -> Vec<TokenStream2> {
            let field = format_ident!("{}", name);
            v.iter()
                .map(|(f, e)| {
                    let elem = e.tokens();
                    quote!(s.#field.push(::ratchet::SlotRef::new(#f, #elem));)
                })
                .collect()
        };
        parts.extend(slot_vec("valid_tests", &self.valid_tests));
        parts.extend(slot_vec("peeks", &self.peeks));
        parts.extend(slot_vec("consumed_tests", &self.consumed_tests));
        parts.extend(slot_vec("set_writes", &self.set_writes));
        parts.extend(slot_vec("consume_writes", &self.consume_writes));
        parts.extend(slot_vec("payload_writes", &self.payload_writes));
        parts.extend(slot_vec("takes", &self.takes));
        parts.extend(slot_vec("gets", &self.gets));
        parts.extend(slot_vec("consume_before_set", &self.consume_before_set));
        for (name, v) in [
            ("field_reads", &self.field_reads),
            ("field_writes", &self.field_writes),
            ("helper_mut", &self.helper_mut),
            ("helper_ref", &self.helper_ref),
        ] {
            let field = format_ident!("{}", name);
            for f in v {
                parts.push(quote!(s.#field.push(#f.to_string());));
            }
        }
        for (f, e, desc) in &self.helper_calls {
            let elem = e.tokens();
            parts.push(quote!(#desc(&mut s, #f, #elem);));
        }
        for (f, e, form) in &self.calls {
            let elem = e.tokens();
            let form_ident = format_ident!("{}", form);
            parts.push(quote!(
                s.calls.push(::ratchet::CallSite {
                    caller_field: #f.to_string(),
                    elem: #elem,
                    form: ::ratchet::CallForm::#form_ident,
                });
            ));
        }
        quote!({
            let mut s = ::ratchet::Summary::new();
            #(#parts)*
            s
        })
    }

    fn has_slot_ops(&self) -> bool {
        !self.valid_tests.is_empty()
            || !self.peeks.is_empty()
            || !self.consumed_tests.is_empty()
            || !self.set_writes.is_empty()
            || !self.consume_writes.is_empty()
            || !self.payload_writes.is_empty()
            || !self.takes.is_empty()
            || !self.calls.is_empty()
            || !self.helper_calls.is_empty()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MethodKind {
    Callee,
    Once,
    Commit,
    Pure,
}

struct Deriver {
    d: Derived,
    family_param: Option<String>,
    method_kinds: HashMap<String, MethodKind>,
    errors: Vec<Error>,
}

/// Path segments of a call target, if it is a path.
fn call_path_segs(func: &Expr) -> Option<Vec<String>> {
    match func {
        Expr::Path(p) => Some(
            p.path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect(),
        ),
        Expr::Paren(p) => call_path_segs(&p.expr),
        Expr::Group(g) => call_path_segs(&g.expr),
        _ => None,
    }
}

/// Is this call target spelled as a checked-helper path — a `pure`
/// segment before the final one (`pure::foo`, `crate::pure::foo`,
/// `pure::Msg::decode`)?
fn is_pure_path(func: &Expr) -> bool {
    match call_path_segs(func) {
        Some(segs) => segs.len() >= 2 && segs[..segs.len() - 1].iter().any(|s| s == "pure"),
        None => false,
    }
}

/// Summary-descriptor path for a checked-helper call: the call path
/// with the final segment prefixed `__cl_summary_` (`pure::foo` →
/// `pure::__cl_summary_foo`, `pure::Msg::decode` →
/// `pure::Msg::__cl_summary_decode`). `#[cl_pure]` emits that function
/// beside every checked helper, so a call into an unannotated
/// `mod pure` fails to compile at summary generation — the residual
/// circumvention hole does not extend to the `&mut` form.
fn descriptor_path(func: &Expr) -> Option<TokenStream2> {
    let path = match func {
        Expr::Path(p) => &p.path,
        Expr::Paren(p) => return descriptor_path(&p.expr),
        Expr::Group(g) => return descriptor_path(&g.expr),
        _ => return None,
    };
    let mut path = path.clone();
    let last = path.segments.last_mut()?;
    last.ident = format_ident!("__cl_summary_{}", last.ident);
    // A turbofish on the helper itself does not transfer to the
    // (non-generic) descriptor.
    last.arguments = syn::PathArguments::None;
    Some(path.to_token_stream())
}

/// Purity path-shape check (§2, ruled 2026-12-21; audit fix A(a)): a
/// free-function or associated-function call inside a CL body must be
/// spelled with a `pure` path segment (`pure::foo(...)`,
/// `pure::Msg::decode(...)` — the helper lives in a `#[cl_pure]`
/// module, or its impl is `#[cl_pure]`-checked and re-exported through
/// one), or be a `self.` method (handled as a method call, not here).
/// Language value constructors `Some`/`Ok`/`Err` are exempt. Anything
/// else — a bare free function, a bare `Msg::decode(...)`, `std::...`,
/// a closure variable — is rejected: the helper must be macro-visible,
/// and the path shape is what makes that a syntactic question. (Before
/// A(a), a capitalized type path was exempt, which made
/// `Msg::helper(&mut self.val_next)` a legal spelling with an
/// unchecked body and an underived summary.)
fn check_call_target(func: &Expr) -> Option<Error> {
    let err = |msg: String| Some(Error::new_spanned(func, msg));
    match call_path_segs(func) {
        Some(segs) => {
            if segs.len() >= 2 && segs[..segs.len() - 1].iter().any(|s| s == "pure") {
                return None;
            }
            if segs.len() == 1 && matches!(segs[0].as_str(), "Some" | "Ok" | "Err") {
                return None; // language value constructors
            }
            err(format!(
                "purity (§2): call `{}` in a CL body must be spelled \
                 `pure::foo(...)` or `pure::Msg::decode(...)` (helper in a \
                 #[cl_pure] module, or from a #[cl_pure]-checked impl), or be a \
                 `self.` method; unannotated helpers are not macro-visible and \
                 are rejected",
                segs.join("::")
            ))
        }
        None => err(
            "purity (§2): call target in a CL body is not a path; closures and \
             function values can capture state invisibly — call `pure::foo(...)` \
             or a `self.` method instead"
                .to_string(),
        ),
    }
}

impl Deriver {
    fn elem_of_index(&self, expr: &Expr) -> ElemKind {
        match expr {
            Expr::Path(p) => {
                if let Some(ident) = p.path.get_ident() {
                    if Some(ident.to_string()) == self.family_param {
                        return ElemKind::Family;
                    }
                }
                ElemKind::Whole
            }
            Expr::Lit(lit) => {
                if let Lit::Int(i) = &lit.lit {
                    if let Ok(v) = i.base10_parse::<usize>() {
                        return ElemKind::Index(v);
                    }
                }
                ElemKind::Whole
            }
            _ => ElemKind::Whole,
        }
    }

    /// If expr is `self.field` or `self.field[idx]`, return (field, elem).
    fn self_field(&self, expr: &Expr) -> Option<(String, ElemKind)> {
        match expr {
            Expr::Field(f) => {
                if is_self(&f.base) {
                    if let syn::Member::Named(ident) = &f.member {
                        return Some((ident.to_string(), ElemKind::Whole));
                    }
                }
                None
            }
            Expr::Index(idx) => {
                if let Some((field, _)) = self.self_field(&idx.expr) {
                    return Some((field, self.elem_of_index(&idx.index)));
                }
                None
            }
            Expr::Paren(p) => self.self_field(&p.expr),
            Expr::Group(g) => self.self_field(&g.expr),
            _ => None,
        }
    }

    fn record_op(&mut self, field: &str, elem: ElemKind, op: &'static str, top: bool) {
        self.d.order += 1;
        let order = self.d.order;
        self.d
            .op_seq
            .push((field.to_string(), elem, op, top, order));
    }

    fn walk_block(&mut self, block: &syn::Block, top: bool) {
        for stmt in &block.stmts {
            self.walk_stmt(stmt, top);
        }
    }

    fn walk_stmt(&mut self, stmt: &syn::Stmt, top: bool) {
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    self.walk_expr(&init.expr, top);
                    if let Some((_, diverge)) = &init.diverge {
                        self.walk_expr(diverge, false);
                    }
                }
            }
            syn::Stmt::Expr(expr, _) => self.walk_expr(expr, top),
            syn::Stmt::Macro(m) => self.walk_macro_tokens(&m.mac.tokens),
            syn::Stmt::Item(_) => {}
        }
    }

    fn walk_macro_tokens(&mut self, tokens: &TokenStream2) {
        // Best effort: parse macro arguments as comma-separated
        // expressions (covers assert!(...), debug_assert!(...)).
        let parser = Punctuated::<Expr, Token![,]>::parse_terminated;
        if let Ok(exprs) = parser.parse2(tokens.clone()) {
            for e in &exprs {
                self.walk_expr(e, false);
            }
        }
    }

    fn walk_expr(&mut self, expr: &Expr, top: bool) {
        match expr {
            Expr::MethodCall(mc) => {
                let op = mc.method.to_string();
                if is_self(&mc.receiver) {
                    match self.method_kinds.get(&op) {
                        Some(MethodKind::Callee)
                        | Some(MethodKind::Once)
                        | Some(MethodKind::Commit) => {
                            self.errors.push(Error::new_spanned(
                                expr,
                                format!(
                                    "call restriction (§2): calling own #[callee]/#[once]/#[commit] method `{op}` from a CL body is not allowed; only caller interfaces and pure functions may be called"
                                ),
                            ));
                        }
                        _ => {}
                    }
                    for arg in &mc.args {
                        self.walk_expr(arg, false);
                    }
                    return;
                }
                if let Some((field, elem)) = self.self_field(&mc.receiver) {
                    match op.as_str() {
                        "set" => {
                            Derived::push_unique(&mut self.d.set_writes, (field.clone(), elem));
                            self.record_op(&field, elem, "set", top);
                        }
                        "consume" => {
                            Derived::push_unique(
                                &mut self.d.consume_writes,
                                (field.clone(), elem),
                            );
                            self.record_op(&field, elem, "consume", top);
                        }
                        "try_consume" => {
                            Derived::push_unique(
                                &mut self.d.consume_writes,
                                (field.clone(), elem),
                            );
                            self.record_op(&field, elem, "try_consume", top);
                        }
                        "peek" => {
                            Derived::push_unique(&mut self.d.peeks, (field, elem));
                        }
                        "valid" => {
                            Derived::push_unique(&mut self.d.valid_tests, (field, elem));
                        }
                        "consumed" => {
                            Derived::push_unique(&mut self.d.consumed_tests, (field, elem));
                        }
                        "peek_mut" => {
                            Derived::push_unique(&mut self.d.payload_writes, (field, elem));
                        }
                        "take" => {
                            Derived::push_unique(&mut self.d.takes, (field, elem));
                        }
                        "get" => {
                            Derived::push_unique(&mut self.d.gets, (field, elem));
                        }
                        "call" | "try_call" | "rdy" => {
                            let form = match op.as_str() {
                                "call" => "Call",
                                "try_call" => "TryCall",
                                _ => "Rdy",
                            };
                            let entry = (field, elem, form);
                            if !self.d.calls.contains(&entry) {
                                self.d.calls.push(entry);
                            }
                        }
                        _ => {
                            Derived::push_unique(&mut self.d.field_reads, field);
                        }
                    }
                    // Index expression inside receiver may itself read fields.
                    if let Expr::Index(idx) = &*mc.receiver {
                        self.walk_expr(&idx.index, false);
                    }
                    for arg in &mc.args {
                        self.walk_expr(arg, false);
                    }
                    return;
                }
                self.walk_expr(&mc.receiver, false);
                for arg in &mc.args {
                    self.walk_expr(arg, false);
                }
            }
            Expr::Field(f) => {
                if let Some((field, _)) = self.self_field(expr) {
                    Derived::push_unique(&mut self.d.field_reads, field);
                } else {
                    self.walk_expr(&f.base, false);
                }
            }
            Expr::Index(idx) => {
                if let Some((field, _)) = self.self_field(expr) {
                    Derived::push_unique(&mut self.d.field_reads, field);
                } else {
                    self.walk_expr(&idx.expr, false);
                }
                self.walk_expr(&idx.index, false);
            }
            Expr::Assign(a) => {
                if let Some((field, _)) = self.self_field(&a.left) {
                    Derived::push_unique(&mut self.d.field_writes, field);
                    if let Expr::Index(idx) = &*a.left {
                        self.walk_expr(&idx.index, false);
                    }
                } else {
                    self.walk_expr(&a.left, false);
                }
                self.walk_expr(&a.right, false);
            }
            Expr::Binary(b) => {
                let is_assign = matches!(
                    b.op,
                    syn::BinOp::AddAssign(_)
                        | syn::BinOp::SubAssign(_)
                        | syn::BinOp::MulAssign(_)
                        | syn::BinOp::DivAssign(_)
                        | syn::BinOp::RemAssign(_)
                        | syn::BinOp::BitXorAssign(_)
                        | syn::BinOp::BitAndAssign(_)
                        | syn::BinOp::BitOrAssign(_)
                        | syn::BinOp::ShlAssign(_)
                        | syn::BinOp::ShrAssign(_)
                );
                if is_assign {
                    if let Some((field, _)) = self.self_field(&b.left) {
                        Derived::push_unique(&mut self.d.field_reads, field.clone());
                        Derived::push_unique(&mut self.d.field_writes, field);
                    } else {
                        self.walk_expr(&b.left, false);
                    }
                    self.walk_expr(&b.right, false);
                } else {
                    self.walk_expr(&b.left, false);
                    self.walk_expr(&b.right, false);
                }
            }
            Expr::Reference(r) => {
                if let Some((field, _)) = self.self_field(&r.expr) {
                    if r.mutability.is_some() {
                        // §2 single-field form: `&mut self.field` is
                        // legal only as a direct argument to a checked
                        // `pure::` helper call (handled in Expr::Call,
                        // which never walks the argument here). Any
                        // other spelling — a local binding, a `self.`
                        // method argument — hides the effect from the
                        // derived summary.
                        self.errors.push(Error::new_spanned(
                            expr,
                            format!(
                                "purity (§2): `&mut self.{field}` is only allowed as a \
                                 direct argument to a checked helper call, spelled \
                                 `pure::f(&mut self.{field}, ...)` (single-field form)"
                            ),
                        ));
                        Derived::push_unique(&mut self.d.helper_mut, field);
                    } else {
                        Derived::push_unique(&mut self.d.helper_ref, field);
                    }
                } else {
                    self.walk_expr(&r.expr, false);
                }
            }
            Expr::Call(c) => {
                if let Some(e) = check_call_target(&c.func) {
                    self.errors.push(e);
                }
                let pure_call = is_pure_path(&c.func);
                for arg in &c.args {
                    // `pure::f(&mut self.field, ...)`: record the
                    // checked-helper call; the descriptor charges the
                    // helper's derived ops to this action for the
                    // named field (§2, audit fix A(a)).
                    let mut_field = match arg {
                        Expr::Reference(r) if r.mutability.is_some() => {
                            self.self_field(&r.expr)
                        }
                        _ => None,
                    };
                    match (pure_call, mut_field) {
                        (true, Some((field, elem))) => {
                            if let Some(desc) = descriptor_path(&c.func) {
                                self.d.helper_calls.push((field, elem, desc));
                            }
                            if let Expr::Reference(r) = arg {
                                if let Expr::Index(idx) = &*r.expr {
                                    self.walk_expr(&idx.index, false);
                                }
                            }
                        }
                        _ => self.walk_expr(arg, false),
                    }
                }
            }
            Expr::If(i) => {
                self.walk_expr(&i.cond, false);
                self.walk_block(&i.then_branch, false);
                if let Some((_, else_branch)) = &i.else_branch {
                    self.walk_expr(else_branch, false);
                }
            }
            Expr::Match(m) => {
                self.walk_expr(&m.expr, false);
                for arm in &m.arms {
                    if let Some((_, guard)) = &arm.guard {
                        self.walk_expr(guard, false);
                    }
                    self.walk_expr(&arm.body, false);
                }
            }
            Expr::ForLoop(f) => {
                self.walk_expr(&f.expr, false);
                self.walk_block(&f.body, false);
            }
            Expr::While(w) => {
                self.walk_expr(&w.cond, false);
                self.walk_block(&w.body, false);
            }
            Expr::Loop(l) => self.walk_block(&l.body, false),
            Expr::Block(b) => self.walk_block(&b.block, false),
            Expr::Unsafe(u) => {
                self.errors.push(Error::new_spanned(
                    expr,
                    "unsafe in a CL body forfeits summary derivation (§4) and is rejected",
                ));
                self.walk_block(&u.block, false);
            }
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    self.walk_expr(e, false);
                }
            }
            Expr::Break(b) => {
                if let Some(e) = &b.expr {
                    self.walk_expr(e, false);
                }
            }
            Expr::Let(l) => self.walk_expr(&l.expr, false),
            Expr::Tuple(t) => {
                for e in &t.elems {
                    self.walk_expr(e, false);
                }
            }
            Expr::Array(a) => {
                for e in &a.elems {
                    self.walk_expr(e, false);
                }
            }
            Expr::Repeat(r) => {
                self.walk_expr(&r.expr, false);
                self.walk_expr(&r.len, false);
            }
            Expr::Struct(s) => {
                for f in &s.fields {
                    self.walk_expr(&f.expr, false);
                }
                if let Some(rest) = &s.rest {
                    self.walk_expr(rest, false);
                }
            }
            Expr::Cast(c) => self.walk_expr(&c.expr, false),
            Expr::Paren(p) => self.walk_expr(&p.expr, top),
            Expr::Group(g) => self.walk_expr(&g.expr, top),
            Expr::Unary(u) => self.walk_expr(&u.expr, false),
            Expr::Try(t) => self.walk_expr(&t.expr, false),
            Expr::Await(a) => self.walk_expr(&a.base, false),
            Expr::Closure(c) => self.walk_expr(&c.body, false),
            Expr::Range(r) => {
                if let Some(e) = &r.start {
                    self.walk_expr(e, false);
                }
                if let Some(e) = &r.end {
                    self.walk_expr(e, false);
                }
            }
            Expr::Macro(m) => self.walk_macro_tokens(&m.mac.tokens),
            _ => {}
        }
    }

    /// Consume-before-set (§3): a slot is excluded from derived rdy if a
    /// `try_consume()` of it dominates every set (approximated: top-level
    /// statement before the set), or a dominating `consume()` plus a
    /// guard that syntactically tests the slot's validity.
    fn finalize(&mut self, guard: Option<&Derived>) {
        let sets: Vec<(String, ElemKind, usize)> = self
            .d
            .op_seq
            .iter()
            .filter(|(_, _, op, _, _)| *op == "set")
            .map(|(f, e, _, _, o)| (f.clone(), *e, *o))
            .collect();
        for (field, elem, set_order) in sets {
            let freed = self.d.op_seq.iter().any(|(f, e, op, top, o)| {
                f == &field
                    && *e == elem
                    && *top
                    && *o < set_order
                    && (*op == "try_consume"
                        || (*op == "consume"
                            && guard
                                .map(|g| {
                                    g.valid_tests
                                        .iter()
                                        .any(|(gf, ge)| gf == &field && *ge == elem)
                                })
                                .unwrap_or(false)))
            });
            if freed {
                Derived::push_unique(&mut self.d.consume_before_set, (field, elem));
            }
        }
    }
}

fn is_self(expr: &Expr) -> bool {
    match expr {
        Expr::Path(p) => p.path.is_ident("self"),
        Expr::Paren(p) => is_self(&p.expr),
        Expr::Group(g) => is_self(&g.expr),
        _ => false,
    }
}

// ============================ #[cl_component] ============================

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldClassKind {
    State,
    Pending,
    Next,
    Caller,
    Plain,
}

struct CompField {
    attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    ty: Type,
    class: FieldClassKind,
    field_vis: Option<VisKind>,
    default: Option<Expr>,
    uninit: bool,
}

pub struct CompStruct {
    attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    generics: Generics,
    fields: Vec<CompField>,
}

impl Parse for CompStruct {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis: Visibility = input.parse()?;
        input.parse::<Token![struct]>()?;
        let name: Ident = input.parse()?;
        let generics: Generics = input.parse()?;
        let where_clause: Option<WhereClause> = input.parse()?;
        let mut generics = generics;
        generics.where_clause = where_clause;
        let content;
        syn::braced!(content in input);
        let mut fields = Vec::new();
        while !content.is_empty() {
            let f_attrs = content.call(Attribute::parse_outer)?;
            let f_vis: Visibility = content.parse()?;
            let f_name: Ident = content.parse()?;
            content.parse::<Token![:]>()?;
            let ty: Type = content.parse()?;
            let (default, uninit) = if content.peek(Token![=]) {
                content.parse::<Token![=]>()?;
                let expr: Expr = content.parse()?;
                if let Expr::Path(p) = &expr {
                    if p.path.is_ident("uninit") {
                        (None, true)
                    } else {
                        (Some(expr), false)
                    }
                } else {
                    (Some(expr), false)
                }
            } else {
                (None, false)
            };
            if content.peek(Token![,]) {
                content.parse::<Token![,]>()?;
            }
            // Field class from attributes. State defaults are written
            // #[state(default = expr)] / #[state(uninit)]: rustc
            // feature-gates `field: Ty = expr` before attribute
            // expansion, so the spec's surface form cannot reach a
            // proc macro on stable Rust.
            let mut class = FieldClassKind::Plain;
            let mut field_vis = None;
            let mut kept_attrs = Vec::new();
            let mut default = default;
            let mut uninit = uninit;
            for attr in f_attrs {
                match attr_ident(&attr).as_deref() {
                    Some("state") => {
                        class = FieldClassKind::State;
                        for (key, value) in parse_attr_args(&attr)? {
                            match key.to_string().as_str() {
                                "default" => {
                                    default = Some(value.ok_or_else(|| {
                                        Error::new_spanned(
                                            &key,
                                            "default requires an expression",
                                        )
                                    })?);
                                }
                                "uninit" => uninit = true,
                                other => {
                                    return Err(Error::new_spanned(
                                        &key,
                                        format!(
                                            "unknown #[state] argument `{other}` (expected default = expr or uninit)"
                                        ),
                                    ));
                                }
                            }
                        }
                    }
                    Some("next") => class = FieldClassKind::Next,
                    Some("caller") => class = FieldClassKind::Caller,
                    Some("pending") => {
                        class = FieldClassKind::Pending;
                        for (key, value) in parse_attr_args(&attr)? {
                            if key == "vis" {
                                let v = value.ok_or_else(|| {
                                    Error::new_spanned(&key, "vis requires a value")
                                })?;
                                field_vis = Some(parse_vis_value(&v)?);
                            } else {
                                return Err(Error::new_spanned(
                                    &key,
                                    "unknown #[pending] argument (expected vis = bypass|pipe)",
                                ));
                            }
                        }
                    }
                    _ => kept_attrs.push(attr),
                }
            }
            fields.push(CompField {
                attrs: kept_attrs,
                vis: f_vis,
                name: f_name,
                ty,
                class,
                field_vis,
                default,
                uninit,
            });
        }
        Ok(CompStruct { attrs, vis, name, generics, fields })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ShapeKind {
    Single,
    Array,
    Vec,
}

fn shape_of(ty: &Type) -> ShapeKind {
    match ty {
        Type::Array(_) => ShapeKind::Array,
        Type::Path(p) => {
            if let Some(seg) = p.path.segments.last() {
                if seg.ident == "Vec" {
                    return ShapeKind::Vec;
                }
            }
            ShapeKind::Single
        }
        _ => ShapeKind::Single,
    }
}

fn type_contains(ty: &Type, needle: &str) -> bool {
    ty.to_token_stream().to_string().contains(needle)
}

/// Interior-mutability / shared-ownership types banned from classified
/// field payloads and pure-helper signatures/locals (§2 purity ruling):
/// payload and state types are plain data, so a helper receiving values
/// has no mutation channel.
const BANNED_TYPES: &[&str] = &[
    "RefCell",
    "Cell",
    "UnsafeCell",
    "OnceCell",
    "Rc",
    "Arc",
    "Weak",
    "Mutex",
    "RwLock",
    "OnceLock",
    "LazyLock",
    "Condvar",
    "Barrier",
];

fn banned_type_in(tokens: &TokenStream2) -> Option<String> {
    fn scan(ts: &TokenStream2) -> Option<String> {
        for tt in ts.clone() {
            match tt {
                proc_macro2::TokenTree::Ident(id) => {
                    let s = id.to_string();
                    if BANNED_TYPES.contains(&s.as_str()) || s.starts_with("Atomic") {
                        return Some(s);
                    }
                }
                proc_macro2::TokenTree::Group(g) => {
                    if let Some(b) = scan(&g.stream()) {
                        return Some(b);
                    }
                }
                _ => {}
            }
        }
        None
    }
    scan(tokens)
}

/// Normalized type text for shape comparison (whitespace-insensitive).
fn type_key(ty: &Type) -> String {
    ty.to_token_stream()
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect()
}

/// If `ty` is `Next<U>` (any path ending in `Next`), return U.
fn next_inner(ty: &Type) -> Option<Type> {
    if let Type::Path(p) = ty {
        if let Some(seg) = p.path.segments.last() {
            if seg.ident == "Next" {
                if let syn::PathArguments::AngleBracketed(args) = &seg.arguments {
                    for a in &args.args {
                        if let syn::GenericArgument::Type(t) = a {
                            return Some(t.clone());
                        }
                    }
                }
            }
        }
    }
    None
}


pub fn expand_component(comp: &CompStruct) -> syn::Result<TokenStream2> {
    let name = &comp.name;
    let vis = &comp.vis;
    let attrs = &comp.attrs;
    let (impl_generics, ty_generics, where_clause) = comp.generics.split_for_impl();

    // Next pairing (§1, ruled 2026-12-21): `x_next` pairs with state
    // field `x` by name AND shape — `Next<T>` with `T`, including array
    // state (`Next<[i64; 8]>` with `[i64; 8]`), and `[Next<T>; N]` with
    // `[T; N]`. An `x_next` whose `x` exists with a mismatched shape is
    // a compile error, never a silent non-pairing; no `x` at all is a
    // standalone next field.
    let mut next_pair: HashMap<String, String> = HashMap::new();
    for f in &comp.fields {
        if f.class != FieldClassKind::Next {
            continue;
        }
        let fname = f.name.to_string();
        let Some(base) = fname.strip_suffix("_next").map(|b| b.to_string()) else {
            continue;
        };
        let Some(g) = comp.fields.iter().find(|g| g.name == base.as_str()) else {
            continue; // standalone next field
        };
        let shapes_match = g.class == FieldClassKind::State
            && match (next_inner(&f.ty), &f.ty, &g.ty) {
                (Some(inner), _, gty) => type_key(&inner) == type_key(gty),
                (None, Type::Array(fa), Type::Array(ga)) => {
                    fa.len.to_token_stream().to_string()
                        == ga.len.to_token_stream().to_string()
                        && next_inner(&fa.elem)
                            .map(|inner| type_key(&inner) == type_key(&ga.elem))
                            .unwrap_or(false)
                }
                _ => false,
            };
        if !shapes_match {
            let fty = f.ty.to_token_stream().to_string();
            let gty = g.ty.to_token_stream().to_string();
            return Err(Error::new_spanned(
                &f.name,
                format!(
                    "#[next] field `{fname}: {fty}` does not pair with field `{base}: {gty}`: \
                     pairing is by name and shape (Next<T> with #[state] T, including \
                     Next<[T; N]> with [T; N]) and a mismatched pair is an error, never a \
                     silent non-pairing (§1). Fix the shape, or rename `{fname}` so it \
                     is a standalone next field"
                ),
            ));
        }
        next_pair.insert(fname, base);
    }

    // Interior-mutability ban on classified payloads (§2).
    for f in &comp.fields {
        if matches!(
            f.class,
            FieldClassKind::State | FieldClassKind::Pending | FieldClassKind::Next
        ) {
            if let Some(b) = banned_type_in(&f.ty.to_token_stream()) {
                return Err(Error::new_spanned(
                    &f.name,
                    format!(
                        "interior-mutability type `{b}` in classified field `{}`: \
                         state/pending/next payloads are plain data (§2 purity ruling)",
                        f.name
                    ),
                ));
            }
        }
    }

    // Validate defaults.
    for f in &comp.fields {
        match f.class {
            FieldClassKind::State => {
                if f.default.is_none() && !f.uninit {
                    return Err(Error::new_spanned(
                        &f.name,
                        "#[state] field requires a default value or `= uninit` (§1: the default is the reset value)",
                    ));
                }
                if f.uninit && !type_contains(&f.ty, "Poison") {
                    return Err(Error::new_spanned(
                        &f.name,
                        "`= uninit` state must have type Poison<T> (or [Poison<T>; N]) so reads before write fault as poison (§1)",
                    ));
                }
            }
            _ => {
                if f.default.is_some() || f.uninit {
                    return Err(Error::new_spanned(
                        &f.name,
                        "only #[state] fields carry defaults (§1)",
                    ));
                }
            }
        }
    }

    let field_defs: Vec<TokenStream2> = comp
        .fields
        .iter()
        .map(|f| {
            let f_attrs = &f.attrs;
            let f_vis = &f.vis;
            let f_name = &f.name;
            let f_ty = &f.ty;
            quote!(#(#f_attrs)* #f_vis #f_name: #f_ty)
        })
        .collect();

    let plain_fields: Vec<&CompField> = comp
        .fields
        .iter()
        .filter(|f| f.class == FieldClassKind::Plain)
        .collect();
    let plain_params: Vec<TokenStream2> = plain_fields
        .iter()
        .map(|f| {
            let n = &f.name;
            let t = &f.ty;
            quote!(#n: #t)
        })
        .collect();

    let init_expr = |f: &CompField| -> TokenStream2 {
        let shape = shape_of(&f.ty);
        match f.class {
            FieldClassKind::State => {
                if f.uninit {
                    match shape {
                        ShapeKind::Single => quote!(::ratchet::Poison::uninit()),
                        ShapeKind::Array => {
                            quote!(::std::array::from_fn(|_| ::ratchet::Poison::uninit()))
                        }
                        ShapeKind::Vec => quote!(::std::vec::Vec::new()),
                    }
                } else {
                    let d = f.default.as_ref().unwrap();
                    quote!(#d)
                }
            }
            FieldClassKind::Pending => match shape {
                ShapeKind::Single => quote!(::ratchet::Pending::new()),
                ShapeKind::Array => quote!(::std::array::from_fn(|_| ::ratchet::Pending::new())),
                ShapeKind::Vec => quote!(::std::vec::Vec::new()),
            },
            FieldClassKind::Next => match shape {
                ShapeKind::Single => quote!(::ratchet::Next::new()),
                ShapeKind::Array => quote!(::std::array::from_fn(|_| ::ratchet::Next::new())),
                ShapeKind::Vec => quote!(::std::vec::Vec::new()),
            },
            FieldClassKind::Caller => match shape {
                ShapeKind::Single => quote!(::ratchet::Caller::unbound()),
                ShapeKind::Array => quote!(::std::array::from_fn(|_| ::ratchet::Caller::unbound())),
                ShapeKind::Vec => quote!(::std::vec::Vec::new()),
            },
            FieldClassKind::Plain => {
                let n = &f.name;
                quote!(#n)
            }
        }
    };
    let inits: Vec<TokenStream2> = comp
        .fields
        .iter()
        .map(|f| {
            let n = &f.name;
            let e = init_expr(f);
            quote!(#n: #e)
        })
        .collect();

    // Reset body.
    let plain_binds: Vec<TokenStream2> = plain_fields
        .iter()
        .map(|f| {
            let n = &f.name;
            quote!(#[allow(unused_variables)] let #n = &self.#n;)
        })
        .collect();
    let mut reset_stmts: Vec<TokenStream2> = Vec::new();
    for f in &comp.fields {
        let n = &f.name;
        let shape = shape_of(&f.ty);
        match f.class {
            FieldClassKind::State => {
                if f.uninit {
                    match shape {
                        ShapeKind::Single => {
                            reset_stmts.push(quote!(self.#n.__cl_clear();))
                        }
                        ShapeKind::Array | ShapeKind::Vec => reset_stmts
                            .push(quote!(for e in self.#n.iter_mut() { e.__cl_clear(); })),
                    }
                } else {
                    let d = f.default.as_ref().unwrap();
                    reset_stmts.push(quote!(self.#n = #d;));
                }
            }
            FieldClassKind::Pending => match shape {
                ShapeKind::Single => reset_stmts.push(quote!(self.#n.__cl_invalidate();)),
                ShapeKind::Array | ShapeKind::Vec => reset_stmts
                    .push(quote!(for e in self.#n.iter_mut() { e.__cl_invalidate(); })),
            },
            FieldClassKind::Next => match shape {
                ShapeKind::Single => reset_stmts.push(quote!(self.#n.__cl_clear();)),
                ShapeKind::Array | ShapeKind::Vec => {
                    reset_stmts.push(quote!(for e in self.#n.iter_mut() { e.__cl_clear(); }))
                }
            },
            _ => {}
        }
    }

    // Auto-commit pairs (validated above): Next<T> -> T (incl. array
    // state), [Next<T>; N] -> [T; N] elementwise.
    let mut auto_stmts: Vec<TokenStream2> = Vec::new();
    for f in &comp.fields {
        if f.class != FieldClassKind::Next {
            continue;
        }
        let Some(base) = next_pair.get(&f.name.to_string()) else {
            continue;
        };
        let n = &f.name;
        let base_ident = format_ident!("{}", base);
        if next_inner(&f.ty).is_some() {
            auto_stmts.push(quote!(
                if self.#n.valid() {
                    self.#base_ident = self.#n.peek();
                }
            ));
        } else {
            auto_stmts.push(quote!(
                for (dst, src) in self.#base_ident.iter_mut().zip(self.#n.iter()) {
                    if src.valid() {
                        *dst = src.peek();
                    }
                }
            ));
        }
    }

    // Clear body (end of COMMIT).
    let mut clear_stmts: Vec<TokenStream2> = Vec::new();
    for f in &comp.fields {
        let n = &f.name;
        let shape = shape_of(&f.ty);
        match f.class {
            FieldClassKind::Pending => match shape {
                ShapeKind::Single => clear_stmts.push(quote!(self.#n.__cl_clear_consumed();)),
                ShapeKind::Array | ShapeKind::Vec => clear_stmts
                    .push(quote!(for e in self.#n.iter_mut() { e.__cl_clear_consumed(); })),
            },
            FieldClassKind::Next => match shape {
                ShapeKind::Single => clear_stmts.push(quote!(self.#n.__cl_clear();)),
                ShapeKind::Array | ShapeKind::Vec => {
                    clear_stmts.push(quote!(for e in self.#n.iter_mut() { e.__cl_clear(); }))
                }
            },
            _ => {}
        }
    }

    // Registration: field table + caller fields.
    let field_infos: Vec<TokenStream2> = comp
        .fields
        .iter()
        .map(|f| {
            let fname = f.name.to_string();
            let class = match f.class {
                FieldClassKind::State => quote!(::ratchet::FieldClass::State),
                FieldClassKind::Pending => quote!(::ratchet::FieldClass::Pending),
                FieldClassKind::Next => quote!(::ratchet::FieldClass::Next),
                FieldClassKind::Caller => quote!(::ratchet::FieldClass::Caller),
                FieldClassKind::Plain => quote!(::ratchet::FieldClass::Plain),
            };
            let fvis = match f.field_vis {
                Some(v) => {
                    let vt = v.tokens();
                    quote!(Some(#vt))
                }
                None => quote!(None),
            };
            let n = &f.name;
            let shape = match shape_of(&f.ty) {
                ShapeKind::Single => quote!(::ratchet::Shape::Single),
                ShapeKind::Array => quote!(::ratchet::Shape::Array(rc.borrow().#n.len())),
                ShapeKind::Vec => quote!(::ratchet::Shape::Vec(rc.borrow().#n.len())),
            };
            let paired = if f.class == FieldClassKind::Next {
                match next_pair.get(&f.name.to_string()) {
                    Some(base) => quote!(Some(#base.to_string())),
                    None => quote!(None),
                }
            } else {
                quote!(None)
            };
            quote!(::ratchet::FieldInfo {
                name: #fname.to_string(),
                class: #class,
                vis: #fvis,
                shape: #shape,
                paired_state: #paired,
            })
        })
        .collect();

    let mut caller_regs: Vec<TokenStream2> = Vec::new();
    for f in &comp.fields {
        if f.class != FieldClassKind::Caller {
            continue;
        }
        let n = &f.name;
        let fname = f.name.to_string();
        match shape_of(&f.ty) {
            ShapeKind::Single => caller_regs.push(quote!(
                reg.caller_field(
                    comp,
                    #fname,
                    None,
                    rc.borrow().#n.inner.clone()
                        as ::std::rc::Rc<dyn ::ratchet::CallerState>,
                );
            )),
            ShapeKind::Array | ShapeKind::Vec => caller_regs.push(quote!(
                for (i, c) in rc.borrow().#n.iter().enumerate() {
                    reg.caller_field(
                        comp,
                        #fname,
                        Some(i),
                        c.inner.clone() as ::std::rc::Rc<dyn ::ratchet::CallerState>,
                    );
                }
            )),
        }
    }

    let comp_name = name.to_string();
    let gen_decl: TokenStream2 = if comp.generics.params.is_empty() {
        quote!()
    } else {
        let params = &comp.generics.params;
        quote!(<#params>)
    };
    Ok(quote!(
        #(#attrs)*
        #vis struct #name #gen_decl #where_clause {
            #(#field_defs,)*
        }

        impl #impl_generics #name #ty_generics #where_clause {
            /// Construct with classified fields initialized (state =
            /// defaults, pending invalid, next clear, caller unbound);
            /// plain fields are parameters. Bind caller fields and size
            /// vec fields in `construct` before registration.
            pub fn cl_new(#(#plain_params),*) -> Self {
                Self { #(#inits,)* }
            }

            #[doc(hidden)]
            pub fn __cl_reset(&mut self) {
                #(#plain_binds)*
                #(#reset_stmts)*
            }

            #[doc(hidden)]
            pub fn __cl_auto_commit(&mut self) {
                #(#auto_stmts)*
            }

            #[doc(hidden)]
            pub fn __cl_clear(&mut self) {
                #(#clear_stmts)*
            }
        }

        impl #impl_generics ::ratchet::ClComponent for #name #ty_generics #where_clause {
            fn cl_register(
                rc: ::std::rc::Rc<::std::cell::RefCell<Self>>,
                reg: &mut ::ratchet::Registrar,
            ) -> usize {
                let fields = vec![#(#field_infos),*];
                let rc_reset = rc.clone();
                let rc_ac = rc.clone();
                let rc_clear = rc.clone();
                let comp = reg.comp(
                    #comp_name,
                    fields,
                    ::std::rc::Rc::new(move || rc_reset.borrow_mut().__cl_reset()),
                    ::std::rc::Rc::new(move || rc_ac.borrow_mut().__cl_auto_commit()),
                    ::std::rc::Rc::new(move || rc_clear.borrow_mut().__cl_clear()),
                );
                #(#caller_regs)*
                comp
            }
        }
    ))
}

// ============================ #[cl_impl] ============================

struct CalleeArgs {
    guard: Option<Expr>,
    vis: Option<VisKind>,
    family: bool,
}


pub fn expand_impl(item_impl: &ItemImpl) -> syn::Result<TokenStream2> {
    // First pass: method kinds.
    let mut method_kinds: HashMap<String, MethodKind> = HashMap::new();
    for item in &item_impl.items {
        if let ImplItem::Fn(m) = item {
            let mut kind = MethodKind::Pure;
            for attr in &m.attrs {
                match attr_ident(attr).as_deref() {
                    Some("callee") => kind = MethodKind::Callee,
                    Some("once") => kind = MethodKind::Once,
                    Some("commit") => kind = MethodKind::Commit,
                    _ => {}
                }
            }
            method_kinds.insert(m.sig.ident.to_string(), kind);
        }
    }

    let mut out_methods: Vec<TokenStream2> = Vec::new();
    let mut registrations: Vec<TokenStream2> = Vec::new();
    let mut errors: Vec<Error> = Vec::new();

    for item in &item_impl.items {
        let m = match item {
            ImplItem::Fn(m) => m,
            other => {
                out_methods.push(other.to_token_stream());
                continue;
            }
        };
        let mname = m.sig.ident.clone();
        let mname_str = mname.to_string();
        let kind = method_kinds[&mname_str];

        // Parse class attribute arguments; strip class attrs.
        let mut callee_args = CalleeArgs { guard: None, vis: None, family: false };
        let mut kept_attrs: Vec<Attribute> = Vec::new();
        for attr in &m.attrs {
            match attr_ident(attr).as_deref() {
                Some("callee") => {
                    for (key, value) in parse_attr_args(attr)? {
                        match key.to_string().as_str() {
                            "rdy" => {
                                callee_args.guard = Some(value.ok_or_else(|| {
                                    Error::new_spanned(&key, "rdy requires an expression")
                                })?);
                            }
                            "vis" => {
                                let v = value.ok_or_else(|| {
                                    Error::new_spanned(&key, "vis requires a value")
                                })?;
                                callee_args.vis = Some(parse_vis_value(&v)?);
                            }
                            "family" => callee_args.family = true,
                            other => {
                                return Err(Error::new_spanned(
                                    &key,
                                    format!(
                                        "unknown #[callee] argument `{other}` (expected rdy = expr, vis = bypass|pipe, family)"
                                    ),
                                ));
                            }
                        }
                    }
                }
                Some("once") | Some("commit") => {}
                _ => kept_attrs.push(attr.clone()),
            }
        }

        // Signature analysis.
        let mut inputs = m.sig.inputs.iter();
        let _self_arg = inputs.next();
        let args: Vec<(Ident, Type)> = inputs
            .filter_map(|a| match a {
                syn::FnArg::Typed(t) => {
                    if let syn::Pat::Ident(p) = &*t.pat {
                        Some((p.ident.clone(), (*t.ty).clone()))
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .collect();
        let ret_ty: Type = match &m.sig.output {
            syn::ReturnType::Default => syn::parse_quote!(()),
            syn::ReturnType::Type(_, t) => (**t).clone(),
        };

        let family_param: Option<String> = if callee_args.family {
            match args.first() {
                Some((ident, _)) => Some(ident.to_string()),
                None => {
                    return Err(Error::new_spanned(
                        &m.sig,
                        "#[callee(family)] method must take a bind-time index as its first argument",
                    ));
                }
            }
        } else {
            None
        };

        // Derive guard summary first (needed for consume-before-set).
        let mut guard_derived: Option<Derived> = None;
        if let Some(guard_expr) = &callee_args.guard {
            let mut deriver = Deriver {
                d: Derived::default(),
                family_param: family_param.clone(),
                method_kinds: method_kinds.clone(),
                errors: Vec::new(),
            };
            deriver.walk_expr(guard_expr, false);
            errors.extend(deriver.errors);
            guard_derived = Some(deriver.d);
        }

        // Derive body summary.
        let mut deriver = Deriver {
            d: Derived::default(),
            family_param: family_param.clone(),
            method_kinds: method_kinds.clone(),
            errors: Vec::new(),
        };
        deriver.walk_block(&m.block, true);
        deriver.finalize(guard_derived.as_ref());
        errors.extend(deriver.errors);
        let derived = deriver.d;

        if kind == MethodKind::Pure && derived.has_slot_ops() {
            errors.push(Error::new_spanned(
                &m.sig,
                format!(
                    "pure helper `{mname_str}` touches pending/next/caller storage; helpers may only read #[state] (§2) — mark it #[callee]/#[once]/#[commit] or pass fields explicitly"
                ),
            ));
        }
        if (kind == MethodKind::Once || kind == MethodKind::Commit) && !args.is_empty() {
            errors.push(Error::new_spanned(
                &m.sig,
                "#[once]/#[commit] blocks take no arguments",
            ));
        }

        // Emit the method itself with class attrs stripped.
        let mut m_out = m.clone();
        m_out.attrs = kept_attrs;
        out_methods.push(m_out.to_token_stream());

        match kind {
            MethodKind::Once | MethodKind::Commit => {
                let summary = derived.summary_tokens();
                let kind_tokens = if kind == MethodKind::Once {
                    quote!(::ratchet::ActionKind::Once)
                } else {
                    quote!(::ratchet::ActionKind::Commit)
                };
                registrations.push(quote!({
                    let rc2 = rc.clone();
                    reg.action(
                        comp,
                        #mname_str,
                        #kind_tokens,
                        #summary,
                        ::std::rc::Rc::new(move || rc2.borrow_mut().#mname()),
                    );
                }));
            }
            MethodKind::Callee => {
                let summary = derived.summary_tokens();
                let guard_summary = guard_derived
                    .as_ref()
                    .map(|g| g.summary_tokens())
                    .unwrap_or_else(|| quote!(::ratchet::Summary::new()));
                let vis_tokens = match callee_args.vis {
                    Some(v) => {
                        let vt = v.tokens();
                        quote!(Some(#vt))
                    }
                    None => quote!(None),
                };
                let family_bool = callee_args.family;
                registrations.push(quote!(
                    reg.method(comp, #mname_str, #summary, #guard_summary, #vis_tokens, #family_bool);
                ));

                // Guard + derived-rdy functions and method_ref constructor.
                let guard_fn = format_ident!("__cl_guard_{}", mname_str);
                let rdy_fn = format_ident!("__cl_rdy_{}", mname_str);
                let ref_fn = format_ident!("{}_ref", mname_str);
                let guard_expr_tokens: TokenStream2 = match &callee_args.guard {
                    Some(g) => quote!(#g),
                    None => quote!(true),
                };
                // Derived-rdy slot checks: set-writes minus consume-before-set.
                let mut checks: Vec<TokenStream2> = Vec::new();
                let mut seen_checks: Vec<(String, ElemKind)> = Vec::new();
                for (field, elem) in &derived.set_writes {
                    if derived
                        .consume_before_set
                        .iter()
                        .any(|(f, e)| f == field && e == elem)
                    {
                        continue;
                    }
                    if seen_checks.contains(&(field.clone(), *elem)) {
                        continue;
                    }
                    seen_checks.push((field.clone(), *elem));
                    let f_ident = format_ident!("{}", field);
                    let check = match elem {
                        ElemKind::Whole => {
                            quote!(::ratchet::SlotCheck::__cl_all_free(&self.#f_ident))
                        }
                        ElemKind::Index(i) => {
                            quote!(::ratchet::SlotCheck::__cl_all_free(&self.#f_ident[#i]))
                        }
                        ElemKind::Family => {
                            let idx_ident =
                                format_ident!("{}", family_param.as_ref().unwrap());
                            quote!(::ratchet::SlotCheck::__cl_all_free(&self.#f_ident[#idx_ident]))
                        }
                    };
                    checks.push(check);
                }
                // Checked-helper calls (§2 single-field form): whether
                // the helper set-writes the named field is known only
                // from its descriptor, so the derived-rdy slot check
                // is decided at runtime by charging a scratch summary.
                for (field, elem, desc) in &derived.helper_calls {
                    let f_ident = format_ident!("{}", field);
                    let elem_tokens = elem.tokens();
                    let slot_check = match elem {
                        ElemKind::Whole => {
                            quote!(::ratchet::SlotCheck::__cl_all_free(&self.#f_ident))
                        }
                        ElemKind::Index(i) => {
                            quote!(::ratchet::SlotCheck::__cl_all_free(&self.#f_ident[#i]))
                        }
                        ElemKind::Family => {
                            let idx_ident =
                                format_ident!("{}", family_param.as_ref().unwrap());
                            quote!(::ratchet::SlotCheck::__cl_all_free(&self.#f_ident[#idx_ident]))
                        }
                    };
                    checks.push(quote!({
                        let mut __cl_scratch = ::ratchet::Summary::new();
                        #desc(&mut __cl_scratch, #field, #elem_tokens);
                        !__cl_scratch.set_writes.iter().any(|__r| __r.field == #field)
                            || __cl_scratch
                                .consume_before_set
                                .iter()
                                .any(|__r| __r.field == #field)
                            || #slot_check
                    }));
                }
                let derived_check = if checks.is_empty() {
                    quote!(true)
                } else {
                    quote!(#(#checks)&&*)
                };

                // Caller argument type: family index hidden.
                let call_args: &[(Ident, Type)] = if callee_args.family {
                    &args[1..]
                } else {
                    &args[..]
                };
                let arg_ty: TokenStream2 = match call_args.len() {
                    0 => quote!(()),
                    1 => {
                        let t = &call_args[0].1;
                        quote!(#t)
                    }
                    _ => {
                        let tys: Vec<&Type> = call_args.iter().map(|(_, t)| t).collect();
                        quote!((#(#tys),*))
                    }
                };
                let call_arg_exprs: Vec<TokenStream2> = match call_args.len() {
                    0 => Vec::new(),
                    1 => vec![quote!(__args)],
                    _ => (0..call_args.len())
                        .map(|i| {
                            let idx = syn::Index::from(i);
                            quote!(__args.#idx)
                        })
                        .collect(),
                };

                if callee_args.family {
                    let idx_ident = format_ident!("{}", family_param.as_ref().unwrap());
                    out_methods.push(quote!(
                        #[doc(hidden)]
                        pub fn #guard_fn(&self, #idx_ident: usize) -> bool {
                            #guard_expr_tokens
                        }
                        #[doc(hidden)]
                        pub fn #rdy_fn(&self, #idx_ident: usize) -> bool {
                            self.#guard_fn(#idx_ident) && #derived_check
                        }
                        pub fn #ref_fn(
                            #idx_ident: usize,
                        ) -> ::ratchet::MethodRef<Self, #arg_ty, #ret_ty> {
                            let summary = #summary;
                            let idx_rdy = #idx_ident;
                            let idx_call = #idx_ident;
                            ::ratchet::MethodRef::new(
                                #mname_str,
                                Some(#idx_ident),
                                summary,
                                #vis_tokens,
                                ::std::rc::Rc::new(move |rc| rc.borrow().#rdy_fn(idx_rdy)),
                                ::std::rc::Rc::new(move |rc, __args| {
                                    rc.borrow_mut().#mname(idx_call, #(#call_arg_exprs),*)
                                }),
                            )
                        }
                    ));
                } else {
                    out_methods.push(quote!(
                        #[doc(hidden)]
                        pub fn #guard_fn(&self) -> bool {
                            #guard_expr_tokens
                        }
                        #[doc(hidden)]
                        pub fn #rdy_fn(&self) -> bool {
                            self.#guard_fn() && #derived_check
                        }
                        pub fn #ref_fn() -> ::ratchet::MethodRef<Self, #arg_ty, #ret_ty> {
                            let summary = #summary;
                            ::ratchet::MethodRef::new(
                                #mname_str,
                                None,
                                summary,
                                #vis_tokens,
                                ::std::rc::Rc::new(|rc| rc.borrow().#rdy_fn()),
                                ::std::rc::Rc::new(|rc, __args| {
                                    rc.borrow_mut().#mname(#(#call_arg_exprs),*)
                                }),
                            )
                        }
                    ));
                }
            }
            MethodKind::Pure => {}
        }
    }

    if let Some(first) = errors.into_iter().next() {
        return Err(first);
    }

    let generics = &item_impl.generics;
    let (impl_generics, _, where_clause) = generics.split_for_impl();
    let self_ty = &item_impl.self_ty;
    let impl_attrs = &item_impl.attrs;

    Ok(quote!(
        #(#impl_attrs)*
        impl #impl_generics #self_ty #where_clause {
            #(#out_methods)*
        }

        impl #impl_generics ::ratchet::ClActions for #self_ty #where_clause {
            fn cl_register_actions(
                rc: ::std::rc::Rc<::std::cell::RefCell<Self>>,
                reg: &mut ::ratchet::Registrar,
                comp: usize,
            ) {
                #(#registrations)*
            }
        }
    ))
}

// ============================ #[cl_pure] ============================

/// `#[cl_pure]` on a module or an impl block (§2 purity ruling, audit
/// fix A(a)): every function inside is checked — no `static`, no
/// thread-local, no `unsafe`, no interior-mutability types in
/// signatures or locals. Parameters are by value or shared reference,
/// or exactly one `&mut` parameter (the §2 single-field form). Beside
/// every checked function the macro emits a summary-descriptor
/// function `__cl_summary_<name>` deriving, from the checked body,
/// the operation kinds applied through that parameter; generated
/// summary code at a call site `pure::f(&mut self.field, ...)`
/// invokes it to charge those parts to the calling action. Calls
/// inside checked code may target sibling functions, `pure::...`
/// paths, `Self::...`, or associated functions on types whose impl
/// is in the same module; anything else must carry the `pure`
/// segment, exactly as in CL bodies.

/// Checked-code context: sibling functions in the same module and
/// types whose inherent impl is in the same module (their associated
/// functions may be called bare inside the module; from a CL body
/// they still need the `pure::` spelling).
#[derive(Default)]
pub struct PureCtx {
    siblings: Vec<String>,
    impl_types: Vec<String>,
}

/// What a checked helper does through its tracked parameter(s),
/// derived from its body: operation kinds plus nested checked-helper
/// descriptor paths (helper passing its parameter onward).
#[derive(Default)]
struct PureFnInfo {
    ops: Vec<&'static str>,
    nested: Vec<TokenStream2>,
}

fn descriptor_fn(vis: &Visibility, name: &Ident, info: &PureFnInfo) -> TokenStream2 {
    let desc_name = format_ident!("__cl_summary_{}", name);
    let ops: Vec<TokenStream2> = info
        .ops
        .iter()
        // TryConsume is an internal derivation mark (it already
        // charged Consume); it is not a HelperOp.
        .filter(|op| **op != "TryConsume")
        .map(|op| {
            let op_ident = format_ident!("{}", op);
            quote!(::ratchet::HelperOp::#op_ident)
        })
        .collect();
    let nested = &info.nested;
    quote!(
        #[doc(hidden)]
        #vis fn #desc_name(
            __cl_s: &mut ::ratchet::Summary,
            __cl_field: &str,
            __cl_elem: ::ratchet::Elem,
        ) {
            __cl_s.charge_helper(__cl_field, __cl_elem, &[#(#ops),*]);
            #(#nested(__cl_s, __cl_field, __cl_elem);)*
        }
    )
}

pub fn expand_pure(module: &syn::ItemMod) -> syn::Result<TokenStream2> {
    let Some((_, items)) = &module.content else {
        return Err(Error::new_spanned(
            module,
            "#[cl_pure] requires an inline module body so every function is macro-visible (§2)",
        ));
    };
    let mut ctx = PureCtx::default();
    for item in items {
        match item {
            syn::Item::Fn(f) => ctx.siblings.push(f.sig.ident.to_string()),
            syn::Item::Impl(imp) if imp.trait_.is_none() => {
                if let Type::Path(p) = &*imp.self_ty {
                    if let Some(seg) = p.path.segments.last() {
                        ctx.impl_types.push(seg.ident.to_string());
                    }
                }
            }
            _ => {}
        }
    }
    let mut out_items: Vec<TokenStream2> = Vec::new();
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                let info = check_pure_fn(f, &ctx)?;
                out_items.push(f.to_token_stream());
                out_items.push(descriptor_fn(&f.vis, &f.sig.ident, &info));
            }
            syn::Item::Mod(m) => {
                if m.content.is_some() {
                    // Nested module: checked (and descriptors emitted)
                    // with its own sibling context.
                    out_items.push(expand_pure(m)?);
                } else {
                    return Err(Error::new_spanned(
                        m,
                        "#[cl_pure]: nested module must be inline so its functions are macro-visible (§2)",
                    ));
                }
            }
            syn::Item::Impl(imp) => {
                out_items.push(expand_pure_impl(imp, &ctx)?);
            }
            syn::Item::Static(s) => {
                return Err(Error::new_spanned(
                    s,
                    "purity (§2): `static` in a #[cl_pure] module is a mutable global; \
                     pure helpers have no state",
                ));
            }
            syn::Item::Macro(m) => {
                let path: Vec<String> = m
                    .mac
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if path.iter().any(|s| s == "thread_local") {
                    return Err(Error::new_spanned(
                        m,
                        "purity (§2): thread-local state in a #[cl_pure] module is a \
                         mutable global; pure helpers have no state",
                    ));
                }
                out_items.push(item.to_token_stream());
            }
            syn::Item::Const(c) => {
                if let Some(b) = banned_type_in(&c.ty.to_token_stream()) {
                    return Err(Error::new_spanned(
                        c,
                        format!(
                            "purity (§2): interior-mutability type `{b}` in #[cl_pure] const"
                        ),
                    ));
                }
                out_items.push(item.to_token_stream());
            }
            syn::Item::Struct(s) => {
                for field in &s.fields {
                    if let Some(b) = banned_type_in(&field.ty.to_token_stream()) {
                        return Err(Error::new_spanned(
                            field,
                            format!(
                                "purity (§2): interior-mutability type `{b}` in #[cl_pure] type"
                            ),
                        ));
                    }
                }
                out_items.push(item.to_token_stream());
            }
            syn::Item::Enum(e) => {
                for variant in &e.variants {
                    for field in &variant.fields {
                        if let Some(b) = banned_type_in(&field.ty.to_token_stream()) {
                            return Err(Error::new_spanned(
                                field,
                                format!(
                                    "purity (§2): interior-mutability type `{b}` in #[cl_pure] type"
                                ),
                            ));
                        }
                    }
                }
                out_items.push(item.to_token_stream());
            }
            _ => out_items.push(item.to_token_stream()),
        }
    }
    let attrs = &module.attrs;
    let vis = &module.vis;
    let name = &module.ident;
    Ok(quote!(
        #(#attrs)*
        #vis mod #name {
            #(#out_items)*
        }
    ))
}

/// `#[cl_pure]` on a standalone impl block (audit fix A(a)): every
/// method is checked like a module function, and a summary descriptor
/// is emitted as an associated function beside each method, so a CL
/// body can call `pure::Msg::decode(...)` with `Msg` re-exported
/// through a `#[cl_pure]` module.
pub fn expand_pure_impl(imp: &ItemImpl, ctx: &PureCtx) -> syn::Result<TokenStream2> {
    if imp.trait_.is_some() {
        return Err(Error::new_spanned(
            imp,
            "purity (§2): #[cl_pure] applies to inherent impl blocks; trait impl \
             methods are dispatched through the trait, not a checked path",
        ));
    }
    let mut ctx = PureCtx {
        siblings: ctx.siblings.clone(),
        impl_types: ctx.impl_types.clone(),
    };
    if let Type::Path(p) = &*imp.self_ty {
        if let Some(seg) = p.path.segments.last() {
            let name = seg.ident.to_string();
            if !ctx.impl_types.contains(&name) {
                ctx.impl_types.push(name);
            }
        }
    }
    let mut out_items: Vec<TokenStream2> = Vec::new();
    for it in &imp.items {
        match it {
            ImplItem::Fn(m) => {
                let fake = syn::ItemFn {
                    attrs: m.attrs.clone(),
                    vis: m.vis.clone(),
                    sig: m.sig.clone(),
                    block: Box::new(m.block.clone()),
                };
                let info = check_pure_fn(&fake, &ctx)?;
                out_items.push(it.to_token_stream());
                out_items.push(descriptor_fn(&m.vis, &m.sig.ident, &info));
            }
            ImplItem::Const(c) => {
                if let Some(b) = banned_type_in(&c.ty.to_token_stream()) {
                    return Err(Error::new_spanned(
                        c,
                        format!(
                            "purity (§2): interior-mutability type `{b}` in #[cl_pure] const"
                        ),
                    ));
                }
                out_items.push(it.to_token_stream());
            }
            _ => out_items.push(it.to_token_stream()),
        }
    }
    let attrs = &imp.attrs;
    let generics = &imp.generics;
    let (impl_generics, _, where_clause) = generics.split_for_impl();
    let self_ty = &imp.self_ty;
    Ok(quote!(
        #(#attrs)*
        impl #impl_generics #self_ty #where_clause {
            #(#out_items)*
        }
    ))
}

/// Check one checked function and derive what it does through its
/// tracked parameter: the single `&mut` parameter if it has one,
/// otherwise its shared-reference parameters (a descriptor is only
/// invoked for a `&mut self.field` call site, but a helper passing
/// its `&mut` parameter onward to a shared-reference helper must
/// still charge that helper's reads).
fn check_pure_fn(f: &syn::ItemFn, ctx: &PureCtx) -> syn::Result<PureFnInfo> {
    if f.sig.unsafety.is_some() {
        return Err(Error::new_spanned(
            &f.sig,
            "purity (§2): `unsafe fn` in #[cl_pure] code",
        ));
    }
    let mut mut_params: Vec<String> = Vec::new();
    let mut ref_params: Vec<String> = Vec::new();
    for arg in &f.sig.inputs {
        match arg {
            syn::FnArg::Receiver(r) => {
                if r.mutability.is_some() {
                    return Err(Error::new_spanned(
                        r,
                        "purity (§2): `&mut self` method in #[cl_pure] code; \
                         pure helpers take values, shared references, or one \
                         explicit `&mut` field parameter",
                    ));
                }
            }
            syn::FnArg::Typed(t) => {
                if let Some(b) = banned_type_in(&t.ty.to_token_stream()) {
                    return Err(Error::new_spanned(
                        t,
                        format!(
                            "purity (§2): interior-mutability type `{b}` in #[cl_pure] signature"
                        ),
                    ));
                }
                if let Type::Reference(r) = &*t.ty {
                    if let syn::Pat::Ident(p) = &*t.pat {
                        if r.mutability.is_some() {
                            mut_params.push(p.ident.to_string());
                        } else {
                            ref_params.push(p.ident.to_string());
                        }
                    }
                }
            }
        }
    }
    if mut_params.len() > 1 {
        return Err(Error::new_spanned(
            &f.sig,
            "purity (§2): a #[cl_pure] function takes at most one `&mut` \
             parameter — the single field named at the call site \
             (`pure::f(&mut self.field, ...)`); two `&mut` parameters would \
             hide the second field's effects from the derived summary",
        ));
    }
    if let syn::ReturnType::Type(_, ty) = &f.sig.output {
        if let Some(b) = banned_type_in(&ty.to_token_stream()) {
            return Err(Error::new_spanned(
                ty,
                format!("purity (§2): interior-mutability type `{b}` in #[cl_pure] return type"),
            ));
        }
        if ty.to_token_stream().to_string().contains("& mut") {
            return Err(Error::new_spanned(
                ty,
                "purity (§2): a #[cl_pure] function may not return a `&mut` \
                 reference; the field reference must not escape the checked body",
            ));
        }
    }
    let tracked = if mut_params.is_empty() {
        ref_params
    } else {
        mut_params
    };
    let mut walk = PureWalk {
        ctx,
        tracked,
        info: PureFnInfo::default(),
        op_seq: Vec::new(),
        order: 0,
    };
    walk.block(&f.block, true)?;
    walk.finalize();
    Ok(walk.info)
}

struct PureWalk<'a> {
    ctx: &'a PureCtx,
    tracked: Vec<String>,
    info: PureFnInfo,
    // (op, top_level, order) for consume-before-set derivation.
    op_seq: Vec<(&'static str, bool, usize)>,
    order: usize,
}

impl PureWalk<'_> {
    fn push_op(&mut self, op: &'static str, top: bool) {
        if !self.info.ops.contains(&op) {
            self.info.ops.push(op);
        }
        self.order += 1;
        let order = self.order;
        self.op_seq.push((op, top, order));
    }

    fn finalize(&mut self) {
        // §3 consume-before-set inside the helper: a top-level
        // try_consume() dominating every set frees the slot on every
        // path, so the caller's derived rdy excludes it.
        let sets: Vec<usize> = self
            .op_seq
            .iter()
            .filter(|(op, _, _)| *op == "Set")
            .map(|(_, _, o)| *o)
            .collect();
        // Only the try_consume form frees unconditionally; a plain
        // consume() needs a guard validity test the helper cannot
        // see, so it is not excluded here.
        let freed = !sets.is_empty()
            && self.op_seq.iter().any(|(op, top, o)| {
                *op == "TryConsume" && *top && sets.iter().all(|s| o < s)
            });
        if freed && !self.info.ops.contains(&"ConsumeBeforeSet") {
            self.info.ops.push("ConsumeBeforeSet");
        }
    }

    fn is_tracked(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Path(p) => p
                .path
                .get_ident()
                .map(|i| self.tracked.iter().any(|t| t == &i.to_string()))
                .unwrap_or(false),
            Expr::Paren(p) => self.is_tracked(&p.expr),
            Expr::Group(g) => self.is_tracked(&g.expr),
            _ => false,
        }
    }

    /// Root identifier of a place expression (`out`, `*out`,
    /// `out.field`, `out[i]`), if it is rooted at a tracked parameter
    /// through field/index/deref steps only.
    fn tracked_root(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Field(f) => self.tracked_root(&f.base),
            Expr::Index(i) => self.tracked_root(&i.expr),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
                self.tracked_root(&u.expr)
            }
            Expr::Paren(p) => self.tracked_root(&p.expr),
            Expr::Group(g) => self.tracked_root(&g.expr),
            _ => self.is_tracked(expr),
        }
    }

    fn mentions_tracked(&self, tokens: &TokenStream2) -> bool {
        tokens.to_string().split_whitespace().any(|t| {
            self.tracked
                .iter()
                .any(|p| t == p || t.trim_matches(|c: char| !c.is_alphanumeric() && c != '_') == p)
        })
    }

    fn block(&mut self, block: &syn::Block, top: bool) -> syn::Result<()> {
        for stmt in &block.stmts {
            match stmt {
                syn::Stmt::Item(syn::Item::Static(s)) => {
                    return Err(Error::new_spanned(
                        s,
                        "purity (§2): `static` inside a #[cl_pure] function is a mutable \
                         global; pure helpers have no state",
                    ));
                }
                syn::Stmt::Item(syn::Item::Macro(m)) => {
                    if m.mac
                        .path
                        .segments
                        .iter()
                        .any(|s| s.ident == "thread_local")
                    {
                        return Err(Error::new_spanned(
                            m,
                            "purity (§2): thread-local state inside a #[cl_pure] function",
                        ));
                    }
                }
                syn::Stmt::Local(local) => {
                    if let syn::Pat::Type(pt) = &local.pat {
                        if let Some(b) = banned_type_in(&pt.ty.to_token_stream()) {
                            return Err(Error::new_spanned(
                                pt,
                                format!(
                                    "purity (§2): interior-mutability type `{b}` in #[cl_pure] local"
                                ),
                            ));
                        }
                    }
                    if let Some(init) = &local.init {
                        self.expr(&init.expr, top)?;
                        if let Some((_, diverge)) = &init.diverge {
                            self.expr(diverge, false)?;
                        }
                    }
                }
                syn::Stmt::Expr(e, _) => self.expr(e, top)?,
                syn::Stmt::Macro(m) => {
                    if m.mac
                        .path
                        .segments
                        .iter()
                        .any(|s| s.ident == "thread_local")
                    {
                        return Err(Error::new_spanned(
                            m,
                            "purity (§2): thread-local state inside a #[cl_pure] function",
                        ));
                    }
                    // Macro arguments are token soup; still scan for
                    // banned type names so RefCell::new(..) cannot hide
                    // in a macro, and charge conservatively if the
                    // tracked parameter is mentioned.
                    if let Some(b) = banned_type_in(&m.mac.tokens) {
                        return Err(Error::new_spanned(
                            m,
                            format!(
                                "purity (§2): interior-mutability type `{b}` inside a macro in #[cl_pure] code"
                            ),
                        ));
                    }
                    if self.mentions_tracked(&m.mac.tokens) {
                        self.push_op("All", false);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn expr(&mut self, expr: &Expr, top: bool) -> syn::Result<()> {
        // Banned type names anywhere in the expression (constructors,
        // casts, turbofish): RefCell::new(..) etc.
        if let Some(b) = banned_type_in(&expr.to_token_stream()) {
            return Err(Error::new_spanned(
                expr,
                format!("purity (§2): interior-mutability type `{b}` in #[cl_pure] code"),
            ));
        }
        match expr {
            Expr::Unsafe(u) => Err(Error::new_spanned(
                u,
                "purity (§2): `unsafe` block in a #[cl_pure] function",
            )),
            Expr::Call(c) => self.call(c, top),
            Expr::MethodCall(mc) => {
                if self.is_tracked(&mc.receiver) {
                    let op = match mc.method.to_string().as_str() {
                        "set" => "Set",
                        "consume" => "Consume",
                        "try_consume" => "TryConsume",
                        "peek" => "Peek",
                        "valid" => "ValidTest",
                        "consumed" => "ConsumedTest",
                        "peek_mut" => "PayloadWrite",
                        "take" => "Take",
                        "get" => "Get",
                        _ => "All",
                    };
                    // try_consume charges as a consume write, plus its
                    // own mark for consume-before-set derivation.
                    if op == "TryConsume" {
                        self.push_op("Consume", top);
                        self.push_op("TryConsume", top);
                    } else {
                        self.push_op(op, top);
                    }
                } else {
                    self.expr(&mc.receiver, false)?;
                }
                for a in &mc.args {
                    self.call_arg(a, None)?;
                }
                Ok(())
            }
            Expr::Assign(a) => {
                if self.tracked_root(&a.left) {
                    self.push_op("Write", top);
                    if let Expr::Index(idx) = &*a.left {
                        self.expr(&idx.index, false)?;
                    }
                } else {
                    self.expr(&a.left, false)?;
                }
                self.expr(&a.right, false)
            }
            Expr::Binary(b) => {
                let is_assign = matches!(
                    b.op,
                    syn::BinOp::AddAssign(_)
                        | syn::BinOp::SubAssign(_)
                        | syn::BinOp::MulAssign(_)
                        | syn::BinOp::DivAssign(_)
                        | syn::BinOp::RemAssign(_)
                        | syn::BinOp::BitXorAssign(_)
                        | syn::BinOp::BitAndAssign(_)
                        | syn::BinOp::BitOrAssign(_)
                        | syn::BinOp::ShlAssign(_)
                        | syn::BinOp::ShrAssign(_)
                );
                if is_assign && self.tracked_root(&b.left) {
                    self.push_op("Read", top);
                    self.push_op("Write", top);
                } else {
                    self.expr(&b.left, false)?;
                }
                self.expr(&b.right, false)
            }
            Expr::Reference(r) => {
                if self.tracked_root(&r.expr) {
                    // A reference to the tracked parameter escaping
                    // into a local / return / data structure: its
                    // later uses are invisible. Direct call arguments
                    // are intercepted in call_arg and never reach here.
                    if r.mutability.is_some() {
                        self.push_op("All", false);
                    } else {
                        self.push_op("Read", false);
                    }
                    Ok(())
                } else {
                    self.expr(&r.expr, false)
                }
            }
            Expr::Path(_) => {
                if self.is_tracked(expr) {
                    // Bare parameter value (aliasing / moving the
                    // reborrow): later uses through the alias are
                    // invisible, charge conservatively. Call arguments
                    // and method receivers are intercepted earlier.
                    self.push_op("All", false);
                }
                Ok(())
            }
            Expr::Unary(u) => {
                if matches!(u.op, syn::UnOp::Deref(_)) && self.is_tracked(&u.expr) {
                    self.push_op("Read", top);
                    Ok(())
                } else {
                    self.expr(&u.expr, false)
                }
            }
            Expr::Block(b) => self.block(&b.block, false),
            Expr::If(i) => {
                self.expr(&i.cond, false)?;
                self.block(&i.then_branch, false)?;
                if let Some((_, e)) = &i.else_branch {
                    self.expr(e, false)?;
                }
                Ok(())
            }
            Expr::Match(m) => {
                self.expr(&m.expr, false)?;
                for arm in &m.arms {
                    if let Some((_, guard)) = &arm.guard {
                        self.expr(guard, false)?;
                    }
                    self.expr(&arm.body, false)?;
                }
                Ok(())
            }
            Expr::ForLoop(f) => {
                self.expr(&f.expr, false)?;
                self.block(&f.body, false)
            }
            Expr::While(w) => {
                self.expr(&w.cond, false)?;
                self.block(&w.body, false)
            }
            Expr::Loop(l) => self.block(&l.body, false),
            Expr::Return(r) => match &r.expr {
                Some(e) => self.expr(e, false),
                None => Ok(()),
            },
            Expr::Tuple(t) => {
                for e in &t.elems {
                    self.expr(e, false)?;
                }
                Ok(())
            }
            Expr::Array(a) => {
                for e in &a.elems {
                    self.expr(e, false)?;
                }
                Ok(())
            }
            Expr::Repeat(r) => {
                self.expr(&r.expr, false)?;
                self.expr(&r.len, false)
            }
            Expr::Struct(s) => {
                for f in &s.fields {
                    self.expr(&f.expr, false)?;
                }
                if let Some(rest) = &s.rest {
                    self.expr(rest, false)?;
                }
                Ok(())
            }
            Expr::Field(f) => {
                if self.tracked_root(expr) {
                    self.push_op("Read", top);
                    Ok(())
                } else {
                    self.expr(&f.base, false)
                }
            }
            Expr::Index(i) => {
                if self.tracked_root(expr) {
                    self.push_op("Read", top);
                } else {
                    self.expr(&i.expr, false)?;
                }
                self.expr(&i.index, false)
            }
            Expr::Cast(c) => self.expr(&c.expr, false),
            Expr::Paren(p) => self.expr(&p.expr, top),
            Expr::Group(g) => self.expr(&g.expr, top),
            Expr::Try(t) => self.expr(&t.expr, false),
            Expr::Let(l) => self.expr(&l.expr, false),
            Expr::Closure(c) => {
                if self.mentions_tracked(&c.body.to_token_stream()) {
                    // A closure capturing the parameter may escape;
                    // charge conservatively as well as walking it.
                    self.push_op("All", false);
                }
                self.expr(&c.body, false)
            }
            Expr::Range(r) => {
                if let Some(e) = &r.start {
                    self.expr(e, false)?;
                }
                if let Some(e) = &r.end {
                    self.expr(e, false)?;
                }
                Ok(())
            }
            Expr::Macro(m) => {
                if m.mac
                    .path
                    .segments
                    .iter()
                    .any(|s| s.ident == "thread_local")
                {
                    return Err(Error::new_spanned(
                        m,
                        "purity (§2): thread-local state inside a #[cl_pure] function",
                    ));
                }
                if self.mentions_tracked(&m.mac.tokens) {
                    self.push_op("All", false);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// One call argument. If it passes the tracked parameter onward
    /// (`slot`, `&slot`, `&mut slot`, `&mut *slot`) to a checked
    /// helper, record that helper's descriptor as nested; the charge
    /// flows through. `desc` is `None` for non-helper calls
    /// (constructors, method calls), where passing the parameter is a
    /// plain read.
    fn call_arg(&mut self, arg: &Expr, desc: Option<TokenStream2>) -> syn::Result<()> {
        let passes_tracked = match arg {
            Expr::Reference(r) => self.tracked_root(&r.expr),
            _ => self.is_tracked(arg),
        };
        if passes_tracked {
            match desc {
                Some(d) => {
                    if !self.info.nested.iter().any(|n| n.to_string() == d.to_string()) {
                        self.info.nested.push(d);
                    }
                }
                None => self.push_op("Read", false),
            }
            Ok(())
        } else {
            self.expr(arg, false)
        }
    }

    fn call(&mut self, c: &syn::ExprCall, _top: bool) -> syn::Result<()> {
        // Resolve the call target to a descriptor path, if it is a
        // checked helper: sibling fn, `pure::...` path, `Self::...`,
        // or an associated fn on a type whose impl is in this module.
        let segs = call_path_segs(&c.func);
        let desc: Option<TokenStream2> = match &segs {
            Some(segs) if segs.len() == 1 && self.ctx.siblings.contains(&segs[0]) => {
                let d = format_ident!("__cl_summary_{}", segs[0]);
                Some(quote!(#d))
            }
            Some(segs)
                if segs.len() >= 2
                    && segs[..segs.len() - 1].iter().any(|s| s == "pure") =>
            {
                descriptor_path(&c.func)
            }
            Some(segs)
                if segs.len() == 2
                    && (segs[0] == "Self" || self.ctx.impl_types.contains(&segs[0])) =>
            {
                let ty = format_ident!("{}", segs[0]);
                let d = format_ident!("__cl_summary_{}", segs[1]);
                Some(quote!(#ty::#d))
            }
            Some(segs) if segs.len() == 1 && matches!(segs[0].as_str(), "Some" | "Ok" | "Err") => {
                None
            }
            _ => {
                if let Some(e) = check_call_target(&c.func) {
                    return Err(e);
                }
                None
            }
        };
        for a in &c.args {
            self.call_arg(a, desc.clone())?;
        }
        Ok(())
    }
}

// ============================ macro-error tests ============================
// Compile-fail mechanism (lightest that fits): the expand functions
// return Err, which the proc-macro entry points turn into
// to_compile_error(). Asserting the Err message here asserts the
// compile error a user sees, without a trybuild dependency.
#[cfg(test)]
mod tests {
    use super::*;
    use quote::quote;

    fn component_err(ts: TokenStream2) -> String {
        let comp: CompStruct = syn::parse2(ts).expect("parse component");
        expand_component(&comp)
            .err()
            .expect("expansion must fail")
            .to_string()
    }

    #[test]
    fn mismatched_next_shape_rejected() {
        let msg = component_err(quote!(
            pub struct C {
                #[state(default = [0; 8])]
                pub regs: [i64; 8],
                #[next]
                pub regs_next: Next<[i64; 4]>,
            }
        ));
        assert!(msg.contains("regs_next") && msg.contains("regs"), "{msg}");
        assert!(msg.contains("never a silent non-pairing"), "{msg}");
    }

    #[test]
    fn next_pairing_wrong_class_rejected() {
        let msg = component_err(quote!(
            pub struct C {
                #[pending]
                pub req: Pending<u64>,
                #[next]
                pub req_next: Next<u64>,
            }
        ));
        assert!(msg.contains("req_next"), "{msg}");
    }

    #[test]
    fn array_next_pairs_and_standalone_next_ok() {
        let comp: CompStruct = syn::parse2(quote!(
            pub struct C {
                #[state(default = [0; 8])]
                pub regs: [i64; 8],
                #[next]
                pub regs_next: Next<[i64; 8]>,
                #[next]
                pub staging_next: Next<u64>,
            }
        ))
        .expect("parse");
        let out = expand_component(&comp).expect("expansion ok").to_string();
        assert!(out.contains("regs_next"), "{out}");
    }

    #[test]
    fn interior_mutability_state_field_rejected() {
        let msg = component_err(quote!(
            pub struct C {
                #[state(default = std::cell::RefCell::new(0))]
                pub x: std::cell::RefCell<u64>,
            }
        ));
        assert!(msg.contains("RefCell"), "{msg}");
    }

    #[test]
    fn interior_mutability_pending_payload_rejected() {
        let msg = component_err(quote!(
            pub struct C {
                #[pending]
                pub req: Pending<std::rc::Rc<u64>>,
            }
        ));
        assert!(msg.contains("Rc"), "{msg}");
    }

    fn impl_err(ts: TokenStream2) -> String {
        let item: ItemImpl = syn::parse2(ts).expect("parse impl");
        expand_impl(&item)
            .err()
            .expect("expansion must fail")
            .to_string()
    }

    #[test]
    fn unannotated_free_function_call_rejected() {
        let msg = impl_err(quote!(
            impl C {
                #[once]
                pub fn up(&mut self) {
                    self.x_next.set(helper(self.x));
                }
            }
        ));
        assert!(msg.contains("pure::foo"), "{msg}");
    }

    #[test]
    fn pure_path_and_assoc_calls_accepted() {
        let item: ItemImpl = syn::parse2(quote!(
            impl C {
                #[once]
                pub fn up(&mut self) {
                    self.x_next.set(pure::inc(self.x));
                    let _ = pure::Msg::decode(self.x);
                    let _ = Some(self.x);
                    let _ = Ok::<u64, ()>(self.x);
                    let _ = Err::<(), u64>(self.x);
                }
            }
        ))
        .expect("parse");
        expand_impl(&item).expect("expansion ok");
    }

    #[test]
    fn bare_assoc_decode_rejected() {
        // Audit fix A(a): a capitalized type path is no longer exempt;
        // associated functions need the pure:: spelling (checked impl).
        let msg = impl_err(quote!(
            impl C {
                #[once]
                pub fn up(&mut self) {
                    self.x_next.set(Msg::decode(self.x));
                }
            }
        ));
        assert!(msg.contains("pure::Msg::decode"), "{msg}");
    }

    #[test]
    fn bare_assoc_helper_mut_rejected() {
        // The exact A(a) hole: Msg::helper(&mut self.val_next) was a
        // legal spelling with an unchecked body and underived summary.
        let msg = impl_err(quote!(
            impl C {
                #[once]
                pub fn up(&mut self) {
                    Msg::accumulate(&mut self.val_next, self.x);
                }
            }
        ));
        assert!(msg.contains("pure::"), "{msg}");
    }

    #[test]
    fn pure_helper_mut_call_records_descriptor() {
        let item: ItemImpl = syn::parse2(quote!(
            impl C {
                #[once]
                pub fn up(&mut self) {
                    pure::accumulate(&mut self.val_next, self.x);
                }
            }
        ))
        .expect("parse");
        let out = expand_impl(&item).expect("expansion ok").to_string();
        assert!(out.contains("__cl_summary_accumulate"), "{out}");
        assert!(out.contains("val_next"), "{out}");
    }

    #[test]
    fn stray_mut_self_field_rejected() {
        let msg = impl_err(quote!(
            impl C {
                #[once]
                pub fn up(&mut self) {
                    let r = &mut self.val_next;
                    r.set(self.x);
                }
            }
        ));
        assert!(msg.contains("single-field"), "{msg}");
    }

    fn pure_err(ts: TokenStream2) -> String {
        let m: syn::ItemMod = syn::parse2(ts).expect("parse mod");
        expand_pure(&m)
            .err()
            .expect("expansion must fail")
            .to_string()
    }

    #[test]
    fn pure_module_static_rejected() {
        let msg = pure_err(quote!(
            pub mod pure {
                static mut COUNTER: u64 = 0;
                pub fn inc(x: u64) -> u64 { x + 1 }
            }
        ));
        assert!(msg.contains("static"), "{msg}");
    }

    #[test]
    fn pure_module_static_inside_fn_rejected() {
        let msg = pure_err(quote!(
            pub mod pure {
                pub fn inc(x: u64) -> u64 {
                    static COUNTER: std::sync::atomic::AtomicU64 =
                        std::sync::atomic::AtomicU64::new(0);
                    x + 1
                }
            }
        ));
        assert!(msg.contains("static"), "{msg}");
    }

    #[test]
    fn pure_module_thread_local_rejected() {
        let msg = pure_err(quote!(
            pub mod pure {
                thread_local! {
                    static COUNTER: u64 = 0;
                }
                pub fn inc(x: u64) -> u64 { x + 1 }
            }
        ));
        assert!(msg.contains("thread-local"), "{msg}");
    }

    #[test]
    fn pure_module_refcell_local_rejected() {
        let msg = pure_err(quote!(
            pub mod pure {
                pub fn inc(x: u64) -> u64 {
                    let c = std::cell::RefCell::new(x);
                    *c.borrow() + 1
                }
            }
        ));
        assert!(msg.contains("RefCell"), "{msg}");
    }

    #[test]
    fn pure_module_single_mut_param_accepted_with_descriptor() {
        // §2 single-field form (audit fix A(a)): exactly one &mut
        // parameter, ops derived from the checked body into a
        // summary descriptor beside the function.
        let m: syn::ItemMod = syn::parse2(quote!(
            pub mod pure {
                pub fn accumulate(out: &mut Next<u64>, v: u64) {
                    out.set(v + 1);
                }
                pub fn bump(slot: &mut Pending<u64>) {
                    if slot.valid() {
                        *slot.peek_mut() += 1;
                    }
                }
            }
        ))
        .expect("parse");
        let out = expand_pure(&m).expect("expansion ok").to_string();
        assert!(out.contains("__cl_summary_accumulate"), "{out}");
        assert!(out.contains("HelperOp :: Set"), "{out}");
        assert!(out.contains("__cl_summary_bump"), "{out}");
        assert!(out.contains("HelperOp :: PayloadWrite"), "{out}");
        assert!(out.contains("HelperOp :: ValidTest"), "{out}");
    }

    #[test]
    fn pure_module_two_mut_params_rejected() {
        let msg = pure_err(quote!(
            pub mod pure {
                pub fn f(a: &mut u64, b: &mut u64) { *a = *b; }
            }
        ));
        assert!(msg.contains("one `&mut`"), "{msg}");
    }

    #[test]
    fn pure_impl_accepted_with_descriptor() {
        let imp: ItemImpl = syn::parse2(quote!(
            impl Msg {
                pub fn decode(x: u64) -> u64 { x * 2 }
                pub fn accumulate(out: &mut Next<u64>, v: u64) {
                    out.set(Self::decode(v));
                }
            }
        ))
        .expect("parse");
        let out = expand_pure_impl(&imp, &PureCtx::default())
            .expect("expansion ok")
            .to_string();
        assert!(out.contains("__cl_summary_decode"), "{out}");
        assert!(out.contains("__cl_summary_accumulate"), "{out}");
        assert!(out.contains("HelperOp :: Set"), "{out}");
    }

    #[test]
    fn pure_impl_impure_body_rejected() {
        let imp: ItemImpl = syn::parse2(quote!(
            impl Msg {
                pub fn decode(x: u64) -> u64 {
                    static COUNTER: std::sync::atomic::AtomicU64 =
                        std::sync::atomic::AtomicU64::new(0);
                    x + 1
                }
            }
        ))
        .expect("parse");
        let msg = expand_pure_impl(&imp, &PureCtx::default())
            .err()
            .expect("expansion must fail")
            .to_string();
        assert!(msg.contains("static"), "{msg}");
    }

    #[test]
    fn pure_impl_mut_self_rejected() {
        let imp: ItemImpl = syn::parse2(quote!(
            impl Msg {
                pub fn bump(&mut self) {}
            }
        ))
        .expect("parse");
        let msg = expand_pure_impl(&imp, &PureCtx::default())
            .err()
            .expect("expansion must fail")
            .to_string();
        assert!(msg.contains("&mut self"), "{msg}");
    }

    #[test]
    fn pure_module_unsafe_rejected() {
        let msg = pure_err(quote!(
            pub mod pure {
                pub fn inc(x: u64) -> u64 { unsafe { x + 1 } }
            }
        ));
        assert!(msg.contains("unsafe"), "{msg}");
    }

    #[test]
    fn pure_module_clean_accepted() {
        let m: syn::ItemMod = syn::parse2(quote!(
            pub mod pure {
                pub fn inc(x: u64) -> u64 { double(x) + 1 }
                fn double(x: u64) -> u64 { x * 2 }
            }
        ))
        .expect("parse");
        expand_pure(&m).expect("expansion ok");
    }
}

// ============================ item entry points ============================
// Token-stream-in / token-stream-out wrappers used by the proc-macro
// shell (`ratchet-macros`). A future compiler driver would call the
// `expand_*` functions above on already-parsed items instead.

/// Expand a `#[cl_component]` struct item.
pub fn expand_component_item(item: TokenStream2) -> syn::Result<TokenStream2> {
    let comp: CompStruct = syn::parse2(item)?;
    expand_component(&comp)
}

/// Expand a `#[cl_impl]` impl-block item.
pub fn expand_impl_item(item: TokenStream2) -> syn::Result<TokenStream2> {
    let item_impl: ItemImpl = syn::parse2(item)?;
    expand_impl(&item_impl)
}

/// Expand a `#[cl_pure]` module or impl-block item.
pub fn expand_pure_item(item: TokenStream2) -> syn::Result<TokenStream2> {
    if let Ok(module) = syn::parse2::<syn::ItemMod>(item.clone()) {
        expand_pure(&module)
    } else if let Ok(imp) = syn::parse2::<ItemImpl>(item) {
        expand_pure_impl(&imp, &PureCtx::default())
    } else {
        Err(Error::new(
            proc_macro2::Span::call_site(),
            "#[cl_pure] applies to an inline module or an impl block, so every \
             function is macro-visible (§2)",
        ))
    }
}
