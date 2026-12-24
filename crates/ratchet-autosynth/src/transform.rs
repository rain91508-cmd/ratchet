//! Phase 1 source-to-source transformer: tier-3 non-synth CL
//! to synth CL, inspectable source out, obligations/delta
//! report beside it.
//!
//! Desugars: match guards (decision tree with a done-flag, so
//! arm bodies are never duplicated), `?` (match + early
//! return), let-else, or/`@`/nested/range/slice patterns,
//! `matches!`, `debug_assert!` (to `assert!`, ledgered),
//! `usize`/`isize` exact carriers, `char` carrier with a
//! validity obligation, index/`len()` casts at the carrier
//! boundary, and float (`f32`/`f64` -> `Bits<32>`/`Bits<64>`
//! plus registry-resolved stdlib helpers, RNE, NaN
//! canonicalization ledgered per site; see `float.rs`).
//! `#[latency]` method bodies are rewritten combinationally
//! (simulation stays exact) and their arithmetic ops resolve
//! through the registry at the annotated latency contract —
//! an exact unit entry or the opt-in comb+delay fallback,
//! else a named no-match error. Blackbox components and
//! `#[cfg(test)]` modules are left untouched: blackbox
//! bodies are the sim model, tests are not datapath.
//!
//! Named rejections (never silent): unsupported float
//! methods/casts (`%`, `sin`, 128-bit fcvt, untracked cast
//! sources), heap/dyn/fn-pointer/interior-mutability/statics (not
//! tier-3), recursion and data-dependent loops (bounded
//! unroll phase, opt-in `AutoConfig::unroll`; named errors
//! when disabled or unbounded), string values, `char::`
//! paths, or-patterns in binding position, `?` without an
//! Option/Result return.
//!
//! Known syntactic limits, ledgered as obligations where they
//! bite: transformed matches evaluate the scrutinee once into
//! a temp and re-read it per arm, so the scrutinee must be
//! `Copy` (the CL payload norm); `?` on `Result` assumes the
//! error type needs no `From` conversion; attribute token
//! contents (state defaults, contract predicates) are not
//! rewritten; comments are not preserved by syn.

use crate::census::{range_bound_is_const, while_is_bounded};
use crate::float::{
    collect_float_facts, parse_latency_attr, syn_ty, FTy, FloatFacts, FloatRewrite, SynTy,
};
use crate::registry::Throughput;
use crate::{
    AutoConfig, AutoError, AutoReport, BoundFact, BoundSource, CharCarrier, Location, UsizeCarrier,
};
use quote::{format_ident, quote, ToTokens};
use std::collections::HashMap;
use std::collections::HashSet;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};

#[derive(Debug)]
pub struct TransformOutput {
    pub source: String,
    pub report: AutoReport,
}

/// Emit the pre-narrow fault check for a bound fact: the
/// check runs *before* narrowing, and exceeding the bound
/// faults (default by ruling; saturate/drop would be an
/// opt-in ledgered delta, not implemented).
pub fn pre_narrow_check(fact: &BoundFact, value_expr: &str) -> String {
    let mut out = format!(
        "assert!(({}), \"autosynth bound-exceed fault: {} ({}) exceeds its {} bound\");",
        fact.predicate,
        fact.target,
        value_expr,
        fact.source.name()
    );
    if let Some(width) = fact.width {
        if width < 64 {
            out.push_str(&format!(
                "\nassert!(({value_expr} as u64) < (1u64 << {width}), \
                 \"autosynth bound-exceed fault: {} does not fit Bits<{width}>\");",
                fact.target
            ));
        }
    }
    out
}

/// Transform one source file. `file_name` is used in report
/// locations only.
pub fn transform_source(
    file_name: &str,
    source: &str,
    config: &AutoConfig,
) -> Result<TransformOutput, AutoError> {
    let mut file = syn::parse_file(source)
        .map_err(|e| AutoError::new("ParseError", e.to_string(), Location::new(file_name, 0, 0)))?;
    let mut report = AutoReport::default();

    // Registry substitution requests resolve first: no-match
    // is a named error before any rewriting.
    for request in &config.substitution_requests {
        config.registry.resolve_into(
            request,
            config.allow_comb_delay_fallback,
            Location::new(file_name, 0, 0),
            &mut report,
        )?;
    }
    // Bound-fact carry-over: config facts become obligations.
    for fact in &config.bound_facts {
        report.obligation(
            "narrowing-bound",
            Location::new(file_name, 0, 0),
            format!(
                "{}: `{}` from {}; pre-narrow fault check required before \
                 any narrowing{}; fault on exceed, never truncate",
                fact.target,
                fact.predicate,
                fact.source.name(),
                fact.width
                    .map(|w| format!(" to Bits<{w}>"))
                    .unwrap_or_default()
            ),
            Some(fact.source),
        );
    }

    // Pre-scan for named rejections.
    let mut scan = PreScan {
        file: file_name.to_string(),
        unroll_enabled: config.unroll.enabled,
        errors: Vec::new(),
        blackbox: blackbox_names(&file),
        fn_stack: Vec::new(),
        impl_stack: Vec::new(),
        defined: HashSet::new(),
        calls: Vec::new(),
        skip_depth: 0,
    };
    scan.visit_file(&file);
    let mut errors = scan.errors;
    if !config.unroll.enabled {
        errors.extend(recursion_errors(&scan.defined, &scan.calls, file_name));
    }
    if !errors.is_empty() {
        let first = errors[0].clone();
        let rest: Vec<String> = errors[1..].iter().take(4).map(|e| e.to_string()).collect();
        return Err(AutoError::new(
            &first.name,
            if rest.is_empty() {
                first.message.clone()
            } else {
                format!(
                    "{} (and {} more: {})",
                    first.message,
                    errors.len() - 1,
                    rest.join("; ")
                )
            },
            first.location,
        ));
    }

    // Bounded unroll (opt-in): loops to bounded `for`,
    // recursion to clone chains, before narrowing so the
    // range analysis sees the acyclic bounded form.
    if config.unroll.enabled {
        crate::unroll::apply_unroll(
            file_name,
            &mut file,
            &config.unroll,
            &config.bound_facts,
            &mut report,
        )?;
    }

    // Auto-narrow (opt-in): analyze the original source,
    // ledger every site + obligation + rung, then rewrite
    // narrowed carriers before the main desugar pass (reads
    // widen to u64, arithmetic stays wide, writes carry
    // the pre-narrow check on the wide value).
    if config.narrow.enabled {
        let mut narrow_config = config.narrow.clone();
        narrow_config
            .bound_facts
            .extend(config.bound_facts.iter().cloned());
        let analysis = crate::narrow::analyze_file(file_name, &file, &narrow_config);
        for site in &analysis.sites {
            report.site(
                if site.rung == crate::narrow::Rung::KeepWide {
                    "narrow-keep-wide"
                } else {
                    "narrow-site"
                },
                site.location.clone(),
                format!(
                    "{} {} proven {} obligated {} width {} rung {} rewritten {} — {}{}",
                    site.name,
                    site.kind.name(),
                    site.proven,
                    site.obligated,
                    site.width
                        .as_ref()
                        .map(|w| format!("Bits<{w}>"))
                        .unwrap_or_else(|| "-".into()),
                    site.rung.name(),
                    site.rewritten,
                    site.reason,
                    site.rewrite_reason
                        .as_ref()
                        .map(|r| format!("; rewrite: {r}"))
                        .unwrap_or_default(),
                ),
            );
            if site.rung != crate::narrow::Rung::KeepWide {
                report.obligation(
                    "narrowing-obligation",
                    site.location.clone(),
                    format!(
                        "{}: rung {}; {}",
                        site.name,
                        site.rung.name(),
                        site.formal_obligation.clone().unwrap_or_default()
                    ),
                    None,
                );
            }
            if site.rung == crate::narrow::Rung::Saturate {
                report.delta(format!(
                    "saturate opt-in at {}: writes clamp to the narrowed width                      instead of faulting on bound-exceed",
                    site.name
                ));
            }
        }
        let outcome = crate::narrow::apply_narrow(&mut file, &analysis, &narrow_config);
        if !outcome.w_generics.is_empty() {
            report.delta(format!(
                "symbolic narrowing widths are W_<PARAM> const generics on the owner                  ({}); callers supply them and construct asserts capacity —                  Bits<{{clog2(PARAM)}}> is not stable Rust",
                outcome.w_generics.join(", ")
            ));
        }
        for assert in &outcome.construct_asserts {
            report.obligation(
                "narrowing-width-capacity",
                Location::new(file_name, 0, 0),
                assert.clone(),
                None,
            );
        }
        if outcome.checks_inserted > 0 {
            report.delta(format!(
                "{} pre-narrow check(s) inserted on wide values before truncation;                  bound-exceed faults, never wraps",
                outcome.checks_inserted
            ));
        }
        report.narrowing = analysis.sites.clone();
    }

    let usize_consts = collect_usize_consts(&file);
    let float_facts = collect_float_facts(&file, &blackbox_names(&file));
    let mut transformer = Transformer {
        usize_consts,
        file: file_name.to_string(),
        config: config.clone(),
        report,
        errors: Vec::new(),
        return_stack: Vec::new(),
        counter: 0,
        blackbox: blackbox_names(&file),
        saw_usize: false,
        saw_char: false,
        saw_result: false,
        float_facts,
        scopes: Vec::new(),
        impl_stack: Vec::new(),
        expected: None,
        return_ty_stack: Vec::new(),
        latency_stack: Vec::new(),
        saw_float: false,
        in_attribute: false,
    };
    transformer.visit_file_mut(&mut file);
    if !transformer.errors.is_empty() {
        return Err(transformer.errors.remove(0));
    }
    let mut report = transformer.report;
    if transformer.saw_usize {
        report.delta(
            "usize/isize carrier change is API-visible at pub fields/signatures: \
             callers pass u64/i64; index and len() sites cast at the boundary",
        );
        if config.assume_usize_64 {
            report.obligation(
                "usize-width-assumption",
                Location::new(file_name, 0, 0),
                "usize -> u64 exactness assumes a 64-bit target usize",
                None,
            );
        }
        if config.usize_carrier == UsizeCarrier::Bits64 {
            report.warn(
                "Bits<64> carrier: arithmetic wraps where plain usize faults \
                 (overflow pin); every arithmetic site needs a bound obligation",
            );
            report.delta(
                "Bits<64> carrier wraps on overflow; plain-integer fault \
                 semantics preserved only where a bound obligation discharges",
            );
        }
    }
    if transformer.saw_char {
        report.delta(
            "char carrier is the Unicode scalar value in u32/Bits<32>; \
             Unicode property methods are not translated (named reject at use)",
        );
    }
    if transformer.saw_float {
        report.delta(
            "float carrier change is API-visible at pub fields/signatures: \
             callers pass Bits<32>/Bits<64> IEEE patterns; arithmetic is \
             RNE (rm=0) with NaN results canonicalized (ledgered per \
             site) and exception flags discarded (unobservable in Rust)",
        );
        report.obligation(
            "float-stdlib-dependency",
            Location::new(file_name, 0, 0),
            "transformed float code calls ratchet_stdlib fp_addmul/\
             fp_divsqrt/fp_foundation helpers and spells Bits<32>/\
             Bits<64> unqualified: the output crate must depend on \
             ratchet-stdlib and have ratchet::Bits in scope",
            None,
        );
        if !transformer.blackbox.is_empty() {
            report.obligation(
                "float-blackbox-boundary",
                Location::new(file_name, 0, 0),
                "blackbox components keep f32/f64 storage; values crossing \
                 into transformed code must be converted with \
                 to_bits/from_bits at the boundary by hand",
                None,
            );
        }
    }
    if transformer.saw_result {
        report.obligation(
            "result-emitter-hole",
            Location::new(file_name, 0, 0),
            "Result<T, E> carrier unchanged by Phase 1; SV emitter Result \
             lowering is a separate named hole",
            None,
        );
    }
    report.delta("comments are not preserved in transformed output (syn)");
    Ok(TransformOutput {
        source: format_file(&file),
        report,
    })
}

/// Names of `const NAME: usize` declarations (const generics,
/// item/associated consts). Value-position uses of these are
/// usize-domain and cast to the u64 carrier; bool consts with
/// screaming names are not in the set.
fn collect_usize_consts(file: &syn::File) -> HashSet<String> {
    struct Collect(HashSet<String>);
    impl<'ast> Visit<'ast> for Collect {
        fn visit_generic_param(&mut self, node: &'ast syn::GenericParam) {
            if let syn::GenericParam::Const(c) = node {
                if type_head(&c.ty).as_deref() == Some("usize") {
                    self.0.insert(c.ident.to_string());
                }
            }
            visit::visit_generic_param(self, node);
        }
        fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
            if type_head(&node.ty).as_deref() == Some("usize") {
                self.0.insert(node.ident.to_string());
            }
            visit::visit_item_const(self, node);
        }
        fn visit_trait_item_const(&mut self, node: &'ast syn::TraitItemConst) {
            if type_head(&node.ty).as_deref() == Some("usize") {
                self.0.insert(node.ident.to_string());
            }
            visit::visit_trait_item_const(self, node);
        }
        fn visit_impl_item_const(&mut self, node: &'ast syn::ImplItemConst) {
            if type_head(&node.ty).as_deref() == Some("usize") {
                self.0.insert(node.ident.to_string());
            }
            visit::visit_impl_item_const(self, node);
        }
    }
    let mut collect = Collect(HashSet::new());
    collect.visit_file(file);
    collect.0
}

fn blackbox_names(file: &syn::File) -> HashSet<String> {
    let mut names = HashSet::new();
    for item in &file.items {
        if let syn::Item::Struct(s) = item {
            for attr in &s.attrs {
                if attr.path().is_ident("cl_component")
                    && attr.to_token_stream().to_string().contains("blackbox")
                {
                    names.insert(s.ident.to_string());
                }
            }
        }
    }
    names
}

fn is_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs
        .iter()
        .any(|a| a.path().is_ident("cfg") && a.to_token_stream().to_string().contains("test"))
}

pub(crate) fn type_head(ty: &syn::Type) -> Option<String> {
    if let syn::Type::Path(p) = ty {
        p.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

const HEAP_TYPES: &[&str] = &[
    "Vec",
    "String",
    "Box",
    "HashMap",
    "HashSet",
    "BTreeMap",
    "BTreeSet",
    "VecDeque",
    "Rc",
    "Arc",
    "Cow",
    "LinkedList",
    "BinaryHeap",
];
const INTERIOR_TYPES: &[&str] = &[
    "RefCell",
    "Cell",
    "UnsafeCell",
    "OnceCell",
    "Mutex",
    "RwLock",
    "AtomicBool",
    "AtomicU64",
    "AtomicUsize",
];
const FROZEN_VEC_INNER: &[&str] = &[
    "Pending",
    "PendingBatch",
    "Next",
    "Caller",
    "LatencyCaller",
    "ContractCaller",
    "CompHandle",
];

// ---------- pre-scan: named rejections ----------

struct PreScan {
    file: String,
    unroll_enabled: bool,
    errors: Vec<AutoError>,
    blackbox: HashSet<String>,
    fn_stack: Vec<String>,
    impl_stack: Vec<String>,
    defined: HashSet<String>,
    calls: Vec<(String, String, Location)>,
    skip_depth: usize,
}

impl PreScan {
    fn err(&mut self, name: &str, span: proc_macro2::Span, message: String) {
        if self.skip_depth == 0 {
            self.errors.push(AutoError::new(
                name,
                message,
                Location::from_span(&self.file, span),
            ));
        }
    }
    fn in_construct(&self) -> bool {
        self.fn_stack.last().is_some_and(|n| n == "construct")
    }
}

impl<'ast> Visit<'ast> for PreScan {
    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        if node.path().is_ident("doc") {
            return;
        }
        visit::visit_attribute(self, node);
    }

    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit::visit_item_mod(self, node);
            self.skip_depth -= 1;
        } else {
            visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if self.blackbox.contains(&node.ident.to_string()) {
            self.skip_depth += 1;
            visit::visit_item_struct(self, node);
            self.skip_depth -= 1;
        } else {
            visit::visit_item_struct(self, node);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let blackbox = type_head(&node.self_ty).is_some_and(|n| self.blackbox.contains(&n));
        self.impl_stack
            .push(type_head(&node.self_ty).unwrap_or_default());
        if blackbox {
            self.skip_depth += 1;
            visit::visit_item_impl(self, node);
            self.skip_depth -= 1;
        } else {
            visit::visit_item_impl(self, node);
        }
        self.impl_stack.pop();
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        // #[latency] bodies are rewritten combinationally in
        // the float phase, so they are scanned like any body.
        let name = match self.impl_stack.last() {
            Some(ty) if !ty.is_empty() => format!("{ty}::{}", node.sig.ident),
            _ => node.sig.ident.to_string(),
        };
        self.defined.insert(name.clone());
        self.fn_stack.push(name);
        visit::visit_impl_item_fn(self, node);
        self.fn_stack.pop();
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit::visit_item_fn(self, node);
            self.skip_depth -= 1;
            return;
        }
        let name = node.sig.ident.to_string();
        self.defined.insert(name.clone());
        self.fn_stack.push(name);
        visit::visit_item_fn(self, node);
        self.fn_stack.pop();
    }

    fn visit_type(&mut self, node: &'ast syn::Type) {
        if self.skip_depth > 0 {
            return;
        }
        match node {
            syn::Type::TraitObject(_) => self.err(
                "DynNotTier3",
                syn::spanned::Spanned::span(node),
                "dyn trait object is not tier-3 CL; defunctionalization is \
                 out of scope — use a Caller/contract caller or an enum"
                    .to_string(),
            ),
            syn::Type::BareFn(_) => self.err(
                "FnPointerNotTier3",
                syn::spanned::Spanned::span(node),
                "fn-pointer type is not tier-3 CL; use a caller field".to_string(),
            ),
            syn::Type::Path(p) => {
                if let Some(seg) = p.path.segments.last() {
                    let name = seg.ident.to_string();
                    match name.as_str() {
                        "Vec" if !self.in_construct() => {
                            let inner = vec_inner_head(node);
                            let frozen = inner
                                .as_deref()
                                .is_some_and(|i| FROZEN_VEC_INNER.contains(&i));
                            if !frozen {
                                self.err(
                                    "HeapNotTier3",
                                    seg.ident.span(),
                                    "Vec storage is dynamic-size, not tier-3 CL; \
                                     use a fixed array + count or PendingBatch"
                                        .to_string(),
                                );
                            }
                        }
                        _ if HEAP_TYPES.contains(&name.as_str()) && !self.in_construct() => self
                            .err(
                                "HeapNotTier3",
                                seg.ident.span(),
                                format!(
                                    "{name} is dynamic-size/heap, not tier-3 CL; \
                                     fixed-size storage only"
                                ),
                            ),
                        _ if INTERIOR_TYPES.contains(&name.as_str()) => self.err(
                            "InteriorMutabilityNotTier3",
                            seg.ident.span(),
                            format!(
                                "{name} hides mutation from summaries; use a \
                                 state/pending/next field"
                            ),
                        ),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        visit::visit_type(self, node);
    }

    fn visit_expr_lit(&mut self, node: &'ast syn::ExprLit) {
        match &node.lit {
            syn::Lit::Str(_)
                if !self.in_construct()
                    && !self
                        .fn_stack
                        .last()
                        .is_some_and(|f| f.ends_with("::declare_schedule")) =>
            {
                self.err(
                    "StringNotTier3",
                    node.lit.span(),
                    "string value is not tier-3 CL (assert/panic messages ride \
                     macro tokens and are fine; construct/schedule names are \
                     elaboration)"
                        .to_string(),
                )
            }
            _ => {}
        }
        visit::visit_expr_lit(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        let segs: Vec<String> = node
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        if segs.len() >= 2 && segs[segs.len() - 2] == "char" {
            self.err(
                "CharPathUnsupported",
                node.path.segments.last().unwrap().ident.span(),
                "char:: associated items have no u32-carrier equivalent; \
                 spell the scalar bound explicitly"
                    .to_string(),
            );
        }
        visit::visit_expr_path(self, node);
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        if self.unroll_enabled {
            visit::visit_expr_loop(self, node);
            return;
        }
        self.err(
            "DataDependentLoopLaterPhase",
            node.loop_token.span,
            "unbounded `loop`: enable bounded unroll (AutoConfig::unroll) \
             with an iteration bound, or spell a bounded while/for"
                .to_string(),
        );
        visit::visit_expr_loop(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if !self.unroll_enabled && !while_is_bounded(&node.cond) {
            self.err(
                "DataDependentLoopLaterPhase",
                node.while_token.span,
                "`while` without a comparison bound: enable bounded unroll \
                 (AutoConfig::unroll) with an iteration bound, or use a \
                 state machine + counter, not a loop)"
                    .to_string(),
            );
        }
        visit::visit_expr_while(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if let syn::Expr::Range(r) = &*node.expr {
            let start_ok = r.start.as_deref().map(range_bound_is_const).unwrap_or(true);
            let end_ok = r.end.as_deref().map(range_bound_is_const).unwrap_or(false);
            if !self.unroll_enabled && (!start_ok || !end_ok) {
                self.err(
                    "DataDependentLoopLaterPhase",
                    node.for_token.span,
                    "data-dependent `for` range bound: enable bounded unroll \
                     (AutoConfig::unroll) with an iteration bound, or spell \
                     a const range, fixed array, or batch view"
                        .to_string(),
                );
            }
        }
        visit::visit_expr_for_loop(self, node);
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        self.err(
            "StaticNotTier3",
            node.ident.span(),
            "static/global is not tier-3 CL; use a state field".to_string(),
        );
        visit::visit_item_static(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(seg) = node.path.segments.last() {
            let name = seg.ident.to_string();
            if [
                "format",
                "vec",
                "println",
                "eprintln",
                "print",
                "eprint",
                "todo",
                "unimplemented",
            ]
            .contains(&name.as_str())
                && !self.in_construct()
            {
                self.err(
                    "MacroNotTier3",
                    seg.ident.span(),
                    format!("{name}! is not tier-3 CL"),
                );
            }
        }
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if let syn::Expr::Path(p) = &*node.func {
            if let Some(seg) = p.path.segments.last() {
                if let Some(caller) = self.fn_stack.last() {
                    if self.skip_depth == 0 {
                        let segs: Vec<String> = p
                            .path
                            .segments
                            .iter()
                            .map(|s| s.ident.to_string())
                            .collect();
                        let callee = if segs.len() >= 2 {
                            let owner = if segs[segs.len() - 2] == "Self" {
                                self.impl_stack.last().cloned().unwrap_or_default()
                            } else {
                                segs[segs.len() - 2].clone()
                            };
                            format!("{owner}::{}", seg.ident)
                        } else {
                            seg.ident.to_string()
                        };
                        self.calls.push((
                            caller.clone(),
                            callee,
                            Location::from_span(&self.file, seg.ident.span()),
                        ));
                    }
                }
            }
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        if let syn::Expr::Path(p) = &*node.receiver {
            if p.path.is_ident("self") {
                if let Some(caller) = self.fn_stack.last() {
                    if self.skip_depth == 0 {
                        let callee = match self.impl_stack.last() {
                            Some(ty) if !ty.is_empty() => {
                                format!("{ty}::{}", node.method)
                            }
                            _ => node.method.to_string(),
                        };
                        self.calls.push((
                            caller.clone(),
                            callee,
                            Location::from_span(&self.file, node.method.span()),
                        ));
                    }
                }
            }
        }
        visit::visit_expr_method_call(self, node);
    }
}

fn vec_inner_head(ty: &syn::Type) -> Option<String> {
    if let syn::Type::Path(p) = ty {
        if let Some(seg) = p.path.segments.last() {
            if seg.ident == "Vec" {
                if let syn::PathArguments::AngleBracketed(args) = &seg.arguments {
                    for arg in &args.args {
                        if let syn::GenericArgument::Type(inner) = arg {
                            return type_head(inner);
                        }
                    }
                }
            }
        }
    }
    None
}

fn recursion_errors(
    defined: &HashSet<String>,
    calls: &[(String, String, Location)],
    _file: &str,
) -> Vec<AutoError> {
    use std::collections::{BTreeSet, HashMap};
    let mut graph: HashMap<String, BTreeSet<String>> = HashMap::new();
    for (caller, callee, _) in calls {
        if defined.contains(callee) {
            graph
                .entry(caller.clone())
                .or_default()
                .insert(callee.clone());
        }
    }
    fn reaches(graph: &HashMap<String, BTreeSet<String>>, from: &str, to: &str) -> bool {
        let mut seen: HashSet<String> = HashSet::new();
        let mut stack = vec![from.to_string()];
        while let Some(n) = stack.pop() {
            if n == to {
                return true;
            }
            if seen.insert(n.clone()) {
                if let Some(next) = graph.get(&n) {
                    stack.extend(next.iter().cloned());
                }
            }
        }
        false
    }
    let mut errors = Vec::new();
    let mut reported: HashSet<String> = HashSet::new();
    for (caller, callee, loc) in calls {
        if defined.contains(callee)
            && reaches(&graph, callee, caller)
            && reported.insert(caller.clone())
        {
            errors.push(AutoError::new(
                "RecursionLaterPhase",
                format!(
                    "recursion cycle through `{caller}` -> `{callee}`: enable bounded \
                     unroll (AutoConfig::unroll) with a depth bound; cycle-exact \
                     combinational translation cannot unroll unbounded recursion"
                ),
                loc.clone(),
            ));
        }
    }
    errors
}

// ---------- transformer ----------

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ReturnKind {
    Option,
    Result,
    Other,
    Unknown,
}

pub(crate) struct Transformer {
    pub(crate) usize_consts: HashSet<String>,
    pub(crate) file: String,
    pub(crate) config: AutoConfig,
    pub(crate) report: AutoReport,
    pub(crate) errors: Vec<AutoError>,
    pub(crate) return_stack: Vec<ReturnKind>,
    pub(crate) counter: usize,
    pub(crate) blackbox: HashSet<String>,
    pub(crate) saw_usize: bool,
    pub(crate) saw_char: bool,
    pub(crate) saw_result: bool,
    pub(crate) float_facts: FloatFacts,
    pub(crate) scopes: Vec<HashMap<String, SynTy>>,
    pub(crate) impl_stack: Vec<String>,
    pub(crate) expected: Option<SynTy>,
    pub(crate) return_ty_stack: Vec<Option<SynTy>>,
    pub(crate) latency_stack: Vec<Option<(u32, Throughput)>>,
    pub(crate) saw_float: bool,
    pub(crate) in_attribute: bool,
}

impl Transformer {
    pub(crate) fn loc(&self, span: proc_macro2::Span) -> Location {
        Location::from_span(&self.file, span)
    }
    pub(crate) fn fresh(&mut self, base: &str) -> syn::Ident {
        self.counter += 1;
        format_ident!("__autosynth_{base}{}", self.counter)
    }
    pub(crate) fn error(&mut self, name: &str, span: proc_macro2::Span, message: String) {
        let loc = self.loc(span);
        self.errors.push(AutoError::new(name, message, loc));
    }

    fn usize_type(&self) -> syn::Type {
        match self.config.usize_carrier {
            UsizeCarrier::U64 => syn::parse_quote!(u64),
            UsizeCarrier::Bits64 => syn::parse_quote!(Bits<64>),
        }
    }
    fn char_type(&self) -> syn::Type {
        match self.config.char_carrier {
            CharCarrier::U32 => syn::parse_quote!(u32),
            CharCarrier::Bits32 => syn::parse_quote!(Bits<32>),
        }
    }

    /// Rewrite expression arguments inside assert/panic macro
    /// tokens (index/len/carrier casts apply there too).
    /// Format strings are literals and pass through.
    fn rewrite_macro_tokens(&mut self, mac: &mut syn::Macro) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if !["assert", "debug_assert", "panic", "assert_eq", "assert_ne"].contains(&name.as_str()) {
            return;
        }
        use syn::parse::Parser;
        let tokens = mac.tokens.clone();
        if let Ok(mut exprs) =
            syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
                .parse2(tokens)
        {
            for expr in exprs.iter_mut() {
                self.visit_expr_mut(expr);
            }
            mac.tokens = exprs.to_token_stream();
        }
    }

    fn return_kind(sig: &syn::Signature) -> ReturnKind {
        match &sig.output {
            syn::ReturnType::Type(_, ty) => match type_head(ty).as_deref() {
                Some("Option") => ReturnKind::Option,
                Some("Result") => ReturnKind::Result,
                _ => ReturnKind::Other,
            },
            syn::ReturnType::Default => ReturnKind::Other,
        }
    }

    /// Desugar composite/`@` parameter patterns into a temp
    /// parameter plus binding statements for the body head.
    fn param_bindings(&mut self, sig: &mut syn::Signature) -> Vec<syn::Stmt> {
        let mut stmts = Vec::new();
        for input in sig.inputs.iter_mut() {
            if let syn::FnArg::Typed(pt) = input {
                if pat_needs_desugar(&pt.pat) {
                    if contains_or_pat(&pt.pat) {
                        self.error(
                            "OrPatternInBindingPosition",
                            syn::spanned::Spanned::span(&*pt.pat),
                            "or-pattern in parameter position has no single \
                             binding extraction; match on the parameter instead"
                                .to_string(),
                        );
                        continue;
                    }
                    let temp = self.fresh("arg");
                    let pat = std::mem::replace(
                        &mut *pt.pat,
                        syn::Pat::Ident(syn::PatIdent {
                            attrs: Vec::new(),
                            by_ref: None,
                            mutability: None,
                            ident: temp.clone(),
                            subpat: None,
                        }),
                    );
                    let scrut: syn::Expr = syn::parse_quote!(#temp);
                    stmts.extend(self.pat_bindings(&pat, &scrut));
                    self.report.site(
                        "param-pattern",
                        self.loc(syn::spanned::Spanned::span(&pat)),
                        "parameter pattern desugared to temp + bindings",
                    );
                }
            }
        }
        stmts
    }

    /// Visit a function: register parameter/return types for
    /// float tracking before attributes (contracts may mention
    /// parameters), then signature and body.
    fn visit_fn(
        &mut self,
        attrs: &mut [syn::Attribute],
        sig: &mut syn::Signature,
        block: Option<&mut syn::Block>,
    ) {
        let kind = Self::return_kind(sig);
        self.return_stack.push(kind);
        let return_ty = match &sig.output {
            syn::ReturnType::Type(_, ty) => Some(syn_ty(ty, &self.float_facts.aliases)),
            syn::ReturnType::Default => None,
        };
        self.return_ty_stack.push(return_ty);
        self.scopes.push(HashMap::new());
        for input in sig.inputs.iter() {
            if let syn::FnArg::Typed(pt) = input {
                let ty = syn_ty(&pt.ty, &self.float_facts.aliases);
                self.register_pat(&pt.pat, Some(&ty));
            }
        }
        for attr in attrs.iter_mut() {
            self.visit_attribute_mut(attr);
        }
        self.visit_signature_mut(sig);
        let bindings = self.param_bindings(sig);
        if let Some(block) = block {
            // The body tail has the return type as context
            // (float literal width inference).
            self.expected = self.return_ty_stack.last().cloned().flatten();
            self.visit_block_mut(block);
            if !bindings.is_empty() {
                let mut stmts = bindings;
                stmts.append(&mut block.stmts);
                block.stmts = stmts;
            }
        }
        self.scopes.pop();
        self.return_ty_stack.pop();
        self.return_stack.pop();
    }
    /// Visit expression children with float type context:
    /// the expected type propagates to positions Rust
    /// inference would use (binary operands, cast source,
    /// method/call arguments, struct fields, tuple/array
    /// elements, branches, return), and is cleared elsewhere
    /// so an unsuffixed literal elsewhere defaults to f64
    /// with an obligation.
    fn visit_expr_children(
        &mut self,
        node: &mut syn::Expr,
        float_rewrite: &FloatRewrite,
        expected: &Option<SynTy>,
    ) {
        match node {
            syn::Expr::Assign(a) => {
                let right_exp = self.infer(&a.left);
                self.visit_expr_mut(&mut a.left);
                self.expected = right_exp;
                self.visit_expr_mut(&mut a.right);
                self.expected = None;
            }
            syn::Expr::Binary(b) => {
                let (left_exp, right_exp) = match float_rewrite {
                    FloatRewrite::Binary { fty, compound, .. } => {
                        if *compound {
                            (None, Some(SynTy::Float(*fty)))
                        } else {
                            (Some(SynTy::Float(*fty)), Some(SynTy::Float(*fty)))
                        }
                    }
                    FloatRewrite::Compare { fty, .. } => {
                        (Some(SynTy::Float(*fty)), Some(SynTy::Float(*fty)))
                    }
                    _ => (None, None),
                };
                self.expected = left_exp;
                self.visit_expr_mut(&mut b.left);
                self.expected = right_exp;
                self.visit_expr_mut(&mut b.right);
                self.expected = None;
            }
            syn::Expr::Unary(u) => {
                self.expected = match float_rewrite {
                    FloatRewrite::Neg { fty } => Some(SynTy::Float(*fty)),
                    _ if matches!(u.op, syn::UnOp::Deref(_)) => expected.clone(),
                    _ => None,
                };
                self.visit_expr_mut(&mut u.expr);
                self.expected = None;
            }
            syn::Expr::Paren(p) => {
                self.expected = expected.clone();
                self.visit_expr_mut(&mut p.expr);
                self.expected = None;
            }
            syn::Expr::Group(g) => {
                self.expected = expected.clone();
                self.visit_expr_mut(&mut g.expr);
                self.expected = None;
            }
            syn::Expr::Reference(r) => {
                self.expected = expected.clone();
                self.visit_expr_mut(&mut r.expr);
                self.expected = None;
            }
            syn::Expr::Cast(cast) => {
                self.expected = match float_rewrite {
                    FloatRewrite::CastFloatToFloat { from, .. }
                    | FloatRewrite::CastFloatToInt { from, .. } => Some(SynTy::Float(*from)),
                    _ => None,
                };
                self.visit_expr_mut(&mut cast.expr);
                self.expected = None;
                // The target type itself rewrites (f64 ->
                // Bits<64>) unless the float rewrite consumed
                // the cast; apply_float replaces the node, so
                // visiting the type here is harmless either
                // way except for site counting — skip it when
                // a float cast rewrite applies.
                if matches!(float_rewrite, FloatRewrite::None) {
                    self.visit_type_mut(&mut cast.ty);
                }
            }
            syn::Expr::MethodCall(call) => {
                let method = call.method.to_string();
                self.expected = match float_rewrite {
                    FloatRewrite::Method { fty, .. } => Some(SynTy::Float(*fty)),
                    _ => None,
                };
                self.visit_expr_mut(&mut call.receiver);
                self.expected = None;
                let sig_args = self
                    .float_facts
                    .fn_sigs
                    .get(&method)
                    .map(|(args, _)| args.clone());
                for (i, arg) in call.args.iter_mut().enumerate() {
                    self.expected = match float_rewrite {
                        FloatRewrite::Method { name, fty }
                            if matches!(name.as_str(), "min" | "max") =>
                        {
                            Some(SynTy::Float(*fty))
                        }
                        _ => sig_args
                            .as_ref()
                            .and_then(|args| args.get(i).cloned().flatten()),
                    };
                    self.visit_expr_mut(arg);
                    self.expected = None;
                }
            }
            syn::Expr::Call(call) => {
                self.visit_expr_mut(&mut call.func);
                let sig_args = match &*call.func {
                    syn::Expr::Path(p) => p
                        .path
                        .segments
                        .last()
                        .and_then(|seg| self.float_facts.fn_sigs.get(&seg.ident.to_string()))
                        .map(|(args, _)| args.clone()),
                    _ => None,
                };
                for (i, arg) in call.args.iter_mut().enumerate() {
                    self.expected = match float_rewrite {
                        FloatRewrite::AssocCall { name, fty }
                            if matches!(name.as_str(), "min" | "max" | "sqrt" | "abs") =>
                        {
                            Some(SynTy::Float(*fty))
                        }
                        _ => sig_args
                            .as_ref()
                            .and_then(|args| args.get(i).cloned().flatten()),
                    };
                    self.visit_expr_mut(arg);
                    self.expected = None;
                }
            }
            syn::Expr::Struct(s) => {
                let owner = s
                    .path
                    .segments
                    .last()
                    .map(|seg| seg.ident.to_string())
                    .unwrap_or_default();
                for field in s.fields.iter_mut() {
                    let member = match &field.member {
                        syn::Member::Named(ident) => Some(ident.to_string()),
                        syn::Member::Unnamed(_) => None,
                    };
                    self.expected = member.and_then(|m| {
                        self.float_facts
                            .struct_fields
                            .get(&(owner.clone(), m))
                            .cloned()
                    });
                    self.visit_expr_mut(&mut field.expr);
                    self.expected = None;
                }
                if let Some(rest) = &mut s.rest {
                    self.visit_expr_mut(rest);
                }
            }
            syn::Expr::Tuple(t) => {
                let elems = match expected {
                    Some(SynTy::Tuple(elems)) => Some(elems.clone()),
                    _ => None,
                };
                for (i, elem) in t.elems.iter_mut().enumerate() {
                    self.expected = elems.as_ref().and_then(|e| e.get(i).cloned());
                    self.visit_expr_mut(elem);
                    self.expected = None;
                }
            }
            syn::Expr::Array(a) => {
                let elem = match expected {
                    Some(SynTy::Array(elem)) => Some((**elem).clone()),
                    _ => None,
                };
                for e in a.elems.iter_mut() {
                    self.expected = elem.clone();
                    self.visit_expr_mut(e);
                    self.expected = None;
                }
            }
            syn::Expr::Repeat(r) => {
                let elem = match expected {
                    Some(SynTy::Array(elem)) => Some((**elem).clone()),
                    _ => None,
                };
                self.expected = elem;
                self.visit_expr_mut(&mut r.expr);
                self.expected = None;
                // Length is an elaboration expression.
            }
            syn::Expr::If(i) => {
                self.visit_expr_mut(&mut i.cond);
                self.expected = expected.clone();
                self.visit_block_mut(&mut i.then_branch);
                if let Some((_, else_branch)) = &mut i.else_branch {
                    self.expected = expected.clone();
                    self.visit_expr_mut(else_branch);
                    self.expected = None;
                }
            }
            syn::Expr::Match(m) => {
                let scrut_ty = self.infer(&m.expr);
                self.visit_expr_mut(&mut m.expr);
                for arm in m.arms.iter_mut() {
                    self.scopes.push(HashMap::new());
                    self.register_pat(&arm.pat, scrut_ty.as_ref());
                    self.visit_pat_mut(&mut arm.pat);
                    if let Some((_, guard)) = &mut arm.guard {
                        self.visit_expr_mut(guard);
                    }
                    self.expected = expected.clone();
                    self.visit_expr_mut(&mut arm.body);
                    self.expected = None;
                    self.scopes.pop();
                }
            }
            syn::Expr::Block(b) => {
                self.expected = expected.clone();
                self.visit_block_mut(&mut b.block);
            }
            syn::Expr::Return(r) => {
                if let Some(expr) = &mut r.expr {
                    self.expected = self.return_ty_stack.last().cloned().flatten();
                    self.visit_expr_mut(expr);
                    self.expected = None;
                }
            }
            syn::Expr::Try(t) => {
                self.visit_expr_mut(&mut t.expr);
            }
            syn::Expr::Await(a) => {
                self.expected = expected.clone();
                self.visit_expr_mut(&mut a.base);
                self.expected = None;
            }
            _ => {
                visit_mut::visit_expr_mut(self, node);
            }
        }
    }
}

fn pat_needs_desugar(pat: &syn::Pat) -> bool {
    // Simple variant/tuple/struct patterns are already synth;
    // desugar only or/@/range/slice and composite patterns
    // nested inside a composite pattern.
    fn is_composite(pat: &syn::Pat) -> bool {
        matches!(
            pat,
            syn::Pat::Tuple(_)
                | syn::Pat::TupleStruct(_)
                | syn::Pat::Struct(_)
                | syn::Pat::Slice(_)
                | syn::Pat::Or(_)
                | syn::Pat::Range(_)
        )
    }
    match pat {
        syn::Pat::Or(_) | syn::Pat::Range(_) | syn::Pat::Slice(_) => true,
        syn::Pat::Ident(id) => id.subpat.is_some(),
        syn::Pat::Tuple(t) => t
            .elems
            .iter()
            .any(|e| is_composite(e) || pat_needs_desugar(e)),
        syn::Pat::TupleStruct(t) => t
            .elems
            .iter()
            .any(|e| is_composite(e) || pat_needs_desugar(e)),
        syn::Pat::Struct(st) => st
            .fields
            .iter()
            .any(|f| is_composite(&f.pat) || pat_needs_desugar(&f.pat)),
        syn::Pat::Reference(r) => pat_needs_desugar(&r.pat),
        syn::Pat::Paren(p) => pat_needs_desugar(&p.pat),
        syn::Pat::Type(t) => pat_needs_desugar(&t.pat),
        _ => false,
    }
}

fn contains_or_pat(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Or(_) => true,
        syn::Pat::Tuple(t) => t.elems.iter().any(contains_or_pat),
        syn::Pat::TupleStruct(t) => t.elems.iter().any(contains_or_pat),
        syn::Pat::Struct(s) => s.fields.iter().any(|f| contains_or_pat(&f.pat)),
        syn::Pat::Slice(s) => s.elems.iter().any(contains_or_pat),
        syn::Pat::Ident(id) => id.subpat.as_ref().is_some_and(|(_, p)| contains_or_pat(p)),
        syn::Pat::Reference(r) => contains_or_pat(&r.pat),
        syn::Pat::Paren(p) => contains_or_pat(&p.pat),
        syn::Pat::Type(t) => contains_or_pat(&t.pat),
        _ => false,
    }
}

fn match_needs_desugar(m: &syn::ExprMatch) -> bool {
    m.arms.iter().any(|arm| {
        arm.guard.is_some() || pat_needs_desugar(&arm.pat) || matches!(arm.pat, syn::Pat::Range(_))
    })
}

impl VisitMut for Transformer {
    fn visit_item_mod_mut(&mut self, node: &mut syn::ItemMod) {
        if is_cfg_test(&node.attrs) {
            return; // tests are not datapath
        }
        visit_mut::visit_item_mod_mut(self, node);
    }

    fn visit_item_struct_mut(&mut self, node: &mut syn::ItemStruct) {
        if self.blackbox.contains(&node.ident.to_string()) {
            return;
        }
        // Mark synth: output is synth CL.
        for attr in node.attrs.iter_mut() {
            if attr.path().is_ident("cl_component") {
                let toks = attr.to_token_stream().to_string();
                if !toks.contains("synth") && !toks.contains("blackbox") {
                    *attr = syn::parse_quote!(#[cl_component(synth)]);
                    self.report.site(
                        "synth-marker",
                        self.loc(node.ident.span()),
                        format!("{} marked #[cl_component(synth)]", node.ident),
                    );
                }
            }
        }
        visit_mut::visit_item_struct_mut(self, node);
    }

    fn visit_item_impl_mut(&mut self, node: &mut syn::ItemImpl) {
        if type_head(&node.self_ty).is_some_and(|n| self.blackbox.contains(&n)) {
            return;
        }
        self.impl_stack
            .push(type_head(&node.self_ty).unwrap_or_default());
        visit_mut::visit_item_impl_mut(self, node);
        self.impl_stack.pop();
    }

    fn visit_item_fn_mut(&mut self, node: &mut syn::ItemFn) {
        if is_cfg_test(&node.attrs) {
            return;
        }
        self.latency_stack.push(None);
        self.visit_fn(&mut node.attrs, &mut node.sig, Some(&mut node.block));
        self.latency_stack.pop();
    }

    fn visit_impl_item_fn_mut(&mut self, node: &mut syn::ImplItemFn) {
        // #[latency] bodies are rewritten combinationally
        // (simulation stays cycle- and value-exact); float
        // arithmetic inside additionally resolves through the
        // registry at the annotated (latency, throughput)
        // contract — exact unit entry or opt-in comb+delay,
        // else a named no-match error.
        let latency = match parse_latency_attr(&node.attrs) {
            Some(Ok(contract)) => {
                self.report.site(
                    "latency-body-rewritten",
                    self.loc(node.sig.ident.span()),
                    format!(
                        "{}: #[latency({}, {})] body rewritten \
                         combinationally (sim exact); arithmetic ops \
                         resolve at the annotated contract",
                        node.sig.ident, contract.0, contract.1
                    ),
                );
                Some(contract)
            }
            Some(Err(message)) => {
                self.error("LatencyAttrParse", node.sig.ident.span(), message);
                None
            }
            None => None,
        };
        self.latency_stack.push(latency);
        self.visit_fn(&mut node.attrs, &mut node.sig, Some(&mut node.block));
        self.latency_stack.pop();
    }

    fn visit_trait_item_fn_mut(&mut self, node: &mut syn::TraitItemFn) {
        self.latency_stack.push(None);
        self.visit_fn(&mut node.attrs, &mut node.sig, node.default.as_mut());
        self.latency_stack.pop();
    }

    fn visit_field_mut(&mut self, node: &mut syn::Field) {
        // Attribute defaults (#[state(default = 0.0)]) take
        // the field type as float-literal context.
        let ty = syn_ty(&node.ty, &self.float_facts.aliases);
        for attr in node.attrs.iter_mut() {
            self.expected = Some(ty.clone());
            self.visit_attribute_mut(attr);
        }
        self.expected = None;
        self.visit_type_mut(&mut node.ty);
    }

    fn visit_attribute_mut(&mut self, node: &mut syn::Attribute) {
        // Contract carry-over: requires/ensures range facts
        // become narrowing obligations, not assumptions.
        let name = node
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if name == "requires" || name == "ensures" || name == "invariant" {
            let toks = node.to_token_stream().to_string();
            if toks.contains('<') {
                let source = match name.as_str() {
                    "requires" => BoundSource::Requires,
                    "ensures" => BoundSource::Ensures,
                    _ => BoundSource::Invariant,
                };
                self.report.obligation(
                    "contract-bound-carryover",
                    self.loc(node.path().segments.last().unwrap().ident.span()),
                    format!(
                        "{name} range fact carried over as a narrowing \
                         obligation (pre-narrow fault check, fault on exceed): {toks}"
                    ),
                    Some(source),
                );
            }
        }
        // Attribute token contents that are expressions
        // (#[state(default = ..)], #[callee(rdy = ..)],
        // #[requires(..)]) are rewritten like body code:
        // carrier casts inside them must match the fields.
        if let syn::Meta::List(list) = &mut node.meta {
            let tokens = list.tokens.clone();
            let was_in_attribute = self.in_attribute;
            self.in_attribute = true;
            use syn::parse::Parser;
            let metas = syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
                .parse2(tokens.clone());
            match metas {
                Ok(mut metas) => {
                    for meta in metas.iter_mut() {
                        if let syn::Meta::NameValue(nv) = meta {
                            self.visit_expr_mut(&mut nv.value);
                        }
                    }
                    list.tokens = metas.to_token_stream();
                }
                Err(_) => {
                    if let Ok(mut expr) = syn::parse2::<syn::Expr>(tokens) {
                        self.visit_expr_mut(&mut expr);
                        list.tokens = expr.to_token_stream();
                    }
                }
            }
            self.in_attribute = was_in_attribute;
        }
        visit_mut::visit_attribute_mut(self, node);
    }

    fn visit_expr_macro_mut(&mut self, node: &mut syn::ExprMacro) {
        self.rewrite_macro_tokens(&mut node.mac);
        visit_mut::visit_expr_macro_mut(self, node);
    }

    fn visit_stmt_macro_mut(&mut self, node: &mut syn::StmtMacro) {
        self.rewrite_macro_tokens(&mut node.mac);
        visit_mut::visit_stmt_macro_mut(self, node);
    }

    fn visit_expr_repeat_mut(&mut self, node: &mut syn::ExprRepeat) {
        // `[v; N]`: length is an elaboration expression.
        self.visit_expr_mut(&mut node.expr);
    }

    // Const declarations are elaboration positions: the type
    // (`const N: usize`) is not the usize data domain.
    fn visit_item_const_mut(&mut self, node: &mut syn::ItemConst) {
        // usize consts stay elaboration-typed; float consts
        // become Bits consts with a Bits literal value.
        let ty = syn_ty(&node.ty, &self.float_facts.aliases);
        if ty.float().is_some() {
            self.visit_type_mut(&mut node.ty);
        }
        self.expected = Some(ty);
        self.visit_expr_mut(&mut node.expr);
        self.expected = None;
    }
    fn visit_trait_item_const_mut(&mut self, node: &mut syn::TraitItemConst) {
        let ty = syn_ty(&node.ty, &self.float_facts.aliases);
        if ty.float().is_some() {
            self.visit_type_mut(&mut node.ty);
        }
        if let Some((_, expr)) = &mut node.default {
            self.expected = Some(ty);
            self.visit_expr_mut(expr);
            self.expected = None;
        }
    }
    fn visit_impl_item_const_mut(&mut self, node: &mut syn::ImplItemConst) {
        let ty = syn_ty(&node.ty, &self.float_facts.aliases);
        if ty.float().is_some() {
            self.visit_type_mut(&mut node.ty);
        }
        self.expected = Some(ty);
        self.visit_expr_mut(&mut node.expr);
        self.expected = None;
    }
    fn visit_generic_param_mut(&mut self, node: &mut syn::GenericParam) {
        match node {
            syn::GenericParam::Const(c) => {
                if let Some(default) = &mut c.default {
                    self.visit_expr_mut(default);
                }
            }
            _ => visit_mut::visit_generic_param_mut(self, node),
        }
    }
    fn visit_generic_argument_mut(&mut self, node: &mut syn::GenericArgument) {
        // Const generic arguments are elaboration expressions.
        if !matches!(node, syn::GenericArgument::Const(_)) {
            visit_mut::visit_generic_argument_mut(self, node);
        }
    }
    fn visit_type_array_mut(&mut self, node: &mut syn::TypeArray) {
        // Array length is an elaboration expression.
        self.visit_type_mut(&mut node.elem);
    }

    fn visit_type_mut(&mut self, node: &mut syn::Type) {
        // LatencyCaller payloads rewrite with the callee
        // signature (f64 -> Bits<64> on both sides).
        visit_mut::visit_type_mut(self, node);
        if let Some(head) = type_head(node) {
            let span = syn::spanned::Spanned::span(&*node);
            match head.as_str() {
                "usize" => {
                    if !self.config.assume_usize_64 {
                        self.error(
                            "UsizeWidthUnknown",
                            span,
                            "usize site with assume_usize_64 = false: exact \
                             carrier width unknown"
                                .to_string(),
                        );
                    }
                    *node = self.usize_type();
                    self.saw_usize = true;
                    self.report.site(
                        "usize-carrier",
                        self.loc(span),
                        "usize -> u64 exact carrier (width truth + overflow pin \
                         preserved)"
                            .to_string(),
                    );
                }
                "isize" => {
                    *node = syn::parse_quote!(i64);
                    self.saw_usize = true;
                    self.report.site(
                        "isize-carrier",
                        self.loc(span),
                        "isize -> i64 exact carrier".to_string(),
                    );
                }
                "char" => {
                    *node = self.char_type();
                    self.saw_char = true;
                    self.report.site(
                        "char-carrier",
                        self.loc(span),
                        "char -> u32/Bits<32> scalar carrier".to_string(),
                    );
                    self.report.obligation(
                        "char-validity",
                        self.loc(span),
                        "carrier value must be a valid Unicode scalar \
                         (<= 0x10FFFF, not a surrogate 0xD800..=0xDFFF); \
                         fault on exceed at the boundary that produces it",
                        None,
                    );
                }
                "f32" | "f64" => {
                    let fty = FTy::from_name(&head).unwrap();
                    *node = fty.bits_type();
                    self.saw_float = true;
                    self.report.site(
                        "float-carrier",
                        self.loc(span),
                        format!("{head} -> Bits<{}> IEEE pattern carrier", fty.width()),
                    );
                }
                "Result" => {
                    self.saw_result = true;
                }
                _ => {}
            }
        }
    }

    fn visit_local_mut(&mut self, node: &mut syn::Local) {
        let char_typed = match &node.pat {
            syn::Pat::Type(pt) => type_head(&pt.ty).as_deref() == Some("char"),
            _ => false,
        };
        // Float tracking: annotation (or inferred init type)
        // registers the bindings; the annotation is the
        // init's literal-width context. Registration happens
        // after the init is visited (shadowing init refers to
        // the outer binding).
        let annot = match &node.pat {
            syn::Pat::Type(pt) => Some(syn_ty(&pt.ty, &self.float_facts.aliases)),
            _ => None,
        };
        let init_ty = node.init.as_ref().and_then(|init| self.infer(&init.expr));
        for attr in node.attrs.iter_mut() {
            self.visit_attribute_mut(attr);
        }
        self.visit_pat_mut(&mut node.pat);
        if let Some(init) = &mut node.init {
            self.expected = annot.clone();
            self.visit_expr_mut(&mut init.expr);
            self.expected = None;
            if let Some((_, diverge)) = &mut init.diverge {
                self.visit_expr_mut(diverge);
            }
        }
        let binding_ty = annot.or(init_ty);
        self.register_pat(&node.pat, binding_ty.as_ref());
        if char_typed {
            if let Some(init) = &mut node.init {
                if init.diverge.is_none() {
                    let expr = std::mem::replace(&mut *init.expr, syn::parse_quote!(()));
                    *init.expr = match self.config.char_carrier {
                        CharCarrier::U32 => syn::parse_quote!({
                            let __autosynth_char = #expr;
                            assert!(
                                __autosynth_char <= 0x10FFFF
                                    && !(__autosynth_char >= 0xD800
                                        && __autosynth_char <= 0xDFFF),
                                "autosynth char-validity fault: not a Unicode scalar"
                            );
                            __autosynth_char
                        }),
                        CharCarrier::Bits32 => syn::parse_quote!({
                            let __autosynth_char = #expr;
                            assert!(
                                __autosynth_char.to_u64() <= 0x10FFFF
                                    && !(__autosynth_char.to_u64() >= 0xD800
                                        && __autosynth_char.to_u64() <= 0xDFFF),
                                "autosynth char-validity fault: not a Unicode scalar"
                            );
                            __autosynth_char
                        }),
                    };
                    self.report.site(
                        "char-validity-assert",
                        self.loc(node.let_token.span),
                        "char binding wrapped with scalar-validity fault check",
                    );
                }
            }
        }
    }

    fn visit_block_mut(&mut self, node: &mut syn::Block) {
        // Transform children first, then expand let-else and
        // binding-pattern lets at statement level. The block
        // tail inherits the expected type (float literal
        // width context); bindings are block-scoped.
        let expected = self.expected.take();
        self.scopes.push(HashMap::new());
        let last = node.stmts.len().saturating_sub(1);
        for (i, stmt) in node.stmts.iter_mut().enumerate() {
            if i == last {
                if let syn::Stmt::Expr(_, None) = stmt {
                    self.expected = expected.clone();
                }
            }
            self.visit_stmt_mut(stmt);
            self.expected = None;
        }
        self.scopes.pop();
        let mut out: Vec<syn::Stmt> = Vec::new();
        for stmt in std::mem::take(&mut node.stmts) {
            match stmt {
                syn::Stmt::Local(local) => {
                    let diverge = local.init.as_ref().is_some_and(|i| i.diverge.is_some());
                    if diverge {
                        out.extend(self.expand_let_else(local));
                    } else if pat_needs_desugar(&local.pat) && local.init.is_some() {
                        out.extend(self.expand_let_pattern(local));
                    } else {
                        out.push(syn::Stmt::Local(local));
                    }
                }
                other => out.push(other),
            }
        }
        node.stmts = out;
    }

    fn visit_expr_mut(&mut self, node: &mut syn::Expr) {
        let expected = self.expected.take();
        // Closures: unknown return kind; `?` inside is a
        // named error rather than a guess. Annotated closure
        // parameters register for float tracking.
        if let syn::Expr::Closure(c) = node {
            self.return_stack.push(ReturnKind::Unknown);
            self.return_ty_stack.push(None);
            self.scopes.push(HashMap::new());
            for input in c.inputs.iter() {
                let ty = match input {
                    syn::Pat::Type(pt) => Some(syn_ty(&pt.ty, &self.float_facts.aliases)),
                    _ => None,
                };
                self.register_pat(input, ty.as_ref());
            }
            visit_mut::visit_expr_mut(self, node);
            self.scopes.pop();
            self.return_ty_stack.pop();
            self.return_stack.pop();
            return;
        }
        if let syn::Expr::ForLoop(f) = node {
            let elem_ty = match self.infer(&f.expr) {
                Some(SynTy::Array(elem)) => Some(*elem),
                _ => None,
            };
            self.visit_expr_mut(&mut f.expr);
            self.scopes.push(HashMap::new());
            self.register_pat(&f.pat, elem_ty.as_ref());
            self.visit_block_mut(&mut f.body);
            self.scopes.pop();
            if pat_needs_desugar(&f.pat) {
                if contains_or_pat(&f.pat) {
                    self.error(
                        "OrPatternInBindingPosition",
                        syn::spanned::Spanned::span(&f.pat),
                        "or-pattern in for-loop binding position".to_string(),
                    );
                } else {
                    let temp = self.fresh("item");
                    let pat = std::mem::replace(
                        &mut *f.pat,
                        syn::Pat::Ident(syn::PatIdent {
                            attrs: Vec::new(),
                            by_ref: None,
                            mutability: None,
                            ident: temp.clone(),
                            subpat: None,
                        }),
                    );
                    let scrut: syn::Expr = syn::parse_quote!(#temp);
                    let bindings = self.pat_bindings(&pat, &scrut);
                    let mut stmts = bindings;
                    stmts.append(&mut f.body.stmts);
                    f.body.stmts = stmts;
                    self.report.site(
                        "for-pattern",
                        self.loc(syn::spanned::Spanned::span(&pat)),
                        "for-loop pattern desugared to temp + bindings",
                    );
                }
            }
            return;
        }

        // Float rewrite is captured from the original
        // children, children are visited with type context,
        // then the rewrite is applied over the visited node.
        let float_rewrite = self.capture_float(node, &expected);
        self.visit_expr_children(node, &float_rewrite, &expected);
        if self.apply_float(node, &float_rewrite) {
            return;
        }

        match node {
            syn::Expr::Try(t) => {
                let span = t.question_token.span;
                let inner = std::mem::replace(&mut *t.expr, syn::parse_quote!(()));
                let kind = self
                    .return_stack
                    .last()
                    .copied()
                    .unwrap_or(ReturnKind::Unknown);
                *node = match kind {
                    ReturnKind::Option => {
                        self.report.site(
                            "try-operator",
                            self.loc(span),
                            "`?` on Option desugared to match + early return None",
                        );
                        syn::parse_quote!(
                            match #inner {
                                Some(__autosynth_v) => __autosynth_v,
                                None => return None,
                            }
                        )
                    }
                    ReturnKind::Result => {
                        self.saw_result = true;
                        self.report.site(
                            "try-operator",
                            self.loc(span),
                            "`?` on Result desugared to match + early return Err",
                        );
                        self.report.obligation(
                            "try-error-conversion",
                            self.loc(span),
                            "`?` desugar assumes the error type needs no From \
                             conversion; a converting site must spell the \
                             conversion explicitly",
                            None,
                        );
                        syn::parse_quote!(
                            match #inner {
                                Ok(__autosynth_v) => __autosynth_v,
                                Err(__autosynth_e) => return Err(__autosynth_e),
                            }
                        )
                    }
                    _ => {
                        self.error(
                            "TryWithoutOptionResultReturn",
                            span,
                            "`?` in a function whose return type is not \
                             Option/Result (or a closure): cannot desugar \
                             without the return contract"
                                .to_string(),
                        );
                        syn::parse_quote!(#inner)
                    }
                };
            }
            syn::Expr::Match(m) => {
                if match_needs_desugar(m) {
                    let span = m.match_token.span;
                    let taken = std::mem::replace(
                        m,
                        syn::ExprMatch {
                            attrs: Vec::new(),
                            match_token: Default::default(),
                            expr: Box::new(syn::parse_quote!(())),
                            brace_token: Default::default(),
                            arms: Vec::new(),
                        },
                    );
                    match self.desugar_match(taken) {
                        Ok(expr) => *node = expr,
                        Err(e) => {
                            self.errors.push(e);
                            *node = syn::parse_quote!(panic!("autosynth: match desugar failed"));
                            let _ = span;
                        }
                    }
                }
            }
            syn::Expr::Index(idx) => {
                // Carrier boundary: indices are usize in Rust;
                // transformed index values are u64-domain.
                let is_range = matches!(&*idx.index, syn::Expr::Range(_));
                let is_lit = matches!(&*idx.index, syn::Expr::Lit(_));
                if !is_range && !is_lit {
                    let inner = std::mem::replace(&mut *idx.index, syn::parse_quote!(0));
                    *idx.index = syn::parse_quote!((#inner) as usize);
                    self.report.site(
                        "index-cast",
                        self.loc(idx.bracket_token.span.open()),
                        "index cast to usize at the carrier boundary",
                    );
                }
            }
            syn::Expr::MethodCall(call) => {
                let name = call.method.to_string();
                let span = call.method.span();
                let wrap =
                    ["len", "capacity", "count"].contains(&name.as_str()) && call.args.is_empty();
                if wrap {
                    let taken = std::mem::replace(node, syn::parse_quote!(()));
                    *node = syn::parse_quote!((#taken) as u64);
                    self.report.site(
                        "len-cast",
                        self.loc(span),
                        format!("{name}() cast to u64 carrier domain"),
                    );
                }
            }
            syn::Expr::Cast(cast) => {
                if let Some(head) = type_head(&cast.ty) {
                    match head.as_str() {
                        "usize" => {
                            cast.ty = Box::new(self.usize_type());
                            self.saw_usize = true;
                            self.report.site(
                                "usize-cast",
                                self.loc(syn::spanned::Spanned::span(&*cast.ty)),
                                "cast to usize retargeted to the u64 carrier",
                            );
                        }
                        "isize" => {
                            cast.ty = Box::new(syn::parse_quote!(i64));
                            self.saw_usize = true;
                        }
                        "char" => {
                            cast.ty = Box::new(self.char_type());
                            self.saw_char = true;
                            self.report.obligation(
                                "char-validity",
                                self.loc(syn::spanned::Spanned::span(&*cast.ty)),
                                "cast to the char carrier must produce a valid \
                                 Unicode scalar; fault on exceed",
                                None,
                            );
                        }
                        _ => {}
                    }
                }
            }
            syn::Expr::Lit(lit) => {
                if let syn::Lit::Char(c) = &lit.lit {
                    let cp = c.value() as u32;
                    let span = c.span();
                    self.saw_char = true;
                    self.report.site(
                        "char-literal",
                        self.loc(span),
                        format!("char literal -> scalar value {cp:#x}"),
                    );
                    *node = match self.config.char_carrier {
                        CharCarrier::U32 => {
                            let lit = syn::LitInt::new(&format!("{cp}u32"), span);
                            syn::parse_quote!(#lit)
                        }
                        CharCarrier::Bits32 => {
                            syn::parse_quote!(Bits::<32>::from_u64(#cp as u64))
                        }
                    };
                }
            }
            syn::Expr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if segs.len() >= 2 {
                    let (prev, last) = (&segs[segs.len() - 2], &segs[segs.len() - 1]);
                    let replacement = match (prev.as_str(), last.as_str()) {
                        ("usize", "MAX") => Some("u64::MAX"),
                        ("usize", "MIN") => Some("u64::MIN"),
                        ("isize", "MAX") => Some("i64::MAX"),
                        ("isize", "MIN") => Some("i64::MIN"),
                        _ => None,
                    };
                    if let Some(r) = replacement {
                        self.saw_usize = true;
                        self.report.site(
                            "usize-const",
                            self.loc(p.path.segments.last().unwrap().ident.span()),
                            format!("{prev}::{last} -> {r}"),
                        );
                        *node = syn::parse_str(r).unwrap();
                        return;
                    }
                }
                // Value-position use of a `const NAME: usize`
                // (const generic / item const): usize-domain,
                // cast to the carrier. Elaboration positions
                // (array lengths, const generic args) are not
                // visited as value expressions.
                if let Some(seg) = p.path.segments.last() {
                    let name = seg.ident.to_string();
                    if self.usize_consts.contains(&name) && seg.arguments.is_empty() {
                        let span = seg.ident.span();
                        let taken = std::mem::replace(node, syn::parse_quote!(()));
                        *node = syn::parse_quote!((#taken) as u64);
                        self.saw_usize = true;
                        self.report.site(
                            "const-cast",
                            self.loc(span),
                            format!("const {name}: usize cast to u64 carrier domain"),
                        );
                    }
                }
            }
            syn::Expr::Macro(mac) => {
                let name = mac
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if name == "matches" {
                    // matches!(expr, pat) / matches!(expr, pat if guard)
                    let tokens = mac.mac.tokens.clone();
                    match parse_matches(tokens) {
                        Ok((expr, pat, guard)) => {
                            let span = mac.mac.path.segments.last().unwrap().ident.span();
                            self.report.site(
                                "matches-macro",
                                self.loc(span),
                                "matches! desugared to a match expression",
                            );
                            *node = match guard {
                                Some(g) => syn::parse_quote!(
                                    match #expr { #pat if #g => true, _ => false }
                                ),
                                None => syn::parse_quote!(
                                    match #expr { #pat => true, _ => false }
                                ),
                            };
                            // The generated match may itself need
                            // the decision-tree desugar.
                            if let syn::Expr::Match(m) = node {
                                if match_needs_desugar(m) {
                                    let taken = std::mem::replace(
                                        m,
                                        syn::ExprMatch {
                                            attrs: Vec::new(),
                                            match_token: Default::default(),
                                            expr: Box::new(syn::parse_quote!(())),
                                            brace_token: Default::default(),
                                            arms: Vec::new(),
                                        },
                                    );
                                    if let Ok(expr) = self.desugar_match(taken) {
                                        *node = expr;
                                    }
                                }
                            }
                        }
                        Err(e) => self.errors.push(e),
                    }
                } else if name == "debug_assert" {
                    let span = mac.mac.path.segments.last().unwrap().ident.span();
                    mac.mac.path = syn::parse_quote!(assert);
                    self.report.site(
                        "debug-assert",
                        self.loc(span),
                        "debug_assert! -> assert! (profile-invariant)",
                    );
                    self.report.delta(
                        "debug_assert! becomes assert!: the check faults in \
                         release too, matching the overflow pin (no \
                         profile-dependent semantics)",
                    );
                }
            }
            _ => {}
        }
    }

    fn visit_pat_mut(&mut self, node: &mut syn::Pat) {
        visit_mut::visit_pat_mut(self, node);
        if let syn::Pat::Lit(l) = node {
            if let syn::Lit::Char(c) = &l.lit {
                let cp = c.value() as u32;
                let span = c.span();
                self.saw_char = true;
                self.report.site(
                    "char-literal",
                    self.loc(span),
                    format!("char pattern literal -> scalar value {cp:#x}"),
                );
                if self.config.char_carrier == CharCarrier::Bits32 {
                    self.error(
                        "CharPatternBitsCarrier",
                        span,
                        "char pattern literal with Bits<32> carrier has no \
                         pattern form; use the u32 carrier or a guard on \
                         to_u64()"
                            .to_string(),
                    );
                }
                l.lit = syn::Lit::Int(syn::LitInt::new(&format!("{cp}u32"), span));
            }
        }
    }
}

fn parse_matches(
    tokens: proc_macro2::TokenStream,
) -> Result<(syn::Expr, syn::Pat, Option<syn::Expr>), AutoError> {
    use syn::parse::Parser;
    let parser = |input: syn::parse::ParseStream| {
        let expr: syn::Expr = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        let pat = syn::Pat::parse_multi_with_leading_vert(input)?;
        let guard = if input.peek(syn::Token![if]) {
            input.parse::<syn::Token![if]>()?;
            Some(input.parse::<syn::Expr>()?)
        } else {
            None
        };
        Ok((expr, pat, guard))
    };
    parser
        .parse2(tokens)
        .map_err(|e| AutoError::new("MatchesMacroParse", e.to_string(), Location::default()))
}

impl Transformer {
    fn expand_let_else(&mut self, local: syn::Local) -> Vec<syn::Stmt> {
        let span = local.let_token.span;
        let init = local.init.expect("let-else has init");
        let diverge = init.diverge.expect("let-else has diverge").1;
        if contains_or_pat(&local.pat) {
            self.error(
                "OrPatternInBindingPosition",
                span,
                "or-pattern in let-else binding position".to_string(),
            );
            return vec![syn::Stmt::Expr(
                syn::parse_quote!(panic!("autosynth: let-else or-pattern")),
                Some(Default::default()),
            )];
        }
        let temp = self.fresh("scrut");
        let init_expr = *init.expr;
        let scrut: syn::Expr = syn::parse_quote!(#temp);
        let cond = self.pat_cond(&local.pat, &scrut);
        let bindings = self.pat_bindings(&local.pat, &scrut);
        self.report.site(
            "let-else",
            self.loc(span),
            "let-else desugared to condition + diverge + bindings",
        );
        let mut stmts: Vec<syn::Stmt> = vec![
            syn::parse_quote!(let #temp = #init_expr;),
            syn::parse_quote!(if !(#cond) { #diverge }),
        ];
        stmts.extend(bindings);
        stmts
    }

    fn expand_let_pattern(&mut self, local: syn::Local) -> Vec<syn::Stmt> {
        let span = local.let_token.span;
        if contains_or_pat(&local.pat) {
            self.error(
                "OrPatternInBindingPosition",
                span,
                "or-pattern in let binding position; match instead".to_string(),
            );
            return vec![syn::Stmt::Expr(
                syn::parse_quote!(panic!("autosynth: let or-pattern")),
                Some(Default::default()),
            )];
        }
        let init = local.init.expect("checked by caller");
        let temp = self.fresh("scrut");
        // Preserve a type annotation on the temp.
        let (pat, ty) = match local.pat {
            syn::Pat::Type(pt) => (*pt.pat, Some(*pt.ty)),
            other => (other, None),
        };
        let init_expr = *init.expr;
        let scrut: syn::Expr = syn::parse_quote!(#temp);
        let bindings = self.pat_bindings(&pat, &scrut);
        self.report.site(
            "let-pattern",
            self.loc(span),
            "binding pattern desugared to temp + bindings",
        );
        let mut stmts: Vec<syn::Stmt> = vec![match ty {
            Some(ty) => syn::parse_quote!(let #temp: #ty = #init_expr;),
            None => syn::parse_quote!(let #temp = #init_expr;),
        }];
        stmts.extend(bindings);
        stmts
    }

    /// Match guard / pattern decision tree. Scrutinee is
    /// evaluated once into a temp; arms are tested in order
    /// behind a done-flag, so no arm body is duplicated and
    /// guard-false falls through to the next arm exactly as
    /// match semantics require.
    fn desugar_match(&mut self, m: syn::ExprMatch) -> Result<syn::Expr, AutoError> {
        let span = m.match_token.span;
        // Expand or-patterns into separate arms (cartesian,
        // capped): each alternative binds the same names.
        let mut arms: Vec<syn::Arm> = Vec::new();
        for arm in m.arms {
            let pats = expand_or_pat(&arm.pat);
            if pats.len() > 64 {
                return Err(AutoError::new(
                    "OrPatternExpansionCap",
                    format!(
                        "or-pattern expansion exceeds 64 arms ({}); spell the \
                         decision tree manually",
                        pats.len()
                    ),
                    self.loc(span),
                ));
            }
            if pats.len() > 1 {
                self.report.site(
                    "or-pattern",
                    self.loc(syn::spanned::Spanned::span(&arm.pat)),
                    format!("or-pattern expanded to {} arms", pats.len()),
                );
            }
            for pat in pats {
                let mut a = arm.clone();
                a.pat = pat;
                arms.push(a);
            }
        }
        let scrut_temp = self.fresh("scrut");
        let done = self.fresh("done");
        let result = self.fresh("result");
        let scrut_expr = *m.expr;
        let scrut: syn::Expr = syn::parse_quote!(#scrut_temp);
        let mut stmts: Vec<syn::Stmt> = vec![
            syn::parse_quote!(let #scrut_temp = #scrut_expr;),
            syn::parse_quote!(let mut #done = false;),
            syn::parse_quote!(let mut #result = None;),
        ];
        let mut saw_guard = false;
        for arm in arms {
            if arm.guard.is_some() {
                saw_guard = true;
                self.report.site(
                    "match-guard",
                    self.loc(syn::spanned::Spanned::span(&arm.pat)),
                    "match guard moved into decision-tree arm test; \
                     guard-false falls through to the next arm",
                );
            }
            if matches!(arm.pat, syn::Pat::Range(_)) {
                self.report.site(
                    "range-pattern",
                    self.loc(syn::spanned::Spanned::span(&arm.pat)),
                    "range pattern compiled to bound comparisons",
                );
            }
            if matches!(arm.pat, syn::Pat::Slice(_)) {
                self.report.site(
                    "slice-pattern",
                    self.loc(syn::spanned::Spanned::span(&arm.pat)),
                    "slice pattern compiled to length + element tests",
                );
            }
            if matches!(&arm.pat, syn::Pat::Ident(id) if id.subpat.is_some()) {
                self.report.site(
                    "at-binding",
                    self.loc(syn::spanned::Spanned::span(&arm.pat)),
                    "@ binding desugared to whole-value binding + subpattern test",
                );
            }
            let cond = self.pat_cond(&arm.pat, &scrut);
            let bindings = self.pat_bindings(&arm.pat, &scrut);
            let body = *arm.body;
            let assign: syn::Stmt = syn::parse_quote!({
                #result = Some(#body);
                #done = true;
            });
            let inner: syn::Stmt = match arm.guard {
                Some((_, guard)) => {
                    let guard = *guard;
                    syn::parse_quote!(if #guard #assign)
                }
                None => assign,
            };
            let mut block_stmts = bindings;
            block_stmts.push(inner);
            let block = syn::Block {
                brace_token: Default::default(),
                stmts: block_stmts,
            };
            stmts.push(syn::parse_quote!(if !#done && (#cond) #block));
        }
        let _ = saw_guard;
        self.report.obligation(
            "match-scrutinee-copy",
            self.loc(span),
            "decision tree re-reads the scrutinee temp per arm; scrutinee \
             must be Copy (CL payload norm) or bindings must not move it",
            None,
        );
        let final_expr: syn::Expr = syn::parse_quote!(
            match #result {
                Some(__autosynth_v) => __autosynth_v,
                None => panic!("autosynth: no match arm taken (non-exhaustive after guard desugar)"),
            }
        );
        Ok(syn::Expr::Block(syn::ExprBlock {
            attrs: Vec::new(),
            label: None,
            block: syn::Block {
                brace_token: Default::default(),
                stmts: {
                    let mut s = stmts;
                    s.push(syn::Stmt::Expr(final_expr, None));
                    s
                },
            },
        }))
    }

    /// Boolean condition for a pattern against a scrutinee
    /// expression (a temp place). Tag tests for variants use
    /// a simple match, which is synth-legal.
    fn pat_cond(&mut self, pat: &syn::Pat, scrut: &syn::Expr) -> syn::Expr {
        match pat {
            syn::Pat::Wild(_) => syn::parse_quote!(true),
            syn::Pat::Ident(id) => match &id.subpat {
                Some((_, sub)) => self.pat_cond(sub, scrut),
                // syn parses unit-variant patterns (`None`) as
                // idents; an uppercase ident is a path, not a
                // binding.
                None if id
                    .ident
                    .to_string()
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase()) =>
                {
                    let name = &id.ident;
                    syn::parse_quote!(match #scrut { #name => true, _ => false })
                }
                None => syn::parse_quote!(true),
            },
            syn::Pat::Paren(p) => self.pat_cond(&p.pat, scrut),
            syn::Pat::Type(t) => self.pat_cond(&t.pat, scrut),
            syn::Pat::Reference(r) => {
                let deref: syn::Expr = syn::parse_quote!(*#scrut);
                self.pat_cond(&r.pat, &deref)
            }
            syn::Pat::Lit(l) => {
                let lit = &l.lit;
                syn::parse_quote!(#scrut == #lit)
            }
            syn::Pat::Range(r) => {
                let mut conds: Vec<syn::Expr> = Vec::new();
                if let Some(start) = &r.start {
                    conds.push(syn::parse_quote!(#scrut >= #start));
                }
                if let Some(end) = &r.end {
                    match r.limits {
                        syn::RangeLimits::Closed(_) => {
                            conds.push(syn::parse_quote!(#scrut <= #end))
                        }
                        syn::RangeLimits::HalfOpen(_) => {
                            conds.push(syn::parse_quote!(#scrut < #end))
                        }
                    }
                }
                join_conds(conds)
            }
            syn::Pat::Path(p) => {
                let path = &p.path;
                syn::parse_quote!(match #scrut { #path => true, _ => false })
            }
            syn::Pat::Tuple(t) => {
                let conds = t
                    .elems
                    .iter()
                    .enumerate()
                    .map(|(i, elem)| {
                        let idx = syn::Index::from(i);
                        let field: syn::Expr = syn::parse_quote!(#scrut.#idx);
                        self.pat_cond(elem, &field)
                    })
                    .collect();
                join_conds(conds)
            }
            syn::Pat::TupleStruct(t) => {
                let path = &t.path;
                let temps: Vec<syn::Ident> = t.elems.iter().map(|_| self.fresh("elem")).collect();
                let conds: Vec<syn::Expr> = t
                    .elems
                    .iter()
                    .zip(temps.iter())
                    .map(|(elem, temp)| {
                        let e: syn::Expr = syn::parse_quote!(#temp);
                        self.pat_cond(elem, &e)
                    })
                    .collect();
                let cond = join_conds(conds);
                syn::parse_quote!(
                    match #scrut { #path(#(#temps),*) => #cond, _ => false }
                )
            }
            syn::Pat::Struct(s) => {
                let path = &s.path;
                let mut field_pats = Vec::new();
                let mut conds = Vec::new();
                for field in &s.fields {
                    let temp = self.fresh("field");
                    let member = &field.member;
                    field_pats.push(quote!(#member: #temp));
                    let e: syn::Expr = syn::parse_quote!(#temp);
                    conds.push(self.pat_cond(&field.pat, &e));
                }
                let cond = join_conds(conds);
                syn::parse_quote!(
                    match #scrut { #path { #(#field_pats),*, .. } => #cond, _ => false }
                )
            }
            syn::Pat::Slice(s) => {
                let rest_pos = s.elems.iter().position(|e| matches!(e, syn::Pat::Rest(_)));
                let fixed = s.elems.len() - usize::from(rest_pos.is_some());
                let len_cond: syn::Expr = if rest_pos.is_some() {
                    syn::parse_quote!((#scrut.len() as u64) >= #fixed as u64)
                } else {
                    syn::parse_quote!((#scrut.len() as u64) == #fixed as u64)
                };
                let mut conds = vec![len_cond];
                for (i, elem) in s.elems.iter().enumerate() {
                    if matches!(elem, syn::Pat::Rest(_)) {
                        continue;
                    }
                    let index = slice_index(scrut, i, s.elems.len(), rest_pos);
                    let e: syn::Expr = syn::parse_quote!(#scrut[#index]);
                    conds.push(self.pat_cond(elem, &e));
                }
                join_conds(conds)
            }
            syn::Pat::Or(o) => {
                let conds: Vec<syn::Expr> =
                    o.cases.iter().map(|c| self.pat_cond(c, scrut)).collect();
                if conds.is_empty() {
                    syn::parse_quote!(false)
                } else {
                    let mut iter = conds.into_iter();
                    let first = iter.next().unwrap();
                    iter.fold(first, |acc, c| syn::parse_quote!((#acc) || (#c)))
                }
            }
            other => {
                self.error(
                    "PatternUnsupported",
                    syn::spanned::Spanned::span(other),
                    "pattern form has no Phase 1 desugar".to_string(),
                );
                syn::parse_quote!(false)
            }
        }
    }

    /// Binding statements for a pattern whose condition is
    /// already known true.
    fn pat_bindings(&mut self, pat: &syn::Pat, scrut: &syn::Expr) -> Vec<syn::Stmt> {
        match pat {
            syn::Pat::Wild(_)
            | syn::Pat::Lit(_)
            | syn::Pat::Range(_)
            | syn::Pat::Path(_)
            | syn::Pat::Rest(_) => Vec::new(),
            syn::Pat::Ident(id)
                if id.subpat.is_none()
                    && id
                        .ident
                        .to_string()
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_uppercase()) =>
            {
                Vec::new() // unit variant pattern, no binding
            }
            syn::Pat::Ident(id) => {
                let name = &id.ident;
                let mutability = &id.mutability;
                let mut stmts: Vec<syn::Stmt> = if id.by_ref.is_some() {
                    if id.mutability.is_some() {
                        vec![syn::parse_quote!(let #name = &mut #scrut;)]
                    } else {
                        vec![syn::parse_quote!(let #name = &#scrut;)]
                    }
                } else {
                    vec![syn::parse_quote!(let #mutability #name = #scrut;)]
                };
                if let Some((_, sub)) = &id.subpat {
                    stmts.extend(self.pat_bindings(sub, scrut));
                }
                stmts
            }
            syn::Pat::Paren(p) => self.pat_bindings(&p.pat, scrut),
            syn::Pat::Type(t) => self.pat_bindings(&t.pat, scrut),
            syn::Pat::Reference(r) => {
                let deref: syn::Expr = syn::parse_quote!(*#scrut);
                self.pat_bindings(&r.pat, &deref)
            }
            syn::Pat::Tuple(t) => {
                let mut stmts = Vec::new();
                for (i, elem) in t.elems.iter().enumerate() {
                    let idx = syn::Index::from(i);
                    let field: syn::Expr = syn::parse_quote!(#scrut.#idx);
                    stmts.extend(self.pat_bindings(elem, &field));
                }
                stmts
            }
            syn::Pat::TupleStruct(t) => {
                let path = &t.path;
                let temps: Vec<syn::Ident> = t.elems.iter().map(|_| self.fresh("elem")).collect();
                let mut stmts: Vec<syn::Stmt> = vec![syn::parse_quote!(
                    let (#(#temps),*) = match #scrut {
                        #path(#(#temps),*) => (#(#temps),*),
                        _ => panic!("autosynth: pattern refuted after condition held"),
                    };
                )];
                for (elem, temp) in t.elems.iter().zip(temps.iter()) {
                    let e: syn::Expr = syn::parse_quote!(#temp);
                    stmts.extend(self.pat_bindings(elem, &e));
                }
                stmts
            }
            syn::Pat::Struct(s) => {
                let path = &s.path;
                let mut field_pats = Vec::new();
                let mut temps = Vec::new();
                for field in &s.fields {
                    let temp = self.fresh("field");
                    let member = &field.member;
                    field_pats.push(quote!(#member: #temp));
                    temps.push(temp);
                }
                let mut stmts: Vec<syn::Stmt> = vec![syn::parse_quote!(
                    let (#(#temps),*) = match #scrut {
                        #path { #(#field_pats),*, .. } => (#(#temps),*),
                        _ => panic!("autosynth: pattern refuted after condition held"),
                    };
                )];
                for (field, temp) in s.fields.iter().zip(temps.iter()) {
                    let e: syn::Expr = syn::parse_quote!(#temp);
                    stmts.extend(self.pat_bindings(&field.pat, &e));
                }
                stmts
            }
            syn::Pat::Slice(s) => {
                let rest_pos = s.elems.iter().position(|e| matches!(e, syn::Pat::Rest(_)));
                let mut stmts = Vec::new();
                for (i, elem) in s.elems.iter().enumerate() {
                    if matches!(elem, syn::Pat::Rest(_)) {
                        continue;
                    }
                    let index = slice_index(scrut, i, s.elems.len(), rest_pos);
                    let e: syn::Expr = syn::parse_quote!(#scrut[#index]);
                    stmts.extend(self.pat_bindings(elem, &e));
                }
                stmts
            }
            syn::Pat::Or(_) => {
                self.error(
                    "OrPatternInBindingPosition",
                    syn::spanned::Spanned::span(pat),
                    "or-pattern reached binding extraction unexpanded".to_string(),
                );
                Vec::new()
            }
            other => {
                self.error(
                    "PatternUnsupported",
                    syn::spanned::Spanned::span(other),
                    "pattern form has no Phase 1 binding desugar".to_string(),
                );
                Vec::new()
            }
        }
    }
}

fn slice_index(scrut: &syn::Expr, i: usize, total: usize, rest_pos: Option<usize>) -> syn::Expr {
    match rest_pos {
        Some(r) if i > r => {
            let from_end = total - i;
            syn::parse_quote!((#scrut.len() - #from_end) as usize)
        }
        _ => syn::parse_quote!(#i as usize),
    }
}

fn join_conds(conds: Vec<syn::Expr>) -> syn::Expr {
    let conds: Vec<syn::Expr> = conds
        .into_iter()
        .filter(
            |c| !matches!(c, syn::Expr::Lit(l) if matches!(&l.lit, syn::Lit::Bool(b) if b.value)),
        )
        .collect();
    if conds.is_empty() {
        return syn::parse_quote!(true);
    }
    let mut iter = conds.into_iter();
    let first = iter.next().unwrap();
    iter.fold(first, |acc, c| syn::parse_quote!((#acc) && (#c)))
}

/// Expand or-patterns anywhere in a pattern into the
/// cartesian set of or-free patterns.
fn expand_or_pat(pat: &syn::Pat) -> Vec<syn::Pat> {
    match pat {
        syn::Pat::Or(o) => o.cases.iter().flat_map(expand_or_pat).collect(),
        syn::Pat::Tuple(t) => cartesian(t.elems.iter().map(expand_or_pat).collect())
            .into_iter()
            .map(|elems| {
                let mut t = t.clone();
                t.elems = elems.into_iter().collect();
                syn::Pat::Tuple(t)
            })
            .collect(),
        syn::Pat::TupleStruct(t) => cartesian(t.elems.iter().map(expand_or_pat).collect())
            .into_iter()
            .map(|elems| {
                let mut t = t.clone();
                t.elems = elems.into_iter().collect();
                syn::Pat::TupleStruct(t)
            })
            .collect(),
        syn::Pat::Struct(s) => {
            let field_options: Vec<Vec<syn::Pat>> =
                s.fields.iter().map(|f| expand_or_pat(&f.pat)).collect();
            cartesian(field_options)
                .into_iter()
                .map(|pats| {
                    let mut s = s.clone();
                    for (field, pat) in s.fields.iter_mut().zip(pats) {
                        *field.pat = pat;
                    }
                    syn::Pat::Struct(s)
                })
                .collect()
        }
        syn::Pat::Slice(s) => cartesian(s.elems.iter().map(expand_or_pat).collect())
            .into_iter()
            .map(|elems| {
                let mut s = s.clone();
                s.elems = elems.into_iter().collect();
                syn::Pat::Slice(s)
            })
            .collect(),
        syn::Pat::Ident(id) => match &id.subpat {
            Some((at, sub)) => expand_or_pat(sub)
                .into_iter()
                .map(|p| {
                    let mut id = id.clone();
                    id.subpat = Some((*at, Box::new(p)));
                    syn::Pat::Ident(id)
                })
                .collect(),
            None => vec![pat.clone()],
        },
        syn::Pat::Reference(r) => expand_or_pat(&r.pat)
            .into_iter()
            .map(|p| {
                let mut r = r.clone();
                r.pat = Box::new(p);
                syn::Pat::Reference(r)
            })
            .collect(),
        syn::Pat::Paren(p) => expand_or_pat(&p.pat)
            .into_iter()
            .map(|inner| {
                let mut p = p.clone();
                p.pat = Box::new(inner);
                syn::Pat::Paren(p)
            })
            .collect(),
        _ => vec![pat.clone()],
    }
}

fn cartesian(options: Vec<Vec<syn::Pat>>) -> Vec<Vec<syn::Pat>> {
    let mut out: Vec<Vec<syn::Pat>> = vec![Vec::new()];
    for opts in options {
        let mut next = Vec::new();
        for prefix in &out {
            for opt in &opts {
                let mut p = prefix.clone();
                p.push(opt.clone());
                next.push(p);
                if next.len() > 128 {
                    return next;
                }
            }
        }
        out = next;
    }
    out
}

// ---------- inspectable formatting ----------

/// Format a transformed file readably from its token tree
/// (no prettyplease dependency). Output re-parses; run
/// rustfmt over it for checked-in form.
fn format_file(file: &syn::File) -> String {
    let mut out = String::new();
    format_tokens(file.to_token_stream(), 0, &mut out);
    out.push('\n');
    out
}

fn format_tokens(tokens: proc_macro2::TokenStream, indent: usize, out: &mut String) {
    let trees: Vec<proc_macro2::TokenTree> = tokens.into_iter().collect();
    let mut prev: Option<String> = None;
    let mut i = 0;
    while i < trees.len() {
        let tt = &trees[i];
        // Doc attributes render back as doc comments.
        if let proc_macro2::TokenTree::Punct(p) = tt {
            if p.as_char() == '#' {
                let inner = matches!(
                    trees.get(i + 1),
                    Some(proc_macro2::TokenTree::Punct(q)) if q.as_char() == '!'
                );
                let group_idx = if inner { i + 2 } else { i + 1 };
                if let Some(proc_macro2::TokenTree::Group(g)) = trees.get(group_idx) {
                    let content = g.stream().to_string();
                    if let Some(rest) = content.strip_prefix("doc = ") {
                        if let Ok(lit) = syn::parse_str::<syn::LitStr>(rest.trim()) {
                            if !out.ends_with('\n') && !out.is_empty() {
                                out.push('\n');
                                out.push_str(&"    ".repeat(indent));
                            }
                            out.push_str(if inner { "//!" } else { "///" });
                            out.push_str(&lit.value());
                            out.push('\n');
                            out.push_str(&"    ".repeat(indent));
                            prev = None;
                            i = group_idx + 1;
                            continue;
                        }
                    }
                }
                // Ordinary attribute: own line when at a
                // statement/item boundary.
                if prev.is_none() && !out.is_empty() && !out.ends_with('\n') {
                    out.push('\n');
                    out.push_str(&"    ".repeat(indent));
                }
            }
        }
        match tt {
            proc_macro2::TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                if g.delimiter() == proc_macro2::Delimiter::Brace {
                    if needs_space(prev.as_deref(), open) {
                        out.push(' ');
                    }
                    out.push_str(open);
                    let inner = g.stream();
                    if inner.is_empty() {
                        out.push_str(close);
                    } else {
                        out.push('\n');
                        out.push_str(&"    ".repeat(indent + 1));
                        format_tokens(inner, indent + 1, out);
                        if !out.ends_with('\n') {
                            out.push('\n');
                        }
                        out.push_str(&"    ".repeat(indent));
                        out.push_str(close);
                    }
                    prev = Some(close.to_string());
                } else {
                    if needs_space(prev.as_deref(), open) {
                        out.push(' ');
                    }
                    out.push_str(open);
                    format_tokens(g.stream(), indent, out);
                    out.push_str(close);
                    prev = Some(close.to_string());
                    // Attribute group: break before the item
                    // it annotates when what follows starts one.
                    if prev_is_attribute(&trees, i) {
                        let next_is_item = matches!(
                            trees.get(i + 1),
                            Some(proc_macro2::TokenTree::Ident(_))
                                | Some(proc_macro2::TokenTree::Punct(_))
                        );
                        if next_is_item {
                            out.push('\n');
                            out.push_str(&"    ".repeat(indent));
                            prev = None;
                        }
                    }
                }
            }
            proc_macro2::TokenTree::Ident(id) => {
                let s = id.to_string();
                if needs_space(prev.as_deref(), &s) {
                    out.push(' ');
                }
                out.push_str(&s);
                prev = Some(s);
            }
            proc_macro2::TokenTree::Punct(p) => {
                let s = p.as_char().to_string();
                if s == ";" {
                    out.push(';');
                    out.push('\n');
                    out.push_str(&"    ".repeat(indent));
                    prev = None;
                    i += 1;
                    continue;
                }
                if needs_space(prev.as_deref(), &s) {
                    out.push(' ');
                }
                out.push_str(&s);
                prev = Some(if p.spacing() == proc_macro2::Spacing::Joint {
                    format!("{s}\u{1}")
                } else {
                    s
                });
            }
            proc_macro2::TokenTree::Literal(l) => {
                let s = l.to_string();
                if needs_space(prev.as_deref(), &s) {
                    out.push(' ');
                }
                out.push_str(&s);
                prev = Some(s);
            }
        }
        i += 1;
    }
}

fn prev_is_attribute(trees: &[proc_macro2::TokenTree], group_idx: usize) -> bool {
    // #[...] or #![...]: the token(s) before the group.
    match group_idx {
        0 => false,
        1 => matches!(&trees[0], proc_macro2::TokenTree::Punct(p) if p.as_char() == '#'),
        _ => {
            matches!(&trees[group_idx - 1], proc_macro2::TokenTree::Punct(p) if p.as_char() == '#')
                || (matches!(&trees[group_idx - 1], proc_macro2::TokenTree::Punct(p) if p.as_char() == '!')
                    && matches!(&trees[group_idx - 2], proc_macro2::TokenTree::Punct(p) if p.as_char() == '#'))
        }
    }
}

fn needs_space(prev: Option<&str>, next: &str) -> bool {
    let Some(prev) = prev else { return false };
    if prev.ends_with('\u{1}') {
        return false;
    }
    if matches!(next, "," | ")" | "]" | "." | "!" | "?") {
        return false;
    }
    if matches!(prev, "(" | "[" | "." | "#" | "&" | "*") {
        return false;
    }
    true
}
