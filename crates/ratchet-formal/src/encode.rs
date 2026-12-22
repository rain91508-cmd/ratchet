//! Source-text encoder (D10 route, as ratchet-sv): one
//! single-slot CL component from Rust source text to a
//! [`TransitionSystem`]. Spike subset, loudly bounded:
//!
//! - fields: `#[state]` scalars (bool/int), `#[state]` fixed
//!   arrays of scalars or `Poison<T>`, `#[pending]` single
//!   slots `Pending<T>`/`Pending<()>`, `#[next]` scalars;
//! - methods: `#[callee]` (optional guard, vis), `#[once]`,
//!   `#[commit]`; bodies over the restricted grammar (field
//!   paths, slot set/consume/peek/valid/consumed, if/else,
//!   let/assign/+=/-=, return, arithmetic/comparison/logic,
//!   casts, dynamic array index);
//! - tick = COMMIT (auto-commit, commit blocks, end-of-COMMIT
//!   clearing) then ONCE (callee calls in derived schedule
//!   order, then once blocks), spec §6. Callee calls are
//!   per-tick inputs (`<m>_called`, `<m>_arg<i>`), constrained
//!   by guard + derived readiness (may-set slots settable) at
//!   the call's schedule point; `vis = pipe` slot reads in
//!   callees see the ONCE-start version, `bypass` reads see the
//!   current version.
//!
//! Anything outside the subset is a named error, never a silent
//! skip (PendingBatch, hierarchy, caller fields, helpers, loops
//! are C2 territory).

use crate::prop::Prop;
use crate::smt::{Expr, Sort};
use crate::ts::{Env, TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub struct EncodeConfig {
    pub component: String,
    pub type_params: BTreeMap<String, String>,
    pub const_params: BTreeMap<String, i64>,
}

impl EncodeConfig {
    pub fn new(component: &str) -> Self {
        EncodeConfig {
            component: component.into(),
            ..Default::default()
        }
    }
    pub fn type_param(mut self, k: &str, v: &str) -> Self {
        self.type_params.insert(k.into(), v.into());
        self
    }
    pub fn const_param(mut self, k: &str, v: i64) -> Self {
        self.const_params.insert(k.into(), v);
        self
    }
}

pub type EncResult<T> = Result<T, String>;
fn err<T>(m: impl Into<String>) -> EncResult<T> {
    Err(m.into())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Vis {
    Bypass,
    Pipe,
}

#[derive(Clone, Debug)]
enum FieldKind {
    StateScalar(Sort),
    StateArray { elem: Sort, len: usize, poison: bool },
    Pending { payload: Option<Sort>, vis: Option<Vis> },
    Next(Sort),
    Plain,
}

#[derive(Clone)]
struct Field {
    name: String,
    kind: FieldKind,
    default: Option<syn::Expr>,
    uninit: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MethodKind {
    Callee,
    Once,
    Commit,
    Plain,
}

#[derive(Clone)]
struct Method {
    name: String,
    kind: MethodKind,
    guard: Option<syn::Expr>,
    args: Vec<(String, Sort)>,
    ret: Option<Sort>,
    block: syn::Block,
}

pub struct Encoded {
    pub ts: TransitionSystem,
    pub invariant: Option<Prop>,
    pub props: Vec<(String, Prop)>, // assert_prop
    pub assumes: Vec<(String, Prop)>,
    pub covers: Vec<(String, Prop)>,
}

fn attr_name(a: &syn::Attribute) -> String {
    a.path()
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default()
}

fn sort_of(ty: &syn::Type, cfg: &EncodeConfig) -> EncResult<Sort> {
    let text = quote::ToTokens::to_token_stream(ty).to_string();
    let text = text.replace(' ', "");
    let resolved = cfg.type_params.get(&text).cloned().unwrap_or(text);
    Ok(match resolved.as_str() {
        "bool" => Sort::Bool,
        "u8" | "i8" => Sort::Bv(8),
        "u16" | "i16" => Sort::Bv(16),
        "u32" | "i32" => Sort::Bv(32),
        "u64" | "i64" | "usize" | "isize" => Sort::Bv(64),
        "u128" | "i128" => Sort::Bv(128),
        "()" => return err("unit has no sort"),
        other => return err(format!("unsupported scalar type `{other}` in formal subset")),
    })
}

fn is_signed(ty: &syn::Type, cfg: &EncodeConfig) -> bool {
    let text = quote::ToTokens::to_token_stream(ty)
        .to_string()
        .replace(' ', "");
    let resolved = cfg.type_params.get(&text).cloned().unwrap_or(text);
    matches!(resolved.as_str(), "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

/// Split `Pending<T>` / `Next<T>` / `Poison<T>` type text.
fn generic_inner(ty: &syn::Type) -> Option<(String, syn::Type)> {
    if let syn::Type::Path(p) = ty {
        let seg = p.path.segments.last()?;
        if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
            for arg in &ab.args {
                if let syn::GenericArgument::Type(t) = arg {
                    return Some((seg.ident.to_string(), t.clone()));
                }
            }
        }
        return Some((seg.ident.to_string(), ty.clone()));
    }
    None
}

struct Component {
    fields: Vec<Field>,
    methods: Vec<Method>,
    invariant: Option<Prop>,
    props: Vec<(String, Prop)>,
    assumes: Vec<(String, Prop)>,
    covers: Vec<(String, Prop)>,
}

fn parse_component(sources: &[&str], cfg: &EncodeConfig) -> EncResult<Component> {
    let mut fields = None;
    let mut methods = Vec::new();
    let mut invariant = None;
    let mut props = Vec::new();
    let mut assumes = Vec::new();
    let mut covers = Vec::new();
    for src in sources {
        let file: syn::File =
            syn::parse_str(src).map_err(|e| format!("source parse: {e}"))?;
        for item in file.items {
            match item {
                syn::Item::Struct(s) if s.ident == cfg.component => {
                    for a in &s.attrs {
                        match attr_name(a).as_str() {
                            "invariant" => {
                                invariant = Some(crate::prop::parse_prop_attr(a)?);
                            }
                            "assert_prop" => {
                                props.push(crate::prop::parse_named_prop_attr(a)?)
                            }
                            "assume_prop" => {
                                assumes.push(crate::prop::parse_named_prop_attr(a)?)
                            }
                            "cover_prop" => {
                                covers.push(crate::prop::parse_named_prop_attr(a)?)
                            }
                            _ => {}
                        }
                    }
                    let mut fs = Vec::new();
                    if let syn::Fields::Named(named) = &s.fields {
                        for f in &named.named {
                            fs.push(parse_field(f, cfg)?);
                        }
                    } else {
                        return err("component must have named fields");
                    }
                    fields = Some(fs);
                }
                syn::Item::Impl(imp) => {
                    let self_name = match &*imp.self_ty {
                        syn::Type::Path(p) => p
                            .path
                            .segments
                            .last()
                            .map(|s| s.ident.to_string())
                            .unwrap_or_default(),
                        _ => String::new(),
                    };
                    if self_name != cfg.component {
                        continue;
                    }
                    for it in imp.items {
                        if let syn::ImplItem::Fn(m) = it {
                            methods.push(parse_method(&m, cfg)?);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let fields = fields.ok_or_else(|| format!("component {} not found", cfg.component))?;
    Ok(Component {
        fields,
        methods,
        invariant,
        props,
        assumes,
        covers,
    })
}

fn parse_field(f: &syn::Field, cfg: &EncodeConfig) -> EncResult<Field> {
    let name = f.ident.as_ref().unwrap().to_string();
    let mut class = "plain";
    let mut vis = None;
    let mut default = None;
    let mut uninit = false;
    for a in &f.attrs {
        match attr_name(a).as_str() {
            "state" => {
                class = "state";
                if let syn::Meta::List(l) = &a.meta {
                    let toks: Vec<_> = l.tokens.clone().into_iter().collect();
                    let text: String = toks.iter().map(|t| t.to_string()).collect();
                    if text.contains("uninit") {
                        uninit = true;
                    }
                    if let Some(pos) = toks.iter().position(|t| {
                        matches!(t, proc_macro2::TokenTree::Punct(p) if p.as_char() == '=')
                    }) {
                        let rhs: proc_macro2::TokenStream =
                            toks[pos + 1..].iter().cloned().collect();
                        default = Some(
                            syn::parse2::<syn::Expr>(rhs)
                                .map_err(|e| format!("field {name} default: {e}"))?,
                        );
                    }
                }
            }
            "pending" => {
                class = "pending";
                if let syn::Meta::List(l) = &a.meta {
                    let text = l.tokens.to_string();
                    if text.contains("bypass") {
                        vis = Some(Vis::Bypass);
                    } else if text.contains("pipe") {
                        vis = Some(Vis::Pipe);
                    }
                }
            }
            "next" => class = "next",
            "caller" => {
                return err(format!(
                    "field {name}: #[caller] fields are outside the formal spike subset (hierarchy is C2)"
                ))
            }
            _ => {}
        }
    }
    let kind = match class {
        "state" => match &f.ty {
            syn::Type::Array(arr) => {
                let len = match &arr.len {
                    syn::Expr::Lit(l) => match &l.lit {
                        syn::Lit::Int(i) => i
                            .base10_parse::<usize>()
                            .map_err(|e| e.to_string())?,
                        _ => return err(format!("field {name}: array len")),
                    },
                    syn::Expr::Path(p) => {
                        let id = p.path.segments.last().unwrap().ident.to_string();
                        *cfg.const_params
                            .get(&id)
                            .ok_or_else(|| format!("field {name}: const {id} not in config"))?
                            as usize
                    }
                    _ => return err(format!("field {name}: array len form")),
                };
                let (outer, inner) = generic_inner(&arr.elem).unwrap_or_else(|| (String::new(), (*arr.elem).clone()));
                if outer == "Poison" {
                    FieldKind::StateArray {
                        elem: sort_of(&inner, cfg)?,
                        len,
                        poison: true,
                    }
                } else {
                    FieldKind::StateArray {
                        elem: sort_of(&arr.elem, cfg)?,
                        len,
                        poison: false,
                    }
                }
            }
            ty => FieldKind::StateScalar(sort_of(ty, cfg)?),
        },
        "pending" => {
            let (outer, inner) = generic_inner(&f.ty)
                .ok_or_else(|| format!("field {name}: pending type"))?;
            if outer == "PendingBatch" {
                return err(format!(
                    "field {name}: PendingBatch is outside the single-slot formal spike subset (batch occupancy is C2; see kill criteria)"
                ));
            }
            if outer != "Pending" {
                return err(format!("field {name}: expected Pending<T>, got {outer}"));
            }
            let payload = if quote::ToTokens::to_token_stream(&inner).to_string() == "()" {
                None
            } else {
                Some(sort_of(&inner, cfg)?)
            };
            FieldKind::Pending { payload, vis }
        }
        "next" => {
            let (outer, inner) = generic_inner(&f.ty)
                .ok_or_else(|| format!("field {name}: next type"))?;
            if outer != "Next" {
                return err(format!("field {name}: expected Next<T>"));
            }
            FieldKind::Next(sort_of(&inner, cfg)?)
        }
        _ => FieldKind::Plain,
    };
    Ok(Field {
        name,
        kind,
        default,
        uninit,
    })
}

fn parse_method(m: &syn::ImplItemFn, cfg: &EncodeConfig) -> EncResult<Method> {
    let mut kind = MethodKind::Plain;
    let mut guard = None;
    for a in &m.attrs {
        match attr_name(a).as_str() {
            "callee" => {
                kind = MethodKind::Callee;
                if let syn::Meta::List(l) = &a.meta {
                    // rdy = <expr> [, vis = ...]
                    let toks: Vec<_> = l.tokens.clone().into_iter().collect();
                    // find `rdy` `=` then expr until top-level comma
                    let mut i = 0;
                    while i + 1 < toks.len() {
                        if toks[i].to_string() == "rdy"
                            && matches!(&toks[i + 1], proc_macro2::TokenTree::Punct(p) if p.as_char() == '=')
                        {
                            let mut depth = 0i32;
                            let mut j = i + 2;
                            let mut expr_toks = Vec::new();
                            while j < toks.len() {
                                match &toks[j] {
                                    proc_macro2::TokenTree::Group(_) => {}
                                    proc_macro2::TokenTree::Punct(p) => match p.as_char() {
                                        '(' | '[' => depth += 1,
                                        ')' | ']' => depth -= 1,
                                        ',' if depth == 0 => break,
                                        _ => {}
                                    },
                                    _ => {}
                                }
                                expr_toks.push(toks[j].clone());
                                j += 1;
                            }
                            let ts: proc_macro2::TokenStream =
                                expr_toks.into_iter().collect();
                            guard = Some(syn::parse2::<syn::Expr>(ts).map_err(|e| {
                                format!("method {} guard: {e}", m.sig.ident)
                            })?);
                            break;
                        }
                        i += 1;
                    }
                }
            }
            "once" => kind = MethodKind::Once,
            "commit" => kind = MethodKind::Commit,
            _ => {}
        }
    }
    if kind == MethodKind::Plain {
        return Ok(Method {
            name: m.sig.ident.to_string(),
            kind,
            guard: None,
            args: Vec::new(),
            ret: None,
            block: m.block.clone(),
        });
    }
    let mut args = Vec::new();
    for input in &m.sig.inputs {
        if let syn::FnArg::Typed(t) = input {
            let name = match &*t.pat {
                syn::Pat::Ident(p) => p.ident.to_string(),
                _ => return err(format!("method {}: arg pattern", m.sig.ident)),
            };
            args.push((name, sort_of(&t.ty, cfg)?));
        }
    }
    let ret = match &m.sig.output {
        syn::ReturnType::Default => None,
        syn::ReturnType::Type(_, ty) => {
            if quote::ToTokens::to_token_stream(&**ty).to_string() == "()" {
                None
            } else {
                Some(sort_of(ty, cfg)?)
            }
        }
    };
    Ok(Method {
        name: m.sig.ident.to_string(),
        kind,
        guard,
        args,
        ret,
        block: m.block.clone(),
    })
}

/// Syntactic may-set / read sets over pending slots, for schedule
/// derivation and derived readiness.
fn slot_access(block: &syn::Block, slots: &BTreeSet<String>) -> (BTreeSet<String>, BTreeSet<String>) {
    let text = quote::ToTokens::to_token_stream(block).to_string();
    let mut sets = BTreeSet::new();
    let mut reads = BTreeSet::new();
    for s in slots {
        if text.contains(&format!("{s} . set")) || text.contains(&format!("{s}.set")) {
            sets.insert(s.clone());
        }
        if text.contains(s.as_str()) {
            reads.insert(s.clone());
        }
    }
    (sets, reads)
}

struct Lower<'a> {
    comp: &'a Component,
    cfg: &'a EncodeConfig,
    env: Env,
    constraints: Vec<Expr>,
    /// ONCE-start versions of pipe slots: name -> (valid, consumed, payload)
    pipe_snapshot: BTreeMap<String, (Expr, Expr, Option<Expr>)>,
    in_callee: bool,
    ret_val: Option<Expr>,
    ret_sort: Option<Sort>,
}

impl<'a> Lower<'a> {
    fn field(&self, name: &str) -> EncResult<&'a Field> {
        self.comp
            .fields
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("unknown field {name}"))
    }

    fn slot_read(&self, name: &str, part: &str) -> Expr {
        if self.in_callee {
            if let Some((v, c, p)) = self.pipe_snapshot.get(name) {
                return match part {
                    "valid" => v.clone(),
                    "consumed" => c.clone(),
                    "payload" => p.clone().expect("unit slot payload"),
                    _ => unreachable!(),
                };
            }
        }
        self.env.read(&format!("{name}.{part}"))
    }

    fn expr(&mut self, e: &syn::Expr, cond: &Expr) -> EncResult<Expr> {
        match e {
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(i) => {
                    let v: u128 = i.base10_parse().map_err(|e| e.to_string())?;
                    // Width from suffix if present, else 64; callers
                    // coerce via binary-op width unification below.
                    let suffix = i.suffix();
                    let w = match suffix {
                        "u8" | "i8" => 8,
                        "u16" | "i16" => 16,
                        "u32" | "i32" => 32,
                        _ => 64,
                    };
                    Ok(Expr::bv(v, w))
                }
                syn::Lit::Bool(b) => Ok(Expr::Bool(b.value)),
                other => err("literal form outside formal subset".to_string()),
            },
            syn::Expr::Tuple(t) if t.elems.is_empty() => Ok(Expr::Bool(true)),
            syn::Expr::Paren(p) => self.expr(&p.expr, cond),
            syn::Expr::Group(g) => self.expr(&g.expr, cond),
            syn::Expr::Path(p) => {
                let id = p.path.segments.last().unwrap().ident.to_string();
                if let Some(v) = self.cfg.const_params.get(&id) {
                    return Ok(Expr::bv(*v as u128, 64));
                }
                // local variable
                Ok(self.env.read(&id))
            }
            syn::Expr::Field(f) => {
                // self.<field>
                if let syn::Expr::Path(p) = &*f.base {
                    if p.path.is_ident("self") {
                        if let syn::Member::Named(id) = &f.member {
                            let name = id.to_string();
                            return match &self.field(&name)?.kind {
                                FieldKind::StateScalar(_) => Ok(self.env.read(&name)),
                                FieldKind::Plain => {
                                    err(format!("plain field {name} read in body: outside formal subset"))
                                }
                                _ => err(format!("field {name} read as scalar")),
                            };
                        }
                    }
                }
                err("field access form outside formal subset")
            }
            syn::Expr::Index(ix) => {
                // self.<array>[idx]  (optionally .get() handled in MethodCall)
                let idx = self.expr(&ix.index, cond)?;
                let name = self.array_field_name(&ix.expr)?;
                self.array_read(&name, idx)
            }
            syn::Expr::MethodCall(mc) => self.method_call(mc, cond),
            syn::Expr::Binary(b) => self.binary(b, cond),
            syn::Expr::Unary(u) => {
                let v = self.expr(&u.expr, cond)?;
                match u.op {
                    syn::UnOp::Not(_) => match v.sort() {
                        Sort::Bool => Ok(v.not()),
                        Sort::Bv(_) => Ok(Expr::BvNot(Box::new(v))),
                        Sort::Int => err("`!` on integer outside formal subset"),
                    },
                    syn::UnOp::Neg(_) => Ok(Expr::BvNeg(Box::new(v))),
                    _ => err("unary op outside formal subset"),
                }
            }
            syn::Expr::Cast(c) => {
                let v = self.expr(&c.expr, cond)?;
                let target = sort_of(&c.ty, self.cfg)?;
                Ok(coerce(v, target))
            }
            syn::Expr::If(i) => {
                let c = self.expr(&i.cond, cond)?;
                let then_v = self.block_value(&i.then_branch, &Expr::and(vec![cond.clone(), c.clone()]))?;
                let else_v = match &i.else_branch {
                    Some((_, e)) => self.expr(e, &Expr::and(vec![cond.clone(), c.clone().not()]))?,
                    None => return err("if-expression without else"),
                };
                let (a, b) = unify(then_v, else_v);
                Ok(Expr::ite(c, a, b))
            }
            syn::Expr::Block(b) => self.block_value(&b.block, cond),
            other => err(format!(
                "expression form outside formal subset: {}",
                quote::ToTokens::to_token_stream(other)
            )),
        }
    }

    fn array_field_name(&self, e: &syn::Expr) -> EncResult<String> {
        if let syn::Expr::Field(f) = e {
            if let syn::Member::Named(id) = &f.member {
                return Ok(id.to_string());
            }
        }
        err("array base form outside formal subset")
    }

    fn array_read(&mut self, name: &str, idx: Expr) -> EncResult<Expr> {
        let (elem, len, _poison) = match &self.field(name)?.kind {
            FieldKind::StateArray { elem, len, poison } => (*elem, *len, *poison),
            _ => return err(format!("{name} is not a state array")),
        };
        let idx64 = coerce(idx, Sort::Bv(64));
        let mut acc = self.env.read(&format!("{name}[{}]", len - 1));
        for i in (0..len - 1).rev() {
            let c = Expr::eq(idx64.clone(), Expr::bv(i as u128, 64));
            acc = Expr::ite(c, self.env.read(&format!("{name}[{i}]")), acc);
        }
        let _ = elem;
        Ok(acc)
    }

    fn method_call(&mut self, mc: &syn::ExprMethodCall, cond: &Expr) -> EncResult<Expr> {
        let mname = mc.method.to_string();
        // self.<slot>.<op>() / self.<array>[i].get() / self.<next>.<op>()
        // Receiver forms:
        //   Field(self, slot)
        //   Index(Field(self, arr), i)
        let recv_field = match &*mc.receiver {
            syn::Expr::Field(f) => match &f.member {
                syn::Member::Named(id) => Some(id.to_string()),
                _ => None,
            },
            _ => None,
        };
        if let Some(name) = recv_field {
            match &self.field(&name)?.kind.clone() {
                FieldKind::Pending { .. } => {
                    return match mname.as_str() {
                        "valid" => Ok(self.slot_read(&name, "valid")),
                        "consumed" => Ok(self.slot_read(&name, "consumed")),
                        "peek" => Ok(match &self.field(&name)?.kind {
                            FieldKind::Pending { payload: Some(_), .. } => {
                                self.slot_read(&name, "payload")
                            }
                            _ => Expr::Bool(true),
                        }),
                        "consume" => {
                            let v = match &self.field(&name)?.kind {
                                FieldKind::Pending { payload: Some(_), .. } => {
                                    self.slot_read(&name, "payload")
                                }
                                _ => Expr::Bool(true),
                            };
                            self.env.assign_if(
                                &format!("{name}.consumed"),
                                cond.clone(),
                                Expr::Bool(true),
                            );
                            Ok(v)
                        }
                        "set" => {
                            let arg = self.expr(&mc.args[0], cond)?;
                            self.slot_set(&name, Some(arg), cond);
                            Ok(Expr::Bool(true)) // unit placeholder
                        }
                        other => err(format!("pending slot method {other} outside formal subset")),
                    };
                }
                FieldKind::Next(_) => {
                    return match mname.as_str() {
                        "valid" => Ok(self.env.read(&format!("{name}.valid"))),
                        "peek" | "take" => {
                            let v = self.env.read(&format!("{name}.value"));
                            if mname == "take" {
                                self.env.assign_if(
                                    &format!("{name}.valid"),
                                    cond.clone(),
                                    Expr::Bool(false),
                                );
                            }
                            Ok(v)
                        }
                        "set" => {
                            let arg = self.expr(&mc.args[0], cond)?;
                            self.env.assign_if(&format!("{name}.value"), cond.clone(), arg);
                            self.env.assign_if(
                                &format!("{name}.valid"),
                                cond.clone(),
                                Expr::Bool(true),
                            );
                            Ok(Expr::Bool(true))
                        }
                        other => err(format!("next method {other} outside formal subset")),
                    };
                }
                _ => {}
            }
        }
        if let syn::Expr::Index(ix) = &*mc.receiver {
            if mname == "get" {
                let idx = self.expr(&ix.index, cond)?;
                let name = self.array_field_name(&ix.expr)?;
                return self.array_read(&name, idx);
            }
            if mname == "set" {
                let idx = self.expr(&ix.index, cond)?;
                let name = self.array_field_name(&ix.expr)?;
                let arg = self.expr(&mc.args[0], cond)?;
                self.array_write(&name, idx, arg, cond)?;
                return Ok(Expr::Bool(true));
            }
        }
        err(format!(
            "method call {mname} outside formal subset (helpers are C2)"
        ))
    }

    fn slot_set(&mut self, name: &str, payload: Option<Expr>, cond: &Expr) {
        self.env
            .assign_if(&format!("{name}.valid"), cond.clone(), Expr::Bool(true));
        self.env.assign_if(
            &format!("{name}.consumed"),
            cond.clone(),
            Expr::Bool(false),
        );
        if let Some(p) = payload {
            if !self.env.cur.contains_key(&format!("{name}.payload")) {
                return; // unit slot
            }
            let sort = self.env.read(&format!("{name}.payload")).sort();
            self.env
                .assign_if(&format!("{name}.payload"), cond.clone(), coerce(p, sort));
        }
    }

    fn array_write(
        &mut self,
        name: &str,
        idx: Expr,
        val: Expr,
        cond: &Expr,
    ) -> EncResult<()> {
        let (elem, len, poison) = match &self.field(name)?.kind {
            FieldKind::StateArray { elem, len, poison } => (*elem, *len, *poison),
            _ => return err(format!("{name} is not a state array")),
        };
        let idx64 = coerce(idx, Sort::Bv(64));
        for i in 0..len {
            let c = Expr::and(vec![
                cond.clone(),
                Expr::eq(idx64.clone(), Expr::bv(i as u128, 64)),
            ]);
            self.env.assign_if(
                &format!("{name}[{i}]"),
                c.clone(),
                coerce(val.clone(), elem),
            );
            if poison {
                self.env
                    .assign_if(&format!("{name}.init[{i}]"), c, Expr::Bool(true));
            }
        }
        Ok(())
    }

    fn binary(&mut self, b: &syn::ExprBinary, cond: &Expr) -> EncResult<Expr> {
        use syn::BinOp::*;
        match b.op {
            And(_) => {
                let a = self.expr(&b.left, cond)?;
                let c = self.expr(&b.right, cond)?;
                return Ok(Expr::and(vec![a, c]));
            }
            Or(_) => {
                let a = self.expr(&b.left, cond)?;
                let c = self.expr(&b.right, cond)?;
                return Ok(Expr::or(vec![a, c]));
            }
            _ => {}
        }
        let a = self.expr(&b.left, cond)?;
        let c = self.expr(&b.right, cond)?;
        let (a, c) = unify(a, c);
        Ok(match b.op {
            Add(_) => Expr::add(a, c),
            Sub(_) => Expr::sub(a, c),
            Mul(_) => Expr::mul(a, c),
            Div(_) => Expr::udiv(a, c),
            Rem(_) => Expr::urem(a, c),
            BitAnd(_) => Expr::bvand(a, c),
            BitOr(_) => Expr::bvor(a, c),
            BitXor(_) => Expr::bvxor(a, c),
            Shl(_) => Expr::shl(a, c),
            Shr(_) => Expr::lshr(a, c),
            Eq(_) => Expr::eq(a, c),
            Ne(_) => Expr::eq(a, c).not(),
            Lt(_) => Expr::ult(a, c),
            Le(_) => Expr::ule(a, c),
            Gt(_) => Expr::ugt(a, c),
            Ge(_) => Expr::uge(a, c),
            other => return err("binary op outside formal subset".to_string()),
        })
    }

    /// Lower a block for effect; returns tail expression value if
    /// the block ends with one (unit placeholder otherwise).
    fn block_value(&mut self, block: &syn::Block, cond: &Expr) -> EncResult<Expr> {
        let mut tail = Expr::Bool(true);
        let n = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            if i + 1 == n {
                if let syn::Stmt::Expr(e @ syn::Expr::If(ifexpr), None) = stmt {
                    if ifexpr.else_branch.is_some() {
                        tail = self.expr(e, cond)?;
                        continue;
                    }
                }
            }
            tail = self.stmt(stmt, cond)?;
        }
        Ok(tail)
    }

    fn stmt(&mut self, stmt: &syn::Stmt, cond: &Expr) -> EncResult<Expr> {
        match stmt {
            syn::Stmt::Local(local) => {
                let name = match &local.pat {
                    syn::Pat::Ident(p) => p.ident.to_string(),
                    _ => return err("let pattern outside formal subset"),
                };
                let init = local
                    .init
                    .as_ref()
                    .ok_or("let without init outside formal subset")?;
                let v = self.expr(&init.expr, cond)?;
                // Local is versioned like any quantity; conditional
                // definition merges with previous value if any.
                if self.env.cur.contains_key(&name) {
                    self.env.assign_if(&name, cond.clone(), v);
                } else {
                    self.env.assign(&name, v);
                }
                Ok(Expr::Bool(true))
            }
            syn::Stmt::Expr(e, semi) => {
                if semi.is_none() && !matches!(e, syn::Expr::If(_)) {
                    // tail value
                    return self.expr(e, cond);
                }
                self.expr_stmt(e, cond)?;
                Ok(Expr::Bool(true))
            }
            syn::Stmt::Item(_) => err("item in body outside formal subset"),
            syn::Stmt::Macro(_) => err("macro in body outside formal subset"),
        }
    }

    fn expr_stmt(&mut self, e: &syn::Expr, cond: &Expr) -> EncResult<()> {
        match e {
            syn::Expr::If(i) => {
                let c = self.expr(&i.cond, cond)?;
                let then_cond = Expr::and(vec![cond.clone(), c.clone()]);
                self.block_value(&i.then_branch, &then_cond)?;
                if let Some((_, els)) = &i.else_branch {
                    let else_cond = Expr::and(vec![cond.clone(), c.not()]);
                    match &**els {
                        syn::Expr::Block(b) => {
                            self.block_value(&b.block, &else_cond)?;
                        }
                        other => self.expr_stmt(other, &else_cond)?,
                    }
                }
                Ok(())
            }
            syn::Expr::Return(r) => {
                if let Some(v) = &r.expr {
                    let val = self.expr(v, cond)?;
                    let sort = self.ret_sort.unwrap_or_else(|| val.sort());
                    let val = coerce(val, sort);
                    match &self.ret_val {
                        None => {
                            // default 0 merged under cond
                            let zero = match sort {
                                Sort::Bool => Expr::Bool(false),
                                Sort::Bv(w) => Expr::bv(0, w),
        Sort::Int => Expr::int(0),
                            };
                            self.ret_val = Some(Expr::ite(cond.clone(), val, zero));
                        }
                        Some(prev) => {
                            self.ret_val =
                                Some(Expr::ite(cond.clone(), val, prev.clone()));
                        }
                    }
                }
                Ok(())
            }
            syn::Expr::Assign(a) => self.assign(&a.left, &a.right, None, cond),
            syn::Expr::Binary(b) if is_assign_op(&b.op) => {
                self.assign(&b.left, &b.right, Some(&b.op), cond)
            }
            other => {
                self.expr(other, cond)?;
                Ok(())
            }
        }
    }

    fn assign(
        &mut self,
        left: &syn::Expr,
        right: &syn::Expr,
        op: Option<&syn::BinOp>,
        cond: &Expr,
    ) -> EncResult<()> {
        // self.<field> = e | self.<array>[i] = e | local = e |
        // self.<next> = e (sugar) | self.<slot> = e (sugar)
        let rhs = self.expr(right, cond)?;
        let combine = |this: &mut Self, cur: Expr| -> EncResult<Expr> {
            match op {
                None => Ok(rhs.clone()),
                Some(syn::BinOp::AddAssign(_)) => {
                    let (a, b) = unify(cur, rhs.clone());
                    Ok(Expr::add(a, b))
                }
                Some(syn::BinOp::SubAssign(_)) => {
                    let (a, b) = unify(cur, rhs.clone());
                    Ok(Expr::sub(a, b))
                }
                Some(other) => {
                    let _ = this;
                    err("assign op outside formal subset".to_string())
                }
            }
        };
        match left {
            syn::Expr::Field(f) => {
                let name = match &f.member {
                    syn::Member::Named(id) => id.to_string(),
                    _ => return err("assign target form"),
                };
                match &self.field(&name)?.kind.clone() {
                    FieldKind::StateScalar(sort) => {
                        let cur = self.env.read(&name);
                        let v = combine(self, cur)?;
                        self.env.assign_if(&name, cond.clone(), coerce(v, *sort));
                        Ok(())
                    }
                    FieldKind::Next(sort) => {
                        let v = combine(self, self.env.read(&format!("{name}.value")))?;
                        self.env
                            .assign_if(&format!("{name}.value"), cond.clone(), coerce(v, *sort));
                        self.env.assign_if(
                            &format!("{name}.valid"),
                            cond.clone(),
                            Expr::Bool(true),
                        );
                        Ok(())
                    }
                    FieldKind::Pending { .. } => {
                        if op.is_some() {
                            return err("compound assign to pending slot");
                        }
                        self.slot_set(&name, Some(rhs), cond);
                        Ok(())
                    }
                    _ => err(format!("assign to field {name} form outside formal subset")),
                }
            }
            syn::Expr::Index(ix) => {
                let idx = self.expr(&ix.index, cond)?;
                let name = self.array_field_name(&ix.expr)?;
                let cur = self.array_read(&name, idx.clone())?;
                let v = combine(self, cur)?;
                self.array_write(&name, idx, v, cond)
            }
            syn::Expr::Path(p) => {
                let name = p.path.segments.last().unwrap().ident.to_string();
                let cur = self.env.read(&name);
                let v = combine(self, cur)?;
                self.env.assign_if(&name, cond.clone(), v);
                Ok(())
            }
            _ => err("assign target outside formal subset"),
        }
    }
}

fn is_assign_op(op: &syn::BinOp) -> bool {
    matches!(
        op,
        syn::BinOp::AddAssign(_)
            | syn::BinOp::SubAssign(_)
            | syn::BinOp::MulAssign(_)
            | syn::BinOp::BitAndAssign(_)
            | syn::BinOp::BitOrAssign(_)
    )
}

/// Coerce BV width (zero-extend / extract low bits); bool <-> BV1.
pub fn coerce(e: Expr, target: Sort) -> Expr {
    match (e.sort(), target) {
        (s, t) if s == t => e,
        (Sort::Bv(w), Sort::Bv(t)) if w < t => e.zext(t),
        (Sort::Bv(_), Sort::Bv(t)) => Expr::Extract(Box::new(e), t - 1, 0),
        (Sort::Bool, Sort::Bv(t)) => Expr::ite(e, Expr::bv(1, t), Expr::bv(0, t)),
        (Sort::Bv(_), Sort::Bool) => {
            let w = match e.sort() {
                Sort::Bv(w) => w,
                _ => unreachable!(),
            };
            Expr::eq(e, Expr::bv(1, w))
        }
        _ => panic!("coerce {:?} to {:?}", e.sort(), target),
    }
}

fn unify(a: Expr, b: Expr) -> (Expr, Expr) {
    match (a.sort(), b.sort()) {
        (Sort::Bv(x), Sort::Bv(y)) if x < y => (a.zext(y), b),
        (Sort::Bv(x), Sort::Bv(y)) if y < x => (a, b.zext(x)),
        (Sort::Bool, Sort::Bv(_)) => (coerce(a, b.sort()), b),
        (Sort::Bv(_), Sort::Bool) => {
            let s = a.sort();
            (a, coerce(b, s))
        }
        _ => (a, b),
    }
}

/// Encode one component from source texts.
pub fn encode(sources: &[&str], cfg: &EncodeConfig) -> EncResult<Encoded> {
    let comp = parse_component(sources, cfg)?;
    let mut ts = TransitionSystem {
        name: cfg.component.clone(),
        ..Default::default()
    };
    let mut env = Env::new();

    // Boundary state variables + init.
    for f in &comp.fields {
        match &f.kind {
            FieldKind::StateScalar(sort) => {
                ts.state.push(Var {
                    name: f.name.clone(),
                    sort: *sort,
                });
                let init = match &f.default {
                    Some(d) => const_expr(d, cfg, *sort)?,
                    None => zero(*sort),
                };
                ts.init.push((f.name.clone(), init));
                env.define(&f.name, Expr::var(f.name.clone(), *sort));
            }
            FieldKind::StateArray { elem, len, poison } => {
                for i in 0..*len {
                    let n = format!("{}[{i}]", f.name);
                    ts.state.push(Var {
                        name: n.clone(),
                        sort: *elem,
                    });
                    ts.init.push((n.clone(), zero(*elem)));
                    env.define(&n.clone(), Expr::var(n, *elem));
                    if *poison {
                        let n = format!("{}.init[{i}]", f.name);
                        ts.state.push(Var {
                            name: n.clone(),
                            sort: Sort::Bool,
                        });
                        ts.init.push((n.clone(), Expr::Bool(false)));
                        env.define(&n.clone(), Expr::bool_var(n));
                    }
                }
            }
            FieldKind::Pending { payload, .. } => {
                for part in ["valid", "consumed"] {
                    let n = format!("{}.{part}", f.name);
                    ts.state.push(Var {
                        name: n.clone(),
                        sort: Sort::Bool,
                    });
                    ts.init.push((n.clone(), Expr::Bool(false)));
                    env.define(&n.clone(), Expr::bool_var(n));
                }
                if let Some(sort) = payload {
                    let n = format!("{}.payload", f.name);
                    ts.state.push(Var {
                        name: n.clone(),
                        sort: *sort,
                    });
                    ts.init.push((n.clone(), zero(*sort)));
                    env.define(&n.clone(), Expr::var(n, *sort));
                }
            }
            FieldKind::Next(sort) => {
                let n = format!("{}.valid", f.name);
                ts.state.push(Var {
                    name: n.clone(),
                    sort: Sort::Bool,
                });
                ts.init.push((n.clone(), Expr::Bool(false)));
                env.define(&n.clone(), Expr::bool_var(n));
                let n = format!("{}.value", f.name);
                ts.state.push(Var {
                    name: n.clone(),
                    sort: *sort,
                });
                ts.init.push((n.clone(), zero(*sort)));
                env.define(&n.clone(), Expr::var(n, *sort));
            }
            FieldKind::Plain => {}
        }
    }

    let slots: BTreeSet<String> = comp
        .fields
        .iter()
        .filter(|f| matches!(f.kind, FieldKind::Pending { .. }))
        .map(|f| f.name.clone())
        .collect();

    let mut lower = Lower {
        comp: &comp,
        cfg,
        env,
        constraints: Vec::new(),
        pipe_snapshot: BTreeMap::new(),
        in_callee: false,
        ret_val: None,
        ret_sort: None,
    };
    let one = Expr::Bool(true);

    // COMMIT: auto-commit next fields, then commit blocks, then
    // end-of-COMMIT clearing (consumed slots invalidated, next
    // valid bits cleared).
    for f in &comp.fields {
        if let FieldKind::Next(_) = &f.kind {
            let base = f.name.strip_suffix("_next").unwrap_or(&f.name);
            if comp
                .fields
                .iter()
                .any(|g| g.name == base && matches!(g.kind, FieldKind::StateScalar(_)))
            {
                let valid = lower.env.read(&format!("{}.valid", f.name));
                let value = lower.env.read(&format!("{}.value", f.name));
                lower.env.assign_if(base, valid, value);
            }
        }
    }
    for m in comp.methods.iter().filter(|m| m.kind == MethodKind::Commit) {
        lower.ret_val = None;
        lower.ret_sort = m.ret;
        lower.block_value(&m.block, &one)?;
    }
    for f in &comp.fields {
        match &f.kind {
            FieldKind::Pending { .. } => {
                let consumed = lower.env.read(&format!("{}.consumed", f.name));
                // valid := valid && !consumed ; consumed := false
                let valid = lower.env.read(&format!("{}.valid", f.name));
                lower.env.assign(
                    &format!("{}.valid", f.name),
                    Expr::and(vec![valid, consumed.not()]),
                );
                lower
                    .env
                    .assign(&format!("{}.consumed", f.name), Expr::Bool(false));
            }
            FieldKind::Next(_) => {
                lower
                    .env
                    .assign(&format!("{}.valid", f.name), Expr::Bool(false));
            }
            _ => {}
        }
    }

    // ONCE: snapshot pipe slots, then callees in schedule order.
    for f in &comp.fields {
        if let FieldKind::Pending {
            payload,
            vis: Some(Vis::Pipe),
        } = &f.kind
        {
            lower.pipe_snapshot.insert(
                f.name.clone(),
                (
                    lower.env.read(&format!("{}.valid", f.name)),
                    lower.env.read(&format!("{}.consumed", f.name)),
                    payload.map(|_| lower.env.read(&format!("{}.payload", f.name))),
                ),
            );
        }
    }
    let callees: Vec<&Method> = comp
        .methods
        .iter()
        .filter(|m| m.kind == MethodKind::Callee)
        .collect();
    let order = schedule_order(&callees, &comp, &slots);
    lower.in_callee = true;
    for &mi in &order {
        let m = callees[mi];
        let called_name = format!("{}_called", m.name);
        ts.inputs.push(Var {
            name: called_name.clone(),
            sort: Sort::Bool,
        });
        let called = Expr::bool_var(called_name.clone());
        ts.leaves.insert(called_name.clone(), called.clone());
        for (i, (aname, asort)) in m.args.iter().enumerate() {
            let iname = format!("{}_arg{i}", m.name);
            ts.inputs.push(Var {
                name: iname.clone(),
                sort: *asort,
            });
            lower.env.define(aname, Expr::var(iname, *asort));
        }
        // Legality: called => guard ∧ may-set slots settable.
        let mut legal = Vec::new();
        if let Some(g) = &m.guard {
            legal.push(lower.expr(g, &one)?);
        }
        let (sets, _reads) = slot_access(&m.block, &slots);
        for s in &sets {
            let valid = lower.slot_read(s, "valid");
            let consumed = lower.slot_read(s, "consumed");
            legal.push(Expr::or(vec![valid.not(), consumed]));
        }
        if !legal.is_empty() {
            lower
                .constraints
                .push(Expr::implies(called.clone(), Expr::and(legal)));
        }
        lower.ret_val = None;
        lower.ret_sort = m.ret;
        let tail = lower.block_value(&m.block, &called)?;
        if let Some(rsort) = m.ret {
            let ret = lower
                .ret_val
                .clone()
                .unwrap_or_else(|| coerce(tail, rsort));
            ts.outputs.push((format!("{}_ret", m.name), ret));
        }
    }
    lower.in_callee = false;
    for m in comp.methods.iter().filter(|m| m.kind == MethodKind::Once) {
        lower.ret_val = None;
        lower.ret_sort = m.ret;
        lower.block_value(&m.block, &one)?;
    }

    // Next boundary state = current versions.
    for v in &ts.state {
        ts.next_state.push((v.name.clone(), lower.env.read(&v.name)));
    }
    ts.step = lower.env.assigns;
    ts.constraints = lower.constraints;

    // Leaves: state fields + pending valid + outputs.
    for f in &comp.fields {
        match &f.kind {
            FieldKind::StateScalar(_) => {
                ts.leaves
                    .insert(f.name.clone(), Expr::var(f.name.clone(), ts.state_sort(&f.name).unwrap()));
            }
            FieldKind::Pending { .. } => {
                ts.leaves.insert(
                    format!("{}.valid", f.name),
                    Expr::bool_var(format!("{}.valid", f.name)),
                );
            }
            _ => {}
        }
    }
    for (n, e) in &ts.outputs {
        ts.leaves.insert(n.clone(), e.clone());
    }

    Ok(Encoded {
        ts,
        invariant: comp.invariant,
        props: comp.props,
        assumes: comp.assumes,
        covers: comp.covers,
    })
}

fn schedule_order(callees: &[&Method], comp: &Component, slots: &BTreeSet<String>) -> Vec<usize> {
    // Edge writer -> reader for bypass-vis slots; stable topo.
    let n = callees.len();
    let mut edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let bypass_slots: BTreeSet<String> = comp
        .fields
        .iter()
        .filter(|f| matches!(&f.kind, FieldKind::Pending { vis: Some(Vis::Bypass), .. }))
        .map(|f| f.name.clone())
        .collect();
    for i in 0..n {
        let (sets_i, _) = slot_access(&callees[i].block, slots);
        for j in 0..n {
            if i == j {
                continue;
            }
            let (_, reads_j) = slot_access(&callees[j].block, slots);
            let guard_reads = callees[j]
                .guard
                .as_ref()
                .map(|g| {
                    let text = quote::ToTokens::to_token_stream(g).to_string();
                    slots
                        .iter()
                        .filter(|s| text.contains(s.as_str()))
                        .cloned()
                        .collect::<BTreeSet<_>>()
                })
                .unwrap_or_default();
            if sets_i
                .intersection(&bypass_slots)
                .any(|s| reads_j.contains(s) || guard_reads.contains(s))
            {
                edges[i].insert(j);
            }
        }
    }
    let mut order = Vec::new();
    let mut done = vec![false; n];
    while order.len() < n {
        let mut progressed = false;
        for i in 0..n {
            if done[i] {
                continue;
            }
            let blocked = (0..n).any(|k| !done[k] && edges[k].contains(&i));
            if !blocked {
                done[i] = true;
                order.push(i);
                progressed = true;
            }
        }
        if !progressed {
            // Cycle: fall back to declaration order for the rest;
            // ambiguity rejection is the elaborator's job, and the
            // differential gate checks the result.
            for i in 0..n {
                if !done[i] {
                    done[i] = true;
                    order.push(i);
                }
            }
        }
    }
    order
}

fn zero(sort: Sort) -> Expr {
    match sort {
        Sort::Bool => Expr::Bool(false),
        Sort::Bv(w) => Expr::bv(0, w),
        Sort::Int => Expr::int(0),
    }
}

fn const_expr(e: &syn::Expr, cfg: &EncodeConfig, sort: Sort) -> EncResult<Expr> {
    match e {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => Ok(coerce(
                Expr::bv(i.base10_parse::<u128>().map_err(|e| e.to_string())?, 64),
                sort,
            )),
            syn::Lit::Bool(b) => Ok(Expr::Bool(b.value)),
            _ => err("state default literal form"),
        },
        syn::Expr::Path(p) => {
            let id = p.path.segments.last().unwrap().ident.to_string();
            match cfg.const_params.get(&id) {
                Some(v) => Ok(coerce(Expr::bv(*v as u128, 64), sort)),
                None => err(format!("state default const {id} not in config")),
            }
        }
        syn::Expr::Unary(u) => {
            let v = const_expr(&u.expr, cfg, sort)?;
            Ok(Expr::BvNeg(Box::new(v)))
        }
        _ => err("state default form outside formal subset"),
    }
}

fn mentions_signed(e: &syn::Expr) -> bool {
    match e {
        syn::Expr::Cast(c) => {
            let ty = &c.ty;
            let t = quote::quote!(#ty).to_string();
            ["i8", "i16", "i32", "i64", "i128", "isize"]
                .iter()
                .any(|s| t.split_whitespace().any(|w| w == *s))
                || mentions_signed(&c.expr)
        }
        syn::Expr::Lit(l) => {
            let lit = &l.lit;
            let t = quote::quote!(#lit).to_string();
            ["i8", "i16", "i32", "i64", "i128", "isize"]
                .iter()
                .any(|s| t.ends_with(s))
        }
        syn::Expr::Paren(p) => mentions_signed(&p.expr),
        syn::Expr::Binary(b) => mentions_signed(&b.left) || mentions_signed(&b.right),
        _ => false,
    }
}
