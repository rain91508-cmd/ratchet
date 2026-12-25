//! Syn-parsing trust differential (2026-12-25): the syn
//! parse of corpus sources, inventoried in the shapes the
//! encoder consumes (top-level and inline-module items,
//! struct fields, enum variants, impl methods, free fns)
//! plus expression-kind counts over every body, for
//! comparison against rustc's own AST (`-Zunpretty=ast-tree`
//! on nightly) in `tests/tier3_syn_parse.rs`. Expression
//! kinds use rustc's names so the two inventories compare
//! directly; syn-only shapes keep their syn name and would
//! surface as a named divergence.

use std::collections::BTreeMap;

fn last_segment(path: &syn::Path) -> String {
    path.segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default()
}

fn item_kind(item: &syn::Item) -> (&'static str, String) {
    use syn::Item as I;
    match item {
        I::Const(c) => ("Const", c.ident.to_string()),
        I::Enum(e) => ("Enum", e.ident.to_string()),
        I::ExternCrate(c) => ("ExternCrate", c.ident.to_string()),
        I::Fn(f) => ("Fn", f.sig.ident.to_string()),
        I::ForeignMod(_) => ("ForeignMod", String::new()),
        I::Impl(_) => ("Impl", String::new()),
        I::Macro(m) => (
            "MacroCall",
            m.ident.as_ref().map(|i| i.to_string()).unwrap_or_default(),
        ),
        I::Mod(m) => ("Mod", m.ident.to_string()),
        I::Static(s) => ("Static", s.ident.to_string()),
        I::Struct(s) => ("Struct", s.ident.to_string()),
        I::Trait(t) => ("Trait", t.ident.to_string()),
        I::TraitAlias(t) => ("TraitAlias", t.ident.to_string()),
        I::Type(t) => ("TyAlias", t.ident.to_string()),
        I::Union(u) => ("Union", u.ident.to_string()),
        I::Use(_) => ("Use", String::new()),
        I::Verbatim(_) => ("Verbatim", String::new()),
        _ => ("Other", String::new()),
    }
}

fn field_names(fields: &syn::Fields) -> Vec<String> {
    match fields {
        syn::Fields::Named(named) => named
            .named
            .iter()
            .map(|f| f.ident.as_ref().unwrap().to_string())
            .collect(),
        syn::Fields::Unnamed(u) => (0..u.unnamed.len()).map(|i| format!("_{i}")).collect(),
        syn::Fields::Unit => Vec::new(),
    }
}

/// Item inventory in document order: top-level items with
/// inline-module items recursed in place (the encoder's
/// `collect_world` shape), then struct field lists, enum
/// variant lists, impl method/const lists, and module
/// function lists as separate entry classes.
pub fn syn_inventory(src: &str) -> Result<Vec<String>, String> {
    let file: syn::File = syn::parse_str(src).map_err(|e| format!("syn parse: {e}"))?;
    let mut out = Vec::new();
    fn walk(items: &[syn::Item], out: &mut Vec<String>) {
        for item in items {
            let (kind, name) = item_kind(item);
            out.push(format!("item:{kind}:{name}"));
            match item {
                syn::Item::Struct(s) => out.push(format!(
                    "struct:{}:{}",
                    s.ident,
                    field_names(&s.fields).join(",")
                )),
                syn::Item::Enum(e) => out.push(format!(
                    "enum:{}:{}",
                    e.ident,
                    e.variants
                        .iter()
                        .map(|v| v.ident.to_string())
                        .collect::<Vec<_>>()
                        .join(",")
                )),
                syn::Item::Impl(imp) => {
                    let self_name = match &*imp.self_ty {
                        syn::Type::Path(p) => last_segment(&p.path),
                        _ => String::new(),
                    };
                    let trait_name = imp
                        .trait_
                        .as_ref()
                        .map(|(_, p, _)| last_segment(p))
                        .unwrap_or_else(|| "-".into());
                    let mut methods = Vec::new();
                    let mut consts = Vec::new();
                    for it in &imp.items {
                        match it {
                            syn::ImplItem::Fn(m) => methods.push(m.sig.ident.to_string()),
                            syn::ImplItem::Const(c) => consts.push(c.ident.to_string()),
                            _ => {}
                        }
                    }
                    out.push(format!(
                        "impl:{self_name}:{trait_name}:{}:{}",
                        methods.join(","),
                        consts.join(",")
                    ));
                }
                syn::Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        let fns: Vec<String> = items
                            .iter()
                            .filter_map(|it| match it {
                                syn::Item::Fn(f) => Some(f.sig.ident.to_string()),
                                _ => None,
                            })
                            .collect();
                        out.push(format!("modfns:{}:{}", m.ident, fns.join(",")));
                        walk(items, out);
                    }
                }
                _ => {}
            }
        }
    }
    walk(&file.items, &mut out);
    Ok(out)
}

/// Expression-kind counts (rustc kind names) over every
/// expression in the source: bodies, const/static
/// initializers, discriminants, const generic arguments,
/// array lengths, and signature/field types.
pub fn syn_expr_kinds(src: &str) -> Result<BTreeMap<String, usize>, String> {
    let file: syn::File = syn::parse_str(src).map_err(|e| format!("syn parse: {e}"))?;
    let mut w = Walker {
        counts: BTreeMap::new(),
        preorder: Vec::new(),
    };
    for item in &file.items {
        w.item(item);
    }
    Ok(w.counts)
}

/// Preorder expression-kind sequence (rustc kind names).
pub fn syn_expr_preorder(src: &str) -> Result<Vec<String>, String> {
    let file: syn::File = syn::parse_str(src).map_err(|e| format!("syn parse: {e}"))?;
    let mut w = Walker {
        counts: BTreeMap::new(),
        preorder: Vec::new(),
    };
    for item in &file.items {
        w.item(item);
    }
    Ok(w.preorder)
}

struct Walker {
    counts: BTreeMap<String, usize>,
    preorder: Vec<String>,
}

impl Walker {
    fn bump(&mut self, kind: &str) {
        *self.counts.entry(kind.to_string()).or_default() += 1;
        self.preorder.push(kind.to_string());
    }

    fn generics(&mut self, g: &syn::Generics) {
        for p in &g.params {
            match p {
                syn::GenericParam::Type(t) => {
                    for b in &t.bounds {
                        self.bound(b);
                    }
                    if let Some(d) = &t.default {
                        self.ty(d);
                    }
                }
                syn::GenericParam::Const(c) => {
                    self.ty(&c.ty);
                    if let Some(d) = &c.default {
                        self.expr(d);
                    }
                }
                syn::GenericParam::Lifetime(_) => {}
            }
        }
        for pred in g
            .where_clause
            .as_ref()
            .map(|w| w.predicates.iter().collect::<Vec<_>>())
            .unwrap_or_default()
        {
            match pred {
                syn::WherePredicate::Type(t) => {
                    self.ty(&t.bounded_ty);
                    for b in &t.bounds {
                        self.bound(b);
                    }
                }
                _ => {}
            }
        }
    }

    fn bound(&mut self, b: &syn::TypeParamBound) {
        match b {
            syn::TypeParamBound::Trait(t) => self.path(&t.path),
            syn::TypeParamBound::Lifetime(_) => {}
            _ => {}
        }
    }

    fn angle_args(&mut self, ab: &Option<syn::AngleBracketedGenericArguments>) {
        if let Some(ab) = ab {
            for arg in &ab.args {
                match arg {
                    syn::GenericArgument::Type(t) => self.ty(t),
                    syn::GenericArgument::Const(e) => self.expr(e),
                    _ => {}
                }
            }
        }
    }

    fn path(&mut self, path: &syn::Path) {
        for seg in &path.segments {
            if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                for arg in &ab.args {
                    match arg {
                        syn::GenericArgument::Type(t) => self.ty(t),
                        syn::GenericArgument::Const(e) => self.expr(e),
                        syn::GenericArgument::AssocType(a) => {
                            self.angle_args(&a.generics);
                            self.ty(&a.ty);
                        }
                        syn::GenericArgument::AssocConst(a) => {
                            self.angle_args(&a.generics);
                            self.expr(&a.value);
                        }
                        syn::GenericArgument::Constraint(c) => {
                            self.angle_args(&c.generics);
                            for b in &c.bounds {
                                self.bound(b);
                            }
                        }
                        syn::GenericArgument::Lifetime(_) => {}
                        _ => {}
                    }
                }
            }
        }
    }

    fn ty(&mut self, ty: &syn::Type) {
        match ty {
            syn::Type::Array(a) => {
                self.ty(&a.elem);
                self.expr(&a.len);
            }
            syn::Type::BareFn(f) => {
                for input in &f.inputs {
                    self.ty(&input.ty);
                }
                if let syn::ReturnType::Type(_, t) = &f.output {
                    self.ty(t);
                }
            }
            syn::Type::Group(g) => self.ty(&g.elem),
            syn::Type::ImplTrait(t) => {
                for b in &t.bounds {
                    self.bound(b);
                }
            }
            syn::Type::Paren(p) => self.ty(&p.elem),
            syn::Type::Path(p) => {
                if let Some(q) = &p.qself {
                    self.ty(&q.ty);
                }
                self.path(&p.path);
            }
            syn::Type::Ptr(p) => self.ty(&p.elem),
            syn::Type::Reference(r) => self.ty(&r.elem),
            syn::Type::Slice(s) => self.ty(&s.elem),
            syn::Type::TraitObject(t) => {
                for b in &t.bounds {
                    self.bound(b);
                }
            }
            syn::Type::Tuple(t) => {
                for e in &t.elems {
                    self.ty(e);
                }
            }
            _ => {}
        }
    }

    fn sig(&mut self, sig: &syn::Signature) {
        self.generics(&sig.generics);
        for input in &sig.inputs {
            match input {
                syn::FnArg::Receiver(r) => self.ty(&r.ty),
                syn::FnArg::Typed(t) => {
                    self.pat(&t.pat);
                    self.ty(&t.ty);
                }
            }
        }
        if let syn::ReturnType::Type(_, t) = &sig.output {
            self.ty(t);
        }
    }

    fn pat(&mut self, pat: &syn::Pat) {
        match pat {
            syn::Pat::Const(c) => self.block(&c.block),
            syn::Pat::Lit(_) => self.bump("Lit"),
            syn::Pat::Ident(i) => {
                if let Some((_, sub)) = &i.subpat {
                    self.pat(sub);
                }
            }
            syn::Pat::Or(o) => {
                for c in &o.cases {
                    self.pat(c);
                }
            }
            syn::Pat::Range(r) => {
                if let Some(e) = &r.start {
                    self.expr(e);
                }
                if let Some(e) = &r.end {
                    self.expr(e);
                }
            }
            syn::Pat::Reference(r) => self.pat(&r.pat),
            syn::Pat::Slice(s) => {
                for e in &s.elems {
                    self.pat(e);
                }
            }
            syn::Pat::Struct(s) => {
                self.path(&s.path);
                for f in &s.fields {
                    self.pat(&f.pat);
                }
            }
            syn::Pat::Tuple(t) => {
                for e in &t.elems {
                    self.pat(e);
                }
            }
            syn::Pat::TupleStruct(t) => {
                self.path(&t.path);
                for e in &t.elems {
                    self.pat(e);
                }
            }
            syn::Pat::Type(t) => {
                self.pat(&t.pat);
                self.ty(&t.ty);
            }
            _ => {}
        }
    }

    fn block(&mut self, block: &syn::Block) {
        for stmt in &block.stmts {
            self.stmt(stmt);
        }
    }

    fn stmt(&mut self, stmt: &syn::Stmt) {
        match stmt {
            syn::Stmt::Local(l) => {
                self.pat(&l.pat);
                if let Some(init) = &l.init {
                    self.expr(&init.expr);
                    if let Some((_, diverge)) = &init.diverge {
                        self.expr(diverge);
                    }
                }
            }
            syn::Stmt::Item(item) => self.item(item),
            syn::Stmt::Expr(e, _) => self.expr(e),
            syn::Stmt::Macro(_) => {}
        }
    }

    fn item(&mut self, item: &syn::Item) {
        match item {
            syn::Item::Const(c) => {
                self.generics(&c.generics);
                self.ty(&c.ty);
                self.expr(&c.expr);
            }
            syn::Item::Enum(e) => {
                self.generics(&e.generics);
                for v in &e.variants {
                    for f in &v.fields {
                        self.ty(&f.ty);
                    }
                    if let Some((_, d)) = &v.discriminant {
                        self.expr(d);
                    }
                }
            }
            syn::Item::Fn(f) => {
                self.sig(&f.sig);
                self.block(&f.block);
            }
            syn::Item::Impl(imp) => {
                self.generics(&imp.generics);
                if let Some((_, p, _)) = &imp.trait_ {
                    self.path(p);
                }
                self.ty(&imp.self_ty);
                for it in &imp.items {
                    match it {
                        syn::ImplItem::Const(c) => {
                            self.generics(&c.generics);
                            self.ty(&c.ty);
                            self.expr(&c.expr);
                        }
                        syn::ImplItem::Fn(m) => {
                            self.sig(&m.sig);
                            self.block(&m.block);
                        }
                        syn::ImplItem::Type(t) => {
                            self.generics(&t.generics);
                            self.ty(&t.ty);
                        }
                        _ => {}
                    }
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    for it in items {
                        self.item(it);
                    }
                }
            }
            syn::Item::Static(s) => {
                self.ty(&s.ty);
                self.expr(&s.expr);
            }
            syn::Item::Struct(s) => {
                self.generics(&s.generics);
                for f in &s.fields {
                    self.ty(&f.ty);
                }
            }
            syn::Item::Trait(t) => {
                self.generics(&t.generics);
                for b in &t.supertraits {
                    self.bound(b);
                }
                for it in &t.items {
                    match it {
                        syn::TraitItem::Const(c) => {
                            self.generics(&c.generics);
                            self.ty(&c.ty);
                            if let Some((_, d)) = &c.default {
                                self.expr(d);
                            }
                        }
                        syn::TraitItem::Fn(m) => {
                            self.sig(&m.sig);
                            if let Some(b) = &m.default {
                                self.block(b);
                            }
                        }
                        syn::TraitItem::Type(t) => {
                            self.generics(&t.generics);
                            for b in &t.bounds {
                                self.bound(b);
                            }
                            if let Some((_, d)) = &t.default {
                                self.ty(d);
                            }
                        }
                        _ => {}
                    }
                }
            }
            syn::Item::Type(t) => {
                self.generics(&t.generics);
                self.ty(&t.ty);
            }
            syn::Item::Union(u) => {
                self.generics(&u.generics);
                for f in &u.fields.named {
                    self.ty(&f.ty);
                }
            }
            _ => {}
        }
    }

    fn expr(&mut self, e: &syn::Expr) {
        use syn::Expr as E;
        match e {
            E::Array(a) => {
                self.bump("Array");
                for el in &a.elems {
                    self.expr(el);
                }
            }
            E::Assign(a) => {
                self.bump("Assign");
                self.expr(&a.left);
                self.expr(&a.right);
            }
            E::Async(a) => {
                self.bump("Async");
                self.block(&a.block);
            }
            E::Await(a) => {
                self.bump("Await");
                self.expr(&a.base);
            }
            E::Binary(b) => {
                let compound = matches!(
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
                self.bump(if compound { "AssignOp" } else { "Binary" });
                self.expr(&b.left);
                self.expr(&b.right);
            }
            E::Block(b) => {
                self.bump("Block");
                self.block(&b.block);
            }
            E::Break(b) => {
                self.bump("Break");
                if let Some(e) = &b.expr {
                    self.expr(e);
                }
            }
            E::Call(c) => {
                self.bump("Call");
                self.expr(&c.func);
                for a in &c.args {
                    self.expr(a);
                }
            }
            E::Cast(c) => {
                self.bump("Cast");
                self.expr(&c.expr);
                self.ty(&c.ty);
            }
            E::Closure(c) => {
                self.bump("Closure");
                for input in &c.inputs {
                    self.pat(input);
                }
                if let syn::ReturnType::Type(_, t) = &c.output {
                    self.ty(t);
                }
                self.expr(&c.body);
            }
            E::Const(c) => {
                self.bump("ConstBlock");
                self.block(&c.block);
            }
            E::Continue(_) => self.bump("Continue"),
            E::Field(f) => {
                self.bump("Field");
                self.expr(&f.base);
            }
            E::ForLoop(f) => {
                self.bump("ForLoop");
                self.pat(&f.pat);
                self.expr(&f.expr);
                self.block(&f.body);
            }
            E::Group(g) => {
                self.bump("Group");
                self.expr(&g.expr);
            }
            E::If(i) => {
                self.bump("If");
                self.expr(&i.cond);
                self.block(&i.then_branch);
                if let Some((_, els)) = &i.else_branch {
                    self.expr(els);
                }
            }
            E::Index(i) => {
                self.bump("Index");
                self.expr(&i.expr);
                self.expr(&i.index);
            }
            E::Infer(_) => self.bump("Infer"),
            E::Let(l) => {
                self.bump("Let");
                self.pat(&l.pat);
                self.expr(&l.expr);
            }
            E::Lit(_) => self.bump("Lit"),
            E::Loop(l) => {
                self.bump("Loop");
                self.block(&l.body);
            }
            E::Macro(_) => self.bump("MacCall"),
            E::Match(m) => {
                self.bump("Match");
                self.expr(&m.expr);
                for arm in &m.arms {
                    self.pat(&arm.pat);
                    if let Some((_, guard)) = &arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&arm.body);
                }
            }
            E::MethodCall(m) => {
                self.bump("MethodCall");
                self.expr(&m.receiver);
                if let Some(turbo) = &m.turbofish {
                    for arg in &turbo.args {
                        match arg {
                            syn::GenericArgument::Type(t) => self.ty(t),
                            syn::GenericArgument::Const(e) => self.expr(e),
                            _ => {}
                        }
                    }
                }
                for a in &m.args {
                    self.expr(a);
                }
            }
            E::Paren(p) => {
                self.bump("Paren");
                self.expr(&p.expr);
            }
            E::Path(p) => {
                self.bump("Path");
                if let Some(q) = &p.qself {
                    self.ty(&q.ty);
                }
                self.path(&p.path);
            }
            E::Range(r) => {
                self.bump("Range");
                if let Some(s) = &r.start {
                    self.expr(s);
                }
                if let Some(e) = &r.end {
                    self.expr(e);
                }
            }
            E::RawAddr(r) => {
                self.bump("AddrOf");
                self.expr(&r.expr);
            }
            E::Reference(r) => {
                self.bump("AddrOf");
                self.expr(&r.expr);
            }
            E::Repeat(r) => {
                self.bump("Repeat");
                self.expr(&r.expr);
                self.expr(&r.len);
            }
            E::Return(r) => {
                self.bump("Ret");
                if let Some(e) = &r.expr {
                    self.expr(e);
                }
            }
            E::Struct(s) => {
                self.bump("Struct");
                if let Some(q) = &s.qself {
                    self.ty(&q.ty);
                }
                self.path(&s.path);
                for f in &s.fields {
                    self.expr(&f.expr);
                }
                if let Some(rest) = &s.rest {
                    self.expr(rest);
                }
            }
            E::Try(t) => {
                self.bump("Try");
                self.expr(&t.expr);
            }
            E::TryBlock(t) => {
                self.bump("TryBlock");
                self.block(&t.block);
            }
            E::Tuple(t) => {
                self.bump("Tup");
                for el in &t.elems {
                    self.expr(el);
                }
            }
            E::Unary(u) => {
                self.bump("Unary");
                self.expr(&u.expr);
            }
            E::Unsafe(u) => {
                self.bump("Block");
                self.block(&u.block);
            }
            E::Verbatim(_) => self.bump("Verbatim"),
            E::While(w) => {
                self.bump("While");
                self.expr(&w.cond);
                self.block(&w.body);
            }
            E::Yield(y) => {
                self.bump("Yield");
                if let Some(e) = &y.expr {
                    self.expr(e);
                }
            }
            _ => self.bump("Other"),
        }
    }
}
