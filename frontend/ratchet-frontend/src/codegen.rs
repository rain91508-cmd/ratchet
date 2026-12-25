#![allow(dead_code)]

use crate::layouts::{rust_type, LayoutPlan};
use crate::model::{rewrite_ty_struct_insts, subst_ty, ActionDef, ActionKind, ComponentDef, FieldClass, FieldDef, HelperDef, HelperInstance, Model, PlainMethodDef, SelfKind};
use serde::{Deserialize, Serialize};
use crate::types::{align_up, eval_const_int, resolve_const_arg, resolve_type, resolve_type_with_generics, ArrayLen, IntTy, Ty};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    types, AbiParam, Block, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind,
    Type, Value,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{default_libcall_names, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use syn::visit::Visit;

const LOCAL_STRIDE: usize = 256;
const STACK_SIZE: usize = 65536;

const FAULT_SET_VALID: i32 = 1;
const FAULT_CONSUME_INVALID: i32 = 2;
const FAULT_CONSUME_TWICE: i32 = 3;
const FAULT_POISON_UNINIT: i32 = 6;
const FAULT_PEEK_INVALID: i32 = 7;
const FAULT_NEXT_PEEK_INVALID: i32 = 8;
const FAULT_NEXT_TAKE_INVALID: i32 = 9;
const FAULT_CALLER_RDY_UNBOUND: i32 = 10;
const FAULT_CALLER_CALL_NOT_RDY: i32 = 11;
const FAULT_TRY_CONSUME_TWICE: i32 = 12;
const FAULT_PEEK_MUT_INVALID: i32 = 13;
const FAULT_PEEK_MUT_CONSUMED: i32 = 14;
const FAULT_NON_EXHAUSTIVE: i32 = 99;
const FAULT_ADD_OVERFLOW: i32 = 3001;
const FAULT_SUB_OVERFLOW: i32 = 3002;
const FAULT_MUL_OVERFLOW: i32 = 3003;
const FAULT_DIV_ZERO: i32 = 3004;
const FAULT_DIV_OVERFLOW: i32 = 3005;

fn const_lookup<'a>(shared: &'a Shared, name: &str) -> Option<&'a crate::model::ConstDef> {
    let key = crate::types::resolve_name(name);
    shared
        .model
        .consts
        .get(&key)
        .or_else(|| shared.model.consts.get(name))
}
const FAULT_REM_ZERO: i32 = 3006;
const FAULT_REM_OVERFLOW: i32 = 3007;
const FAULT_NEG_OVERFLOW: i32 = 3008;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CodegenOutput {
    pub faults: Vec<(i32, String)>,
    pub bits_widths: BTreeSet<usize>,
    pub bits_slices: BTreeSet<(usize, usize)>,
    pub bits_exts: BTreeSet<(usize, usize, bool)>,
    pub bits_concat: BTreeSet<(usize, usize, usize)>,
    pub struct_binops: BTreeSet<(String, String)>,
    pub enum_makes: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    pub enum_fields: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    pub helper_instances: Vec<HelperInstance>,
    pub compiled_helpers: BTreeMap<String, usize>,
    #[serde(default)]
    pub std_shims: BTreeSet<String>,
    #[serde(default)]
    pub option_helpers: BTreeMap<String, Ty>,
    #[serde(default)]
    pub fallback_plain_methods: BTreeSet<String>,
    #[serde(default)]
    pub fallback_actions: BTreeSet<String>,
}

struct Shared<'a> {
    model: &'a Model,
    layouts: &'a LayoutPlan,
    externs: HashMap<String, FuncId>,
    faults: Vec<(i32, String)>,
    next_assert_code: i32,
    oob_codes: HashMap<usize, i32>,
    next_oob_code: i32,
    bits_widths: BTreeSet<usize>,
    bits_slices: BTreeSet<(usize, usize)>,
    bits_exts: BTreeSet<(usize, usize, bool)>,
    bits_concat: BTreeSet<(usize, usize, usize)>,
    struct_binops: BTreeSet<(String, String)>,
    enum_makes: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    enum_fields: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    helper_instances: Vec<HelperInstance>,
    std_shims: BTreeSet<String>,
    option_helpers: BTreeMap<String, Ty>,
    closure_counter: usize,
}

#[derive(Clone)]
struct Local {
    ty: Ty,
    addr: Value,
}

#[derive(Clone)]
enum ValKind {
    Scalar(Value),
    Addr(Value),
    EnumConst { enum_key: String, variant: String },
    Unit,
}

#[derive(Clone)]
struct Val {
    ty: Ty,
    kind: ValKind,
}

#[derive(Clone, Copy)]
enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Clone, Copy)]
struct LoopCtx {
    break_block: Block,
    continue_block: Block,
}

#[derive(Clone)]
struct DrainIter {
    arr_addr: Value,
    idx_addr: Value,
    end_addr: Value,
    elem_ty: Ty,
}

struct State {
    comp_name: String,
    module_path: Vec<String>,
    action_name: String,
    self_ptr: Value,
    out_ptr: Value,
    desc: Value,
    ret_ty: Ty,
    local_addrs: Vec<Value>,
    next_local_idx: usize,
    scopes: Vec<HashMap<String, Local>>,
    blocks: Vec<Block>,
    terminated: bool,
    const_values: HashMap<String, i128>,
    const_types: HashMap<String, Ty>,
    type_subst: HashMap<String, Ty>,
    impl_type: Option<String>,
    drain_iters: Vec<HashMap<String, DrainIter>>,
    loops: Vec<LoopCtx>,
    temp_guards: Vec<Value>,
    scope_guards: Vec<Vec<Value>>,
}

impl State {
    fn lookup(&self, name: &str) -> Option<Local> {
        for s in self.scopes.iter().rev() {
            if let Some(l) = s.get(name) {
                return Some(l.clone());
            }
        }
        None
    }
    fn bind(&mut self, name: String, local: Local) {
        self.scopes.last_mut().unwrap().insert(name, local);
    }
    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.drain_iters.push(HashMap::new());
        self.scope_guards.push(Vec::new());
    }
    fn pop_scope(&mut self) {
        self.scopes.pop();
        self.drain_iters.pop();
        self.scope_guards.pop();
    }
    fn lookup_drain_iter(&self, name: &str) -> Option<DrainIter> {
        for s in self.drain_iters.iter().rev() {
            if let Some(d) = s.get(name) {
                return Some(d.clone());
            }
        }
        None
    }
    fn bind_drain_iter(&mut self, name: String, d: DrainIter) {
        self.drain_iters.last_mut().unwrap().insert(name, d);
    }
}

fn state_const_vals(shared: &Shared, state: &State) -> HashMap<String, i128> {
    let mut m = shared.model.const_vals();
    for (k, v) in &state.const_values {
        m.insert(k.clone(), *v);
    }
    m
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn bits_prefix(n: usize) -> String {
    format!("__cl_bits_{n}")
}

fn bits_width_from_seg(
    seg: &syn::PathSegment,
    shared: &Shared,
    state: &State,
    expected: Option<&Ty>,
) -> Result<usize, String> {
    match &seg.arguments {
        syn::PathArguments::AngleBracketed(ab) => {
            let first = ab.args.first().ok_or("Bits needs a width argument")?;
            let consts = state_const_vals(shared, state);
            let cp: HashSet<String> = state.const_values.keys().cloned().collect();
            let len = match first {
                syn::GenericArgument::Const(e) => resolve_const_arg(e, &consts, &cp)?,
                syn::GenericArgument::Type(t) => {
                    if let syn::Type::Path(tp) = t {
                        if tp.qself.is_none() && tp.path.segments.len() == 1 {
                            let id = tp.path.segments[0].ident.to_string();
                            if let Some(v) = state.const_values.get(&id) {
                                ArrayLen::Const(*v as usize)
                            } else if let Some(c) = const_lookup(shared, &id) {
                                ArrayLen::Const(c.value as usize)
                            } else {
                                return Err(format!("unknown Bits width `{id}`"));
                            }
                        } else {
                            return Err("unsupported Bits width type".to_string());
                        }
                    } else {
                        return Err("unsupported Bits width argument".to_string());
                    }
                }
                _ => return Err("unsupported Bits width argument".to_string()),
            };
            len.const_val().ok_or_else(|| "Bits width must be concrete".to_string())
        }
        syn::PathArguments::None => match expected {
            Some(Ty::Bits(ArrayLen::Const(n))) => Ok(*n),
            _ => Err("cannot infer Bits width".to_string()),
        },
        _ => Err("unsupported Bits path arguments".to_string()),
    }
}

fn method_turbofish_const(
    m: &syn::ExprMethodCall,
    shared: &Shared,
    state: &State,
) -> Result<Option<usize>, String> {
    let Some(tf) = &m.turbofish else {
        return Ok(None);
    };
    let first = tf.args.first().ok_or("empty method turbofish")?;
    let consts = state_const_vals(shared, state);
    let cp: HashSet<String> = state.const_values.keys().cloned().collect();
    let len = match first {
        syn::GenericArgument::Const(e) => resolve_const_arg(e, &consts, &cp)?,
        syn::GenericArgument::Type(t) => {
            if let syn::Type::Path(tp) = t {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let id = tp.path.segments[0].ident.to_string();
                    if let Some(v) = state.const_values.get(&id) {
                        ArrayLen::Const(*v as usize)
                    } else if let Some(c) = const_lookup(shared, &id) {
                        ArrayLen::Const(c.value as usize)
                    } else {
                        return Err(format!("unknown const `{id}` in method turbofish"));
                    }
                } else {
                    return Err("unsupported method turbofish type".to_string());
                }
            } else {
                return Err("unsupported method turbofish argument".to_string());
            }
        }
        _ => return Err("unsupported method turbofish argument".to_string()),
    };
    Ok(Some(
        len.const_val()
            .ok_or_else(|| "method turbofish const must be concrete".to_string())?,
    ))
}

fn resolve_state_ty(
    ty: &syn::Type,
    shared: &Shared,
    state: &State,
) -> Result<Ty, String> {
    let tp: HashSet<String> = state.type_subst.keys().cloned().collect();
    let cp: HashSet<String> = state.const_values.keys().cloned().collect();
    let consts = state_const_vals(shared, state);
    let resolved = resolve_type_with_generics(
        ty,
        &consts,
        &shared.model.struct_names(),
        &shared.model.enum_names(),
        Some(&state.comp_name),
        &tp,
        &cp,
        &shared.model.generic_structs,
    )?;
    let substituted = subst_ty(&resolved, &state.type_subst, &state.const_values);
    Ok(rewrite_ty_struct_insts(&substituted, &shared.model.structs))
}

fn sysv_sig(params: &[Type], returns: &[Type]) -> Signature {
    let mut sig = Signature::new(CallConv::SystemV);
    for p in params {
        sig.params.push(AbiParam::new(*p));
    }
    for r in returns {
        sig.returns.push(AbiParam::new(*r));
    }
    sig
}

fn cl_type(ty: &Ty) -> Result<Type, String> {
    match ty {
        Ty::Bool => Ok(types::I8),
        Ty::Int(i) => match i.bits {
            8 => Ok(types::I8),
            16 => Ok(types::I16),
            32 => Ok(types::I32),
            64 => Ok(types::I64),
            128 => Ok(types::I128),
            _ => Err(format!("unsupported integer width {}", i.bits)),
        },
        Ty::Float(32) => Ok(types::F32),
        Ty::Float(64) => Ok(types::F64),
        Ty::Float(b) => Err(format!("unsupported float width {b}")),
        _ => Err(format!("type {} is not a scalar", ty.key())),
    }
}

fn emit_iconst(builder: &mut FunctionBuilder, ty: &Ty, value: i128) -> Result<Value, String> {
    let cty = cl_type(ty)?;
    if let Some(it) = ty.int() {
        if it.bits == 128 {
            let bits = value as u128;
            let lo = builder
                .ins()
                .iconst(types::I64, (bits & 0xffff_ffff_ffff_ffff) as i64);
            let hi = builder.ins().iconst(types::I64, (bits >> 64) as i64);
            return Ok(builder.ins().iconcat(lo, hi));
        }
    }
    Ok(builder.ins().iconst(cty, value as i64))
}

fn approx_size(ty: &Ty, model: &Model) -> usize {
    match ty {
        Ty::Unit => 0,
        Ty::Bool => 1,
        Ty::Int(i) => (i.bits / 8) as usize,
        Ty::Float(b) => (*b / 8) as usize,
        Ty::Enum(_) | Ty::EnumInst(_, _) => 8,
        Ty::StructInst(_, _, _) => 64,
        Ty::Struct(n) => model
            .structs
            .get(n)
            .map(|sd| {
                let mut off = 0usize;
                let mut maxa = 1usize;
                for f in &sd.fields {
                    let sz = approx_size(&f.ty, model);
                    let al = approx_align(&f.ty, model);
                    off = align_up(off, al);
                    off += sz;
                    maxa = maxa.max(al);
                }
                align_up(off, maxa)
            })
            .unwrap_or(64),
        Ty::Array(e, n) => approx_size(e, model) * n.const_val().unwrap_or(64),
        Ty::Slice(_) => 16,
        Ty::Vec(_) => 24,
        Ty::PendingBatch(e, n) => {
            let n = n.const_val().unwrap_or(8);
            approx_size(e, model) * n + 16
        }
        Ty::Bits(_) => 64,
        Ty::Param(_) => 64,
        Ty::Tuple(es) => {
            let mut off = 0usize;
            let mut maxa = 1usize;
            for e in es {
                let sz = approx_size(e, model);
                let al = approx_align(e, model);
                off = align_up(off, al);
                off += sz;
                maxa = maxa.max(al);
            }
            align_up(off, maxa)
        }
        Ty::Option(e) => 8 + approx_size(e, model),
        Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) => 8 + approx_size(e, model),
        Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => 16,
        Ty::CompHandle(_) => 8,
        Ty::String => 24,
        Ty::Box(_) => 8,
        Ty::HashMap(_, _) => 48,
        Ty::VecDeque(_) => 32,
        Ty::Result(_, _) => 64,
        Ty::Opaque(n) if n == "Sim" => 920,
        Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Slice(_)) => 16,
        Ty::Str | Ty::Opaque(_) | Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown => 8,
    }
}

fn approx_align(ty: &Ty, model: &Model) -> usize {
    match ty {
        Ty::Unit | Ty::Bool => 1,
        Ty::Int(i) => ((i.bits / 8) as usize).max(1),
        Ty::Float(b) => ((*b / 8) as usize).max(1),
        Ty::Enum(_) | Ty::EnumInst(_, _) => 1,
        Ty::StructInst(_, _, _) => 8,
        Ty::Struct(n) => model
            .structs
            .get(n)
            .map(|sd| {
                sd.fields
                    .iter()
                    .map(|f| approx_align(&f.ty, model))
                    .max()
                    .unwrap_or(1)
            })
            .unwrap_or(8),
        Ty::Array(e, _) => approx_align(e, model),
        Ty::Slice(_) => 8,
        Ty::Vec(_) => 8,
        Ty::PendingBatch(e, _) => approx_align(e, model).max(8),
        Ty::Bits(_) => 8,
        Ty::Param(_) => 8,
        Ty::Tuple(es) => es.iter().map(|e| approx_align(e, model)).max().unwrap_or(1),
        Ty::Option(e) => approx_align(e, model).max(8),
        Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) => approx_align(e, model).max(8),
        Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => 8,
        Ty::CompHandle(_) => 8,
        Ty::String | Ty::Box(_) | Ty::HashMap(_, _) | Ty::VecDeque(_) | Ty::Result(_, _) => 8,
        Ty::Str | Ty::Opaque(_) | Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown => 8,
    }
}

fn new_block(builder: &mut FunctionBuilder, state: &mut State) -> Block {
    let b = builder.create_block();
    state.blocks.push(b);
    b
}

fn switch_block(builder: &mut FunctionBuilder, state: &mut State, b: Block) {
    builder.switch_to_block(b);
    state.terminated = false;
}

fn alloc_local(_builder: &mut FunctionBuilder, state: &mut State, ty: &Ty, model: &Model) -> Result<Value, String> {
    let need = approx_size(ty, model).max(1);
    let bytes = align_up(need.max(LOCAL_STRIDE), LOCAL_STRIDE);
    let slots = (bytes / LOCAL_STRIDE).max(1);
    let idx = state.next_local_idx;
    if idx + slots > state.local_addrs.len() {
        return Err(format!(
            "stack frame overflow in {}.{} (need {} slots, have {})",
            state.comp_name,
            state.action_name,
            idx + slots,
            state.local_addrs.len()
        ));
    }
    state.next_local_idx += slots;
    Ok(state.local_addrs[idx])
}

fn load_layout(builder: &mut FunctionBuilder, shared: &Shared, state: &State, key: &str) -> Result<Value, String> {
    let idx = shared
        .layouts
        .get(key)
        .ok_or_else(|| format!("missing layout key `{key}`"))?;
    let off = (idx * 8) as i32;
    Ok(builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), state.desc, off))
}

fn size_of_ty(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
) -> Result<Value, String> {
    if matches!(ty, Ty::Bits(_)) {
        return Ok(builder.ins().iconst(types::I64, 64));
    }
    if let Some((sz, _)) = ty.size_align_const() {
        Ok(builder.ins().iconst(types::I64, sz as i64))
    } else {
        let key = format!("ty.{}.size", ty.key());
        if shared.layouts.get(&key).is_some() {
            load_layout(builder, shared, state, &key)
        } else {
            Ok(builder.ins().iconst(types::I64, approx_size(ty, &shared.model) as i64))
        }
    }
}

fn align_of_ty(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
) -> Result<Value, String> {
    if let Some((_, al)) = ty.size_align_const() {
        Ok(builder.ins().iconst(types::I64, al as i64))
    } else if matches!(ty, Ty::Bits(_)) {
        Ok(builder.ins().iconst(types::I64, 8))
    } else {
        let key = format!("ty.{}.align", ty.key());
        if shared.layouts.get(&key).is_some() {
            load_layout(builder, shared, state, &key)
        } else {
            Ok(builder.ins().iconst(types::I64, approx_align(ty, &shared.model) as i64))
        }
    }
}

fn tuple_offsets_dynamic(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    tys: &[Ty],
) -> Result<Vec<Value>, String> {
    let mut off = builder.ins().iconst(types::I64, 0);
    let mut out = Vec::with_capacity(tys.len());
    for ty in tys {
        let al = align_of_ty(builder, shared, state, ty)?;
        let one = builder.ins().iconst(types::I64, 1);
        let al_minus_1 = builder.ins().isub(al, one);
        let sum = builder.ins().iadd(off, al_minus_1);
        let neg = builder.ins().ineg(al);
        let aligned = builder.ins().band(sum, neg);
        out.push(aligned);
        let sz = size_of_ty(builder, shared, state, ty)?;
        off = builder.ins().iadd(aligned, sz);
    }
    Ok(out)
}

fn declare_extern(
    module: &mut ObjectModule,
    shared: &mut Shared,
    name: &str,
    params: &[Type],
    returns: &[Type],
) -> Result<FuncId, String> {
    if let Some(id) = shared.externs.get(name) {
        return Ok(*id);
    }
    let sig = sysv_sig(params, returns);
    let id = module
        .declare_function(name, Linkage::Import, &sig)
        .map_err(|e| format!("declare {name}: {e}"))?;
    shared.externs.insert(name.to_string(), id);
    Ok(id)
}

fn call_extern(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    name: &str,
    params: &[Type],
    returns: &[Type],
    args: &[Value],
) -> Result<Vec<Value>, String> {
    let fid = declare_extern(module, shared, name, params, returns)?;
    let fref = module.declare_func_in_func(fid, builder.func);
    let call = builder.ins().call(fref, args);
    Ok(builder.inst_results(call).to_vec())
}

fn emit_cond_fault(
    builder: &mut FunctionBuilder,
    state: &mut State,
    cond_is_fault: Value,
    code: i32,
) {
    let fault_block = new_block(builder, state);
    let ok_block = new_block(builder, state);
    builder
        .ins()
        .brif(cond_is_fault, fault_block, &[], ok_block, &[]);
    switch_block(builder, state, fault_block);
    let c = builder.ins().iconst(types::I32, code as i64);
    builder.ins().return_(&[c]);
    state.terminated = true;
    switch_block(builder, state, ok_block);
}

fn emit_dynamic_fault(
    builder: &mut FunctionBuilder,
    state: &mut State,
    code: Value,
) {
    let zero = builder.ins().iconst(types::I32, 0);
    let is_err = builder.ins().icmp(IntCC::NotEqual, code, zero);
    let fault_block = new_block(builder, state);
    let ok_block = new_block(builder, state);
    builder
        .ins()
        .brif(is_err, fault_block, &[], ok_block, &[]);
    switch_block(builder, state, fault_block);
    builder.ins().return_(&[code]);
    state.terminated = true;
    switch_block(builder, state, ok_block);
}

fn free_guard(builder: &mut FunctionBuilder, module: &mut ObjectModule, shared: &mut Shared, guard: Value) -> Result<(), String> {
    let _ = call_extern(
        builder,
        module,
        shared,
        "ratchet_guard_free",
        &[types::I64],
        &[],
        &[guard],
    )?;
    Ok(())
}

fn free_temp_guards(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
) -> Result<(), String> {
    let guards: Vec<Value> = state.temp_guards.drain(..).collect();
    for g in guards {
        free_guard(builder, module, shared, g)?;
    }
    Ok(())
}

fn emit_copy(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    dst: Value,
    src: Value,
    len: Value,
) -> Result<(), String> {
    call_extern(
        builder,
        module,
        shared,
        "__cl_copy",
        &[types::I64, types::I64, types::I64],
        &[],
        &[dst, src, len],
    )?;
    Ok(())
}

fn load_scalar(builder: &mut FunctionBuilder, val: &Val) -> Result<Value, String> {
    match &val.kind {
        ValKind::Scalar(v) => Ok(*v),
        ValKind::Addr(addr) => {
            let ty = cl_type(&val.ty)?;
            Ok(builder
                .ins()
                .load(ty, MemFlagsData::trusted(), *addr, 0))
        }
        _ => Err(format!("expected scalar value, got {}", val.ty.key())),
    }
}

fn store_scalar(builder: &mut FunctionBuilder, val: &Val, addr: Value) -> Result<(), String> {
    let v = load_scalar(builder, val)?;
    let ty = cl_type(&val.ty)?;
    builder.ins().store(MemFlagsData::trusted(), v, addr, 0);
    let _ = ty;
    Ok(())
}

fn coerce_val(builder: &mut FunctionBuilder, val: &Val, target: &Ty) -> Result<Val, String> {
    if val.ty == *target {
        return Ok(val.clone());
    }
    match (&val.ty, target) {
        (Ty::Bool, Ty::Int(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst.bits > 8 {
                builder.ins().uextend(cl_type(target)?, s)
            } else {
                s
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Int(src), Ty::Int(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst.bits < src.bits {
                builder.ins().ireduce(cl_type(target)?, s)
            } else if dst.bits > src.bits {
                if src.signed {
                    builder.ins().sextend(cl_type(target)?, s)
                } else {
                    builder.ins().uextend(cl_type(target)?, s)
                }
            } else {
                s
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Int(src), Ty::Float(_)) => {
            let s = load_scalar(builder, val)?;
            let r = if src.signed {
                builder.ins().fcvt_from_sint(cl_type(target)?, s)
            } else {
                builder.ins().fcvt_from_uint(cl_type(target)?, s)
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Float(_), Ty::Int(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst.signed {
                builder.ins().fcvt_to_sint(cl_type(target)?, s)
            } else {
                builder.ins().fcvt_to_uint(cl_type(target)?, s)
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Float(src), Ty::Float(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst < src {
                builder.ins().fdemote(cl_type(target)?, s)
            } else {
                builder.ins().fpromote(cl_type(target)?, s)
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        _ => Ok(val.clone()),
    }
}

fn enum_tag_with_state(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &State,
    enum_key: &str,
    val: &Val,
) -> Result<Value, String> {
    match &val.kind {
        ValKind::EnumConst { variant, .. } => {
            let key = format!("ty.{enum_key}.v.{variant}.tag");
            load_layout(builder, shared, state, &key)
        }
        ValKind::Addr(addr) => {
            let name = format!("__cl_enum_{enum_key}_tag");
            let res = call_extern(
                builder,
                module,
                shared,
                &name,
                &[types::I64],
                &[types::I64],
                &[*addr],
            )?;
            Ok(res[0])
        }
        _ => Err(format!("expected enum value, got {}", val.ty.key())),
    }
}

fn store_value_state(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    val: &Val,
    dst: Value,
) -> Result<(), String> {
    match &val.kind {
        ValKind::Unit => Ok(()),
        ValKind::Scalar(_) => store_scalar(builder, val, dst),
        ValKind::EnumConst { enum_key, variant } => {
            let tag_key = format!("ty.{enum_key}.v.{variant}.tag");
            let tag = load_layout(builder, shared, state, &tag_key)?;
            let fname = format!("__cl_enum_{enum_key}_from_tag");
            let res = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64, types::I64],
                &[types::I32],
                &[tag, dst],
            )?;
            emit_dynamic_fault(builder, state, res[0]);
            Ok(())
        }
        ValKind::Addr(src) => {
            if matches!(&val.ty, Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Slice(_))) {
                let len = builder.ins().iconst(types::I64, 16);
                return emit_copy(builder, module, shared, dst, *src, len);
            }
            if matches!(val.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                builder.ins().store(MemFlagsData::trusted(), *src, dst, 0);
                return Ok(());
            }
            let len = size_of_ty(builder, shared, state, &val.ty)?;
            emit_copy(builder, module, shared, dst, *src, len)
        }
    }
}

fn coerce_ref_deref(
    builder: &mut FunctionBuilder,
    val: &Val,
    expected: &Ty,
) -> Result<Val, String> {
    let (exp_inner, exp_mut) = match expected {
        Ty::Ref(i) => (i.as_ref(), false),
        Ty::RefMut(i) => (i.as_ref(), true),
        _ => return Ok(val.clone()),
    };
    let (val_inner, val_mut) = match &val.ty {
        Ty::Ref(i) => (i.as_ref(), false),
        Ty::RefMut(i) => (i.as_ref(), true),
        _ => return Ok(val.clone()),
    };
    if exp_mut != val_mut {
        return Ok(val.clone());
    }
    let Ty::Box(box_inner) = val_inner else {
        return Ok(val.clone());
    };
    if box_inner.as_ref() != exp_inner {
        return Ok(val.clone());
    }
    let ValKind::Addr(ptr_to_box) = val.kind else {
        return Ok(val.clone());
    };
    let inner_ptr = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), ptr_to_box, 0);
    Ok(Val {
        ty: expected.clone(),
        kind: ValKind::Addr(inner_ptr),
    })
}

fn lower_block(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    block: &syn::Block,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    state.push_scope();
    let mut tail: Option<Val> = None;
    let n = block.stmts.len();
    for (i, stmt) in block.stmts.iter().enumerate() {
        if state.terminated {
            break;
        }
        match stmt {
            syn::Stmt::Local(local) => {
                lower_let(builder, module, shared, state, local)?;
                free_temp_guards(builder, module, shared, state)?;
            }
            syn::Stmt::Expr(expr, semi) => {
                if semi.is_none() && i + 1 == n {
                    tail = Some(lower_expr(builder, module, shared, state, expr, expected)?);
                } else {
                    let _ = lower_expr(builder, module, shared, state, expr, None)?;
                }
                free_temp_guards(builder, module, shared, state)?;
            }
            syn::Stmt::Item(_) => {
                return Err("item statements are not supported in CL bodies".to_string());
            }
            syn::Stmt::Macro(m) => {
                let _ = lower_macro(builder, module, shared, state, &m.mac)?;
                free_temp_guards(builder, module, shared, state)?;
            }
        }
    }
    if let (Some(t), Some(v)) = (expected, tail.as_mut()) {
        *v = coerce_ref_deref(builder, v, t)?;
    }
    let scope_guards = state.scope_guards.last().cloned().unwrap_or_default();
    for g in scope_guards {
        free_guard(builder, module, shared, g)?;
    }
    state.pop_scope();
    Ok(tail.unwrap_or(Val {
        ty: Ty::Unit,
        kind: ValKind::Unit,
    }))
}

fn lower_let(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    local: &syn::Local,
) -> Result<(), String> {
    let (pat, ann_ty) = match &local.pat {
        syn::Pat::Type(pt) => {
            let ty = resolve_state_ty(&pt.ty, shared, state)?;
            (&*pt.pat, Some(ty))
        }
        p => (p, None),
    };
    let init = local
        .init
        .as_ref()
        .ok_or_else(|| "let without initializer is not supported".to_string())?;
    if let syn::Pat::Ident(pi) = pat {
        if let syn::Expr::MethodCall(mc) = &*init.expr {
            if mc.method == "drain" && mc.args.is_empty() {
                let di = lower_drain_iter_expr(builder, module, shared, state, &mc.receiver)?;
                state.bind_drain_iter(pi.ident.to_string(), di);
                return Ok(());
            }
        }
    }
    let val = lower_expr(
        builder,
        module,
        shared,
        state,
        &init.expr,
        ann_ty.as_ref(),
    )?;
    let ty = ann_ty.unwrap_or_else(|| val.ty.clone());
    if matches!(ty, Ty::Ref(_) | Ty::RefMut(_)) {
        if let Some(guard) = state.temp_guards.pop() {
            if let Some(scope) = state.scope_guards.last_mut() {
                scope.push(guard);
            }
        }
    }
    match pat {
        syn::Pat::Ident(pi) => {
            let name = pi.ident.to_string();
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            store_value_state(builder, module, shared, state, &val, addr)?;
            state.bind(name, Local { ty, addr });
            Ok(())
        }
        syn::Pat::Wild(_) => Ok(()),
        syn::Pat::Tuple(tp) => {
            let elems = ty
                .tuple_elems()
                .ok_or_else(|| "tuple pattern on non-tuple".to_string())?
                .to_vec();
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            let src = match &val.kind {
                ValKind::Addr(a) => *a,
                _ => return Err("tuple pattern initializer must be an aggregate".to_string()),
            };
            for (i, ep) in tp.elems.iter().enumerate() {
                let ety = elems[i].clone();
                let eaddr = builder.ins().iadd(src, offsets[i]);
                let laddr = alloc_local(builder, state, &ety, shared.model)?;
                let len = size_of_ty(builder, shared, state, &ety)?;
                emit_copy(builder, module, shared, laddr, eaddr, len)?;
                match ep {
                    syn::Pat::Ident(pi) => {
                        state.bind(pi.ident.to_string(), Local { ty: ety, addr: laddr });
                    }
                    syn::Pat::Wild(_) => {}
                    _ => return Err("unsupported tuple pattern element".to_string()),
                }
            }
            Ok(())
        }
        _ => Err("unsupported let pattern".to_string()),
    }
}

fn index_i64(builder: &mut FunctionBuilder, v: &Val) -> Result<Value, String> {
    let raw = load_scalar(builder, v)?;
    if let Some(it) = v.ty.int() {
        if it.bits == 64 {
            return Ok(raw);
        }
        if it.bits < 64 {
            return Ok(if it.signed {
                builder.ins().sextend(types::I64, raw)
            } else {
                builder.ins().uextend(types::I64, raw)
            });
        }
        return Ok(builder.ins().ireduce(types::I64, raw));
    }
    Ok(raw)
}

fn lower_place(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
) -> Result<(Value, Ty), String> {
    match expr {
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
            let v = lower_expr(builder, module, shared, state, &u.expr, None)?;
            let inner = match &v.ty {
                Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                _ => return Err(format!("deref of non-reference {}", v.ty.key())),
            };
            match v.kind {
                ValKind::Addr(a) => Ok((a, inner)),
                _ => Err(format!("deref of non-address {}", v.ty.key())),
            }
        }
        syn::Expr::Path(p) if p.path.segments.len() == 1 => {
            let name = p.path.segments[0].ident.to_string();
            if name == "self" {
                return Ok((state.self_ptr, Ty::Struct(state.comp_name.clone())));
            }
            let l = state
                .lookup(&name)
                .ok_or_else(|| format!("unknown local `{name}`"))?;
            if matches!(l.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                if matches!(&l.ty, Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Slice(_))) {
                    return Ok((l.addr, l.ty));
                }
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), l.addr, 0);
                return Ok((ptr, l.ty));
            }
            Ok((l.addr, l.ty))
        }
        syn::Expr::Field(f) => {
            let (base_addr, mut base_ty) = if matches!(&*f.base, syn::Expr::Call(_) | syn::Expr::MethodCall(_)) {
                let v = lower_expr(builder, module, shared, state, &f.base, None)?;
                match v.kind {
                    ValKind::Addr(a) => (a, v.ty),
                    _ => return Err("field access on non-address call result".to_string()),
                }
            } else {
                lower_place(builder, module, shared, state, &f.base)?
            };
            if let Ty::Ref(inner) | Ty::RefMut(inner) = &base_ty {
                base_ty = (**inner).clone();
            }
            let fname = match &f.member {
                syn::Member::Named(id) => id.to_string(),
                syn::Member::Unnamed(idx) => idx.index.to_string(),
            };
            if let Ty::Tuple(elems) = &base_ty {
                let idx = match &f.member {
                    syn::Member::Unnamed(i) => i.index as usize,
                    _ => return Err("named field on tuple".to_string()),
                };
                let offsets = tuple_offsets_dynamic(builder, shared, state, elems)?;
                let off = *offsets
                    .get(idx)
                    .ok_or_else(|| format!("tuple index {idx} out of range"))?;
                let addr = builder.ins().iadd(base_addr, off);
                return Ok((addr, elems[idx].clone()));
            }
            let sname = match &base_ty {
                Ty::Struct(n) => n.clone(),
                _ => return Err(format!("field access on non-struct {}", base_ty.key())),
            };
            let sd = shared
                .model
                .structs
                .get(&sname)
                .ok_or_else(|| format!("unknown struct {sname}"))?;
            let fd = sd
                .fields
                .iter()
                .find(|x| x.name == fname)
                .ok_or_else(|| format!("unknown field {sname}.{fname}"))?;
            let key = format!("ty.s_{sname}.f.{fname}.off");
            let off = load_layout(builder, shared, state, &key)?;
            let addr = builder.ins().iadd(base_addr, off);
            Ok((addr, fd.ty.clone()))
        }
        syn::Expr::Index(ix) => {
            if let syn::Expr::MethodCall(mc) = &*ix.expr {
                if mc.method == "as_slice" && mc.args.is_empty() {
                    let recv = lower_expr(builder, module, shared, state, &mc.receiver, None)?;
                    let recv_ty = match &recv.ty {
                        Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
                        t => t.clone(),
                    };
                    if let Ty::PendingBatch(elem_ty, _) = &recv_ty {
                        let recv_addr = match &recv.kind {
                            ValKind::Addr(a) => *a,
                            _ => return Err("as_slice receiver must be an address".to_string()),
                        };
                        let idx_val = lower_expr(
                            builder,
                            module,
                            shared,
                            state,
                            &ix.index,
                            Some(&Ty::Int(IntTy::usize())),
                        )?;
                        let idx = index_i64(builder, &idx_val)?;
                        let key = recv_ty.key();
                        let len_fname = format!("__cl_batch_{key}_len");
                        let len_res = call_extern(
                            builder,
                            module,
                            shared,
                            &len_fname,
                            &[types::I64],
                            &[types::I64],
                            &[recv_addr],
                        )?;
                        let len = len_res[0];
                        let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                        let oob_code = get_oob_code(shared, &recv_ty);
                        let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                        emit_cond_fault(builder, state, not_in_bounds, oob_code);
                        let entry_fname = format!("__cl_batch_{key}_entry");
                        let entry_res = call_extern(
                            builder,
                            module,
                            shared,
                            &entry_fname,
                            &[types::I64, types::I64],
                            &[types::I64],
                            &[recv_addr, idx],
                        )?;
                        return Ok((entry_res[0], (**elem_ty).clone()));
                    }
                }
            }
            let (mut base_addr, mut base_ty) = lower_place(builder, module, shared, state, &ix.expr)?;
            if let Ty::Ref(inner) | Ty::RefMut(inner) = &base_ty {
                base_ty = (**inner).clone();
            }
            if let Ty::Box(inner) = &base_ty {
                base_addr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base_addr, 0);
                base_ty = (**inner).clone();
            }
            let idx_val = lower_expr(
                builder,
                module,
                shared,
                state,
                &ix.index,
                Some(&Ty::Int(IntTy::usize())),
            )?;
            let idx = index_i64(builder, &idx_val)?;
            if let Ty::Slice(elem_ty) = &base_ty {
                let elem_ty = (**elem_ty).clone();
                let data_ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base_addr, 0);
                let len = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base_addr, 8);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let oob_code = get_oob_code(shared, &base_ty);
                let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                emit_cond_fault(builder, state, not_in_bounds, oob_code);
                let esize = size_of_ty(builder, shared, state, &elem_ty)?;
                let off = builder.ins().imul(idx, esize);
                let addr = builder.ins().iadd(data_ptr, off);
                return Ok((addr, elem_ty));
            }
            if let Ty::PendingBatch(elem_ty, _len) = &base_ty {
                let elem_ty = (**elem_ty).clone();
                let key = base_ty.key();
                let len_fname = format!("__cl_batch_{key}_len");
                let len_res = call_extern(
                    builder,
                    module,
                    shared,
                    &len_fname,
                    &[types::I64],
                    &[types::I64],
                    &[base_addr],
                )?;
                let len = len_res[0];
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let oob_code = get_oob_code(shared, &base_ty);
                let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                emit_cond_fault(builder, state, not_in_bounds, oob_code);
                let entry_fname = format!("__cl_batch_{key}_entry");
                let entry_res = call_extern(
                    builder,
                    module,
                    shared,
                    &entry_fname,
                    &[types::I64, types::I64],
                    &[types::I64],
                    &[base_addr, idx],
                )?;
                return Ok((entry_res[0], elem_ty));
            }
            if let Ty::Vec(elem_ty) = &base_ty {
                let elem_ty = (**elem_ty).clone();
                let key = base_ty.key();
                let len_fname = format!("__cl_vec_{key}_len");
                let len_res = call_extern(
                    builder,
                    module,
                    shared,
                    &len_fname,
                    &[types::I64],
                    &[types::I64],
                    &[base_addr],
                )?;
                let len = len_res[0];
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let oob_code = get_oob_code(shared, &base_ty);
                let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                emit_cond_fault(builder, state, not_in_bounds, oob_code);
                let data_fname = format!("__cl_vec_{key}_data");
                let data_res = call_extern(
                    builder,
                    module,
                    shared,
                    &data_fname,
                    &[types::I64],
                    &[types::I64],
                    &[base_addr],
                )?;
                let esize = size_of_ty(builder, shared, state, &elem_ty)?;
                let off = builder.ins().imul(idx, esize);
                let addr = builder.ins().iadd(data_res[0], off);
                return Ok((addr, elem_ty));
            }
            let (elem_ty, _len) = base_ty
                .array_elem()
                .ok_or_else(|| format!("index on non-array {}", base_ty.key()))?;
            let elem_ty = elem_ty.clone();
            let len = match &_len {
                ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                ArrayLen::Param(_) => builder.ins().iconst(types::I64, i64::MAX),
            };
            let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
            let oob_code = get_oob_code(shared, &base_ty);
            let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
            emit_cond_fault(builder, state, not_in_bounds, oob_code);
            let esize = size_of_ty(builder, shared, state, &elem_ty)?;
            let off = builder.ins().imul(idx, esize);
            let addr = builder.ins().iadd(base_addr, off);
            Ok((addr, elem_ty))
        }
        syn::Expr::Paren(p) => lower_place(builder, module, shared, state, &p.expr),
        syn::Expr::Group(g) => lower_place(builder, module, shared, state, &g.expr),
        _ => Err(format!(
            "unsupported assignment place: {}",
            quote::quote!(#expr)
        )),
    }
}

fn get_oob_code(shared: &mut Shared, ty: &Ty) -> i32 {
    let len = ty.array_elem().and_then(|(_, n)| n.const_val()).unwrap_or(0);
    if let Some(c) = shared.oob_codes.get(&len) {
        return *c;
    }
    let code = shared.next_oob_code;
    shared.next_oob_code += 1;
    shared.oob_codes.insert(len, code);
    let msg = if matches!(ty, Ty::Vec(_) | Ty::PendingBatch(_, _) | Ty::Slice(_)) {
        "index out of bounds: the len is dynamic but the index is out of range".to_string()
    } else {
        format!("index out of bounds: the len is {len} but the index is out of range")
    };
    shared.faults.push((code, msg));
    code
}

fn lower_expr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match expr {
        syn::Expr::Lit(l) => lower_lit(builder, l, expected),
        syn::Expr::Path(p) => lower_path(builder, module, shared, state, p, expected),
        syn::Expr::Unary(u) => lower_unary(builder, module, shared, state, u, expected),
        syn::Expr::Binary(b) => lower_binary(builder, module, shared, state, b, expected),
        syn::Expr::Cast(c) => lower_cast(builder, module, shared, state, c),
        syn::Expr::Field(f) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &syn::Expr::Field(f.clone()))?;
            if ty.is_scalar() {
                let v = builder
                    .ins()
                    .load(cl_type(&ty)?, MemFlagsData::trusted(), addr, 0);
                Ok(Val {
                    ty,
                    kind: ValKind::Scalar(v),
                })
            } else {
                Ok(Val {
                    ty,
                    kind: ValKind::Addr(addr),
                })
            }
        }
        syn::Expr::Index(ix) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &syn::Expr::Index(ix.clone()))?;
            if ty.is_scalar() {
                let v = builder
                    .ins()
                    .load(cl_type(&ty)?, MemFlagsData::trusted(), addr, 0);
                Ok(Val {
                    ty,
                    kind: ValKind::Scalar(v),
                })
            } else {
                Ok(Val {
                    ty,
                    kind: ValKind::Addr(addr),
                })
            }
        }
        syn::Expr::Struct(s) => lower_struct_lit(builder, module, shared, state, s, expected),
        syn::Expr::Tuple(t) => lower_tuple_lit(builder, module, shared, state, t, expected),
        syn::Expr::Array(a) => lower_array_lit(builder, module, shared, state, a, expected),
        syn::Expr::Repeat(r) => lower_repeat_lit(builder, module, shared, state, r, expected),
        syn::Expr::Call(c) => lower_call(builder, module, shared, state, c, expected),
        syn::Expr::MethodCall(m) => lower_method_call(builder, module, shared, state, m, expected),
        syn::Expr::Macro(m) => lower_macro(builder, module, shared, state, &m.mac),
        syn::Expr::If(i) => lower_if(builder, module, shared, state, i, expected),
        syn::Expr::Match(m) => lower_match(builder, module, shared, state, m, expected),
        syn::Expr::While(w) => lower_while(builder, module, shared, state, w),
        syn::Expr::Loop(l) => lower_loop(builder, module, shared, state, l),
        syn::Expr::ForLoop(f) => lower_for(builder, module, shared, state, f),
        syn::Expr::Break(b) => lower_break(builder, state, b),
        syn::Expr::Continue(c) => lower_continue(builder, state, c),
        syn::Expr::Assign(a) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &a.left)?;
            let val = lower_expr(builder, module, shared, state, &a.right, Some(&ty))?;
            store_value_state(builder, module, shared, state, &val, addr)?;
            Ok(Val {
                ty: Ty::Unit,
                kind: ValKind::Unit,
            })
        }
        syn::Expr::Reference(r) => {
            if let syn::Expr::Index(ix) = &*r.expr {
                if let syn::Expr::Range(range) = &*ix.index {
                    let (base_addr, mut base_ty) =
                        lower_place(builder, module, shared, state, &ix.expr)?;
                    if let Ty::Ref(inner) | Ty::RefMut(inner) = &base_ty {
                        base_ty = (**inner).clone();
                    }
                    let (elem_ty, arr_len) = match &base_ty {
                        Ty::Array(e, l) => ((**e).clone(), l.clone()),
                        _ => return Err(format!("slice range on non-array {}", base_ty.key())),
                    };
                    let start_val = match &range.start {
                        Some(e) => lower_expr(
                            builder,
                            module,
                            shared,
                            state,
                            e,
                            Some(&Ty::Int(IntTy::usize())),
                        )?,
                        None => Val {
                            ty: Ty::Int(IntTy::usize()),
                            kind: ValKind::Scalar(builder.ins().iconst(types::I64, 0)),
                        },
                    };
                    let start = index_i64(builder, &start_val)?;
                    let end = match &range.end {
                        Some(e) => {
                            let v = lower_expr(
                                builder,
                                module,
                                shared,
                                state,
                                e,
                                Some(&Ty::Int(IntTy::usize())),
                            )?;
                            index_i64(builder, &v)?
                        }
                        None => match &arr_len {
                            ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                            ArrayLen::Param(_) => {
                                let key = format!("ty.{}.len", base_ty.key());
                                load_layout(builder, shared, state, &key)?
                            }
                        },
                    };
                    let esize = size_of_ty(builder, shared, state, &elem_ty)?;
                    let off = builder.ins().imul(start, esize);
                    let data_ptr = builder.ins().iadd(base_addr, off);
                    let count = builder.ins().isub(end, start);
                    let fat_ty = Ty::Array(
                        Box::new(Ty::Int(IntTy::usize())),
                        ArrayLen::Const(2),
                    );
                    let fat = alloc_local(builder, state, &fat_ty, shared.model)?;
                    builder.ins().store(MemFlagsData::trusted(), data_ptr, fat, 0);
                    builder.ins().store(MemFlagsData::trusted(), count, fat, 8);
                    let ty = Ty::Ref(Box::new(Ty::Slice(Box::new(elem_ty))));
                    return Ok(Val { ty, kind: ValKind::Addr(fat) });
                }
            }
            let (addr, inner_ty) = lower_place(builder, module, shared, state, &r.expr)?;
            let ty = if r.mutability.is_some() {
                Ty::RefMut(Box::new(inner_ty))
            } else {
                Ty::Ref(Box::new(inner_ty))
            };
            Ok(Val { ty, kind: ValKind::Addr(addr) })
        }
        syn::Expr::Paren(p) => lower_expr(builder, module, shared, state, &p.expr, expected),
        syn::Expr::Group(g) => lower_expr(builder, module, shared, state, &g.expr, expected),
        syn::Expr::Block(b) => lower_block(builder, module, shared, state, &b.block, expected),
        syn::Expr::Return(r) => {
            let val = match &r.expr {
                Some(e) => Some(lower_expr(builder, module, shared, state, e, Some(&state.ret_ty.clone()))?),
                None => None,
            };
            if !state.ret_ty.is_unit() {
                if let Some(v) = val {
                    store_value_state(builder, module, shared, state, &v, state.out_ptr)?;
                }
            }
            let zero = builder.ins().iconst(types::I32, 0);
            builder.ins().return_(&[zero]);
            state.terminated = true;
            Ok(Val {
                ty: Ty::Unit,
                kind: ValKind::Unit,
            })
        }
        _ => Err(format!(
            "unsupported expression: {}",
            quote::quote!(#expr)
        )),
    }
}

fn lower_lit(
    builder: &mut FunctionBuilder,
    l: &syn::ExprLit,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match &l.lit {
        syn::Lit::Int(i) => {
            let ty = if let Some(t) = int_ty_from_suffix(i.suffix()) {
                t
            } else {
                match expected {
                    Some(Ty::Int(it)) => Ty::Int(*it),
                    _ => Ty::Int(IntTy::new(true, 32)),
                }
            };
            let v = i
                .base10_parse::<i128>()
                .map_err(|e| format!("bad int literal: {e}"))?;
            let val = emit_iconst(builder, &ty, v)?;
            Ok(Val {
                ty,
                kind: ValKind::Scalar(val),
            })
        }
        syn::Lit::Bool(b) => {
            let val = builder.ins().iconst(types::I8, if b.value { 1 } else { 0 });
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(val),
            })
        }
        syn::Lit::Float(f) => {
            let ty = if f.suffix() == "f32" { Ty::Float(32) } else { Ty::Float(64) };
            let v: f64 = f
                .base10_parse()
                .map_err(|e| format!("bad float literal: {e}"))?;
            let val = if ty == Ty::Float(32) {
                builder.ins().f32const(v as f32)
            } else {
                builder.ins().f64const(v)
            };
            Ok(Val { ty, kind: ValKind::Scalar(val) })
        }
        syn::Lit::Str(_) => Ok(Val {
            ty: Ty::Str,
            kind: ValKind::Unit,
        }),
        _ => Err(format!("unsupported literal: {}", quote::quote!(#l))),
    }
}

fn resolve_enum_variant(
    shared: &Shared,
    state: &State,
    p: &syn::ExprPath,
    expected: Option<&Ty>,
) -> Option<(Ty, String, Vec<Ty>)> {
    let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
    for i in 0..segs.len().saturating_sub(1) {
        let mut ename = segs[i].clone();
        if ename == "Self" {
            if let Some(t) = &state.impl_type {
                ename = t.clone();
            }
        }
        if let Some(target) = shared.model.type_aliases.get(&ename) {
            ename = target.clone();
        }
        let Some(ed) = shared.model.enums.get(&ename) else {
            continue;
        };
        let vname = segs[i + 1].clone();
        if !ed.variants.iter().any(|v| v == &vname) {
            continue;
        }
        let raw_fields = ed.variant_fields.get(&vname).cloned().unwrap_or_default();
        if ed.is_generic {
            let args = match expected {
                Some(Ty::EnumInst(n, ts)) if n == &ename => ts.clone(),
                _ => return None,
            };
            let mut map = HashMap::new();
            for (tp, arg) in ed.type_params.iter().zip(args.iter()) {
                map.insert(tp.clone(), arg.clone());
            }
            let fields = raw_fields
                .iter()
                .map(|t| subst_ty_simple(t, &map))
                .collect();
            return Some((Ty::EnumInst(ename, args), vname, fields));
        }
        return Some((Ty::Enum(ename), vname, raw_fields));
    }
    None
}

fn subst_ty_simple(ty: &Ty, map: &HashMap<String, Ty>) -> Ty {
    match ty {
        Ty::Param(n) => map.get(n).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Array(e, l) => Ty::Array(Box::new(subst_ty_simple(e, map)), l.clone()),
        Ty::Vec(e) => Ty::Vec(Box::new(subst_ty_simple(e, map))),
        Ty::PendingBatch(e, l) => Ty::PendingBatch(Box::new(subst_ty_simple(e, map)), l.clone()),
        Ty::Bits(l) => Ty::Bits(l.clone()),
        Ty::Tuple(es) => Ty::Tuple(es.iter().map(|e| subst_ty_simple(e, map)).collect()),
        Ty::Option(e) => Ty::Option(Box::new(subst_ty_simple(e, map))),
        Ty::Pending(e) => Ty::Pending(Box::new(subst_ty_simple(e, map))),
        Ty::Next(e) => Ty::Next(Box::new(subst_ty_simple(e, map))),
        Ty::Poison(e) => Ty::Poison(Box::new(subst_ty_simple(e, map))),
        Ty::Probe(e) => Ty::Probe(Box::new(subst_ty_simple(e, map))),
        Ty::Caller(a, r) => Ty::Caller(
            Box::new(subst_ty_simple(a, map)),
            Box::new(subst_ty_simple(r, map)),
        ),
        Ty::LatencyCaller(a, r) => Ty::LatencyCaller(
            Box::new(subst_ty_simple(a, map)),
            Box::new(subst_ty_simple(r, map)),
        ),
        Ty::Ref(e) => Ty::Ref(Box::new(subst_ty_simple(e, map))),
        Ty::RefMut(e) => Ty::RefMut(Box::new(subst_ty_simple(e, map))),
        Ty::StructInst(n, ts, cs) => Ty::StructInst(
            n.clone(),
            ts.iter().map(|t| subst_ty_simple(t, map)).collect(),
            cs.clone(),
        ),
        Ty::EnumInst(n, ts) => Ty::EnumInst(
            n.clone(),
            ts.iter().map(|t| subst_ty_simple(t, map)).collect(),
        ),
        _ => ty.clone(),
    }
}

fn lower_path(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    p: &syn::ExprPath,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if p.path.segments.len() == 2 && p.path.segments[0].ident == "Bits" {
        let vname = p.path.segments[1].ident.to_string();
        if vname == "ZERO" || vname == "ONES" {
            let n = bits_width_from_seg(&p.path.segments[0], shared, state, expected)?;
            shared.bits_widths.insert(n);
            let ty = Ty::Bits(ArrayLen::Const(n));
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            let fname = format!("{}_zero", bits_prefix(n));
            let fname = if vname == "ONES" {
                format!("{}_ones", bits_prefix(n))
            } else {
                fname
            };
            let _ = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64],
                &[],
                &[addr],
            )?;
            return Ok(Val { ty, kind: ValKind::Addr(addr) });
        }
    }
    if p.path.segments.len() == 1 {
        let name = p.path.segments[0].ident.to_string();
        if name == "self" {
            return Ok(Val {
                ty: Ty::Struct(state.comp_name.clone()),
                kind: ValKind::Addr(state.self_ptr),
            });
        }
        if let Some(l) = state.lookup(&name) {
            if matches!(l.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                if matches!(&l.ty, Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Slice(_))) {
                    return Ok(Val {
                        ty: l.ty,
                        kind: ValKind::Addr(l.addr),
                    });
                }
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), l.addr, 0);
                return Ok(Val {
                    ty: l.ty,
                    kind: ValKind::Addr(ptr),
                });
            }
            if l.ty.is_scalar() {
                let v = builder
                    .ins()
                    .load(cl_type(&l.ty)?, MemFlagsData::trusted(), l.addr, 0);
                return Ok(Val {
                    ty: l.ty,
                    kind: ValKind::Scalar(v),
                });
            }
            return Ok(Val {
                ty: l.ty,
                kind: ValKind::Addr(l.addr),
            });
        }
        if let Some(v) = state.const_values.get(&name).copied() {
            let ty = state
                .const_types
                .get(&name)
                .cloned()
                .unwrap_or(Ty::Int(IntTy::usize()));
            let val = emit_iconst(builder, &ty, v)?;
            return Ok(Val {
                ty,
                kind: ValKind::Scalar(val),
            });
        }
        if let Some(c) = const_lookup(shared, &name) {
            let ty = rewrite_ty_struct_insts(&c.ty, &shared.model.structs);
            if ty.is_scalar() {
                let v = emit_iconst(builder, &ty, c.value)?;
                return Ok(Val {
                    ty,
                    kind: ValKind::Scalar(v),
                });
            }
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            let fname = format!("__cl_const_{}", crate::layouts::sanitize(&crate::types::resolve_name(&name)));
            let _ = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64],
                &[],
                &[addr],
            )?;
            return Ok(Val { ty, kind: ValKind::Addr(addr) });
        }
        if name == "None" {
            let ty = expected
                .cloned()
                .ok_or_else(|| "cannot infer Option type for None".to_string())?;
            if !ty.is_option() {
                return Err("None used with non-Option expected type".to_string());
            }
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            let fname = option_helper(shared, &ty, "none")?;
            let _ = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64],
                &[],
                &[addr],
            )?;
            return Ok(Val {
                ty,
                kind: ValKind::Addr(addr),
            });
        }
        return Err(format!("unknown path `{name}`"));
    }
    if p.path.segments.len() == 2 {
        let tname = p.path.segments[0].ident.to_string();
        let cname = p.path.segments[1].ident.to_string();
        if let Some((ty, expr)) = shared
            .model
            .assoc_consts
            .get(&(tname, cname))
            .cloned()
        {
            return lower_expr(builder, module, shared, state, &expr, Some(&ty));
        }
    }
    if let Some((ety, vname, fields)) = resolve_enum_variant(shared, state, p, expected) {
        if fields.is_empty() {
            return Ok(Val {
                ty: ety.clone(),
                kind: ValKind::EnumConst {
                    enum_key: ety.key(),
                    variant: vname,
                },
            });
        }
    }
    Err(format!("unsupported path {}", quote::quote!(#p)))
}

fn lower_unary(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    u: &syn::ExprUnary,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match u.op {
        syn::UnOp::Deref(_) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &syn::Expr::Unary(u.clone()))?;
            if ty.is_scalar() {
                let v = builder.ins().load(cl_type(&ty)?, MemFlagsData::trusted(), addr, 0);
                Ok(Val { ty, kind: ValKind::Scalar(v) })
            } else {
                Ok(Val { ty, kind: ValKind::Addr(addr) })
            }
        }
        syn::UnOp::Not(_) => {
            let v = lower_expr(builder, module, shared, state, &u.expr, Some(&Ty::Bool))?;
            if let Ty::Bits(ArrayLen::Const(n)) = &v.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let vp = val_ptr(builder, module, shared, state, &v)?;
                let out_ty = Ty::Bits(ArrayLen::Const(n));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let fname = format!("{}_not", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[],
                    &[vp, out_addr],
                )?;
                return Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) });
            }
            let s = load_scalar(builder, &v)?;
            if let Some(it) = v.ty.int() {
                let r = builder.ins().bnot(s);
                let _ = it;
                return Ok(Val {
                    ty: v.ty.clone(),
                    kind: ValKind::Scalar(r),
                });
            }
            let zero = builder.ins().iconst(types::I8, 0);
            let r = builder.ins().icmp(IntCC::Equal, s, zero);
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(r),
            })
        }
        syn::UnOp::Neg(_) => {
            let v = lower_expr(builder, module, shared, state, &u.expr, expected)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &v.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let vp = val_ptr(builder, module, shared, state, &v)?;
                let out_ty = Ty::Bits(ArrayLen::Const(n));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let fname = format!("{}_neg", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[],
                    &[vp, out_addr],
                )?;
                return Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) });
            }
            let ty = v.ty.clone();
            let it = ty.int().ok_or("negation on non-integer")?;
            let s = load_scalar(builder, &v)?;
            if it.signed {
                let min = if it.bits == 128 {
                    emit_iconst(builder, &ty, i128::MIN)?
                } else {
                    let m = if it.bits == 64 {
                        i64::MIN
                    } else {
                        -(1i64 << (it.bits - 1))
                    };
                    emit_iconst(builder, &ty, m as i128)?
                };
                let is_min = builder.ins().icmp(IntCC::Equal, s, min);
                emit_cond_fault(builder, state, is_min, FAULT_NEG_OVERFLOW);
            }
            let r = builder.ins().ineg(s);
            Ok(Val {
                ty,
                kind: ValKind::Scalar(r),
            })
        }
        _ => Err("unsupported unary op".to_string()),
    }
}

fn lower_binary(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    b: &syn::ExprBinary,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match b.op {
        syn::BinOp::And(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, Some(&Ty::Bool))?;
            let lv = load_scalar(builder, &l)?;
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            let rhs_block = new_block(builder, state);
            let done_block = new_block(builder, state);
            let zero = builder.ins().iconst(types::I8, 0);
            builder.ins().store(MemFlagsData::trusted(), zero, res_addr, 0);
            let l_false = builder.ins().icmp(IntCC::Equal, lv, zero);
            builder
                .ins()
                .brif(l_false, done_block, &[], rhs_block, &[]);
            switch_block(builder, state, rhs_block);
            let r = lower_expr(builder, module, shared, state, &b.right, Some(&Ty::Bool))?;
            let rv = load_scalar(builder, &r)?;
            builder.ins().store(MemFlagsData::trusted(), rv, res_addr, 0);
            builder.ins().jump(done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, done_block);
            let out = builder
                .ins()
                .load(types::I8, MemFlagsData::trusted(), res_addr, 0);
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(out),
            })
        }
        syn::BinOp::Or(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, Some(&Ty::Bool))?;
            let lv = load_scalar(builder, &l)?;
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            let rhs_block = new_block(builder, state);
            let done_block = new_block(builder, state);
            let zero = builder.ins().iconst(types::I8, 0);
            let one = builder.ins().iconst(types::I8, 1);
            builder.ins().store(MemFlagsData::trusted(), one, res_addr, 0);
            let l_true = builder.ins().icmp(IntCC::NotEqual, lv, zero);
            builder
                .ins()
                .brif(l_true, done_block, &[], rhs_block, &[]);
            switch_block(builder, state, rhs_block);
            let r = lower_expr(builder, module, shared, state, &b.right, Some(&Ty::Bool))?;
            let rv = load_scalar(builder, &r)?;
            builder.ins().store(MemFlagsData::trusted(), rv, res_addr, 0);
            builder.ins().jump(done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, done_block);
            let out = builder
                .ins()
                .load(types::I8, MemFlagsData::trusted(), res_addr, 0);
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(out),
            })
        }
        syn::BinOp::AddAssign(_)
        | syn::BinOp::SubAssign(_)
        | syn::BinOp::MulAssign(_)
        | syn::BinOp::DivAssign(_)
        | syn::BinOp::RemAssign(_)
        | syn::BinOp::BitAndAssign(_)
        | syn::BinOp::BitOrAssign(_)
        | syn::BinOp::BitXorAssign(_) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &b.left)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let rhs = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let rhs_ptr = val_ptr(builder, module, shared, state, &rhs)?;
                let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                let op = match b.op {
                    syn::BinOp::AddAssign(_) => "add",
                    syn::BinOp::SubAssign(_) => "sub",
                    syn::BinOp::BitAndAssign(_) => "and",
                    syn::BinOp::BitOrAssign(_) => "or",
                    syn::BinOp::BitXorAssign(_) => "xor",
                    _ => return Err("unsupported Bits assign op".to_string()),
                };
                let fname = format!("{}_{op}", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[addr, rhs_ptr, out_addr],
                )?;
                let len64 = builder.ins().iconst(types::I64, 64);
                emit_copy(builder, module, shared, addr, out_addr, len64)?;
                return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
            }
            let cur = builder
                .ins()
                .load(cl_type(&ty)?, MemFlagsData::trusted(), addr, 0);
            let cur_val = Val {
                ty: ty.clone(),
                kind: ValKind::Scalar(cur),
            };
            let rhs = lower_expr(builder, module, shared, state, &b.right, Some(&ty))?;
            let res = match b.op {
                syn::BinOp::AddAssign(_)
                | syn::BinOp::SubAssign(_)
                | syn::BinOp::MulAssign(_)
                | syn::BinOp::DivAssign(_)
                | syn::BinOp::RemAssign(_) => {
                    let op = match b.op {
                        syn::BinOp::AddAssign(_) => ArithOp::Add,
                        syn::BinOp::SubAssign(_) => ArithOp::Sub,
                        syn::BinOp::MulAssign(_) => ArithOp::Mul,
                        syn::BinOp::DivAssign(_) => ArithOp::Div,
                        syn::BinOp::RemAssign(_) => ArithOp::Rem,
                        _ => unreachable!(),
                    };
                    emit_arith(builder, module, shared, state, op, &cur_val, &rhs)?
                }
                syn::BinOp::BitAndAssign(_)
                | syn::BinOp::BitOrAssign(_)
                | syn::BinOp::BitXorAssign(_) => {
                    let rv = load_scalar(builder, &rhs)?;
                    let v = match b.op {
                        syn::BinOp::BitAndAssign(_) => builder.ins().band(cur, rv),
                        syn::BinOp::BitOrAssign(_) => builder.ins().bor(cur, rv),
                        syn::BinOp::BitXorAssign(_) => builder.ins().bxor(cur, rv),
                        _ => unreachable!(),
                    };
                    Val { ty: ty.clone(), kind: ValKind::Scalar(v) }
                }
                _ => unreachable!(),
            };
            store_scalar(builder, &res, addr)?;
            Ok(Val {
                ty: Ty::Unit,
                kind: ValKind::Unit,
            })
        }
        syn::BinOp::Add(_)
        | syn::BinOp::Sub(_)
        | syn::BinOp::Mul(_)
        | syn::BinOp::Div(_)
        | syn::BinOp::Rem(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, expected)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &l.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                let op = match b.op {
                    syn::BinOp::Add(_) => "add",
                    syn::BinOp::Sub(_) => "sub",
                    syn::BinOp::Mul(_) => "mul",
                    _ => return Err("Bits division/remainder is not supported".to_string()),
                };
                let fname = format!("{}_{op}", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[lp, rp, out_addr],
                )?;
                return Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) });
            }
            if let Ty::Struct(_) = &l.ty {
                let op = match b.op {
                    syn::BinOp::Add(_) => "add",
                    syn::BinOp::Sub(_) => "sub",
                    syn::BinOp::Mul(_) => "mul",
                    syn::BinOp::Div(_) => "div",
                    syn::BinOp::Rem(_) => "rem",
                    _ => unreachable!(),
                };
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let out_addr = alloc_local(builder, state, &l.ty, shared.model)?;
                let tykey = l.ty.key();
                shared.struct_binops.insert((tykey.clone(), op.to_string()));
                let fname = format!("__cl_op_{op}_{tykey}");
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[lp, rp, out_addr],
                )?;
                return Ok(Val { ty: l.ty.clone(), kind: ValKind::Addr(out_addr) });
            }
            if let Ty::Float(_) = &l.ty {
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
                let lv = load_scalar(builder, &l)?;
                let rv = load_scalar(builder, &r)?;
                let v = match b.op {
                    syn::BinOp::Add(_) => builder.ins().fadd(lv, rv),
                    syn::BinOp::Sub(_) => builder.ins().fsub(lv, rv),
                    syn::BinOp::Mul(_) => builder.ins().fmul(lv, rv),
                    syn::BinOp::Div(_) => builder.ins().fdiv(lv, rv),
                    _ => return Err("unsupported float arithmetic op".to_string()),
                };
                return Ok(Val { ty: l.ty.clone(), kind: ValKind::Scalar(v) });
            }
            let rty = if l.ty.is_int() {
                l.ty.clone()
            } else if let Some(Ty::Int(it)) = expected {
                Ty::Int(*it)
            } else {
                return Err("arithmetic on non-integer".to_string());
            };
            let r = lower_expr(builder, module, shared, state, &b.right, Some(&rty))?;
            let (l, r) = if l.ty.is_int() && r.ty.is_int() && l.ty != r.ty {
                let target = match (&l.ty, &r.ty) {
                    (Ty::Int(a), Ty::Int(b)) => {
                        if a.bits < b.bits { r.ty.clone() } else { l.ty.clone() }
                    }
                    _ => l.ty.clone(),
                };
                let l2 = coerce_val(builder, &l, &target)?;
                let r2 = coerce_val(builder, &r, &target)?;
                (l2, r2)
            } else {
                (l, r)
            };
            let op = match b.op {
                syn::BinOp::Add(_) => ArithOp::Add,
                syn::BinOp::Sub(_) => ArithOp::Sub,
                syn::BinOp::Mul(_) => ArithOp::Mul,
                syn::BinOp::Div(_) => ArithOp::Div,
                syn::BinOp::Rem(_) => ArithOp::Rem,
                _ => unreachable!(),
            };
            emit_arith(builder, module, shared, state, op, &l, &r)
        }
        syn::BinOp::BitAnd(_)
        | syn::BinOp::BitOr(_)
        | syn::BinOp::BitXor(_)
        | syn::BinOp::Shl(_)
        | syn::BinOp::Shr(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, expected)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &l.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                let fname = match b.op {
                    syn::BinOp::BitAnd(_) => format!("{}_and", bits_prefix(n)),
                    syn::BinOp::BitOr(_) => format!("{}_or", bits_prefix(n)),
                    syn::BinOp::BitXor(_) => format!("{}_xor", bits_prefix(n)),
                    syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => {
                        let r = lower_expr(
                            builder,
                            module,
                            shared,
                            state,
                            &b.right,
                            Some(&Ty::Int(IntTy::usize())),
                        )?;
                        let sh = load_scalar(builder, &r)?;
                        let op = if matches!(b.op, syn::BinOp::Shl(_)) { "shl" } else { "shr" };
                        let fname = format!("{}_{op}", bits_prefix(n));
                        let _ = call_extern(
                            builder,
                            module,
                            shared,
                            &fname,
                            &[types::I64, types::I64, types::I64],
                            &[],
                            &[lp, sh, out_addr],
                        )?;
                        return Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) });
                    }
                    _ => unreachable!(),
                };
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[lp, rp, out_addr],
                )?;
                return Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) });
            }
            if matches!(l.ty, Ty::Bool) {
                let lv = load_scalar(builder, &l)?;
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&Ty::Bool))?;
                let rv = load_scalar(builder, &r)?;
                let v = match b.op {
                    syn::BinOp::BitAnd(_) => builder.ins().band(lv, rv),
                    syn::BinOp::BitOr(_) => builder.ins().bor(lv, rv),
                    syn::BinOp::BitXor(_) => builder.ins().bxor(lv, rv),
                    _ => return Err("unsupported bool bitwise op".to_string()),
                };
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(v) });
            }
            if l.ty.is_int() {
                let lv = load_scalar(builder, &l)?;
                let r = lower_expr(builder, module, shared, state, &b.right, None)?;
                let rv_raw = load_scalar(builder, &r)?;
                let lty = l.ty.int().unwrap();
                let rty = r.ty.int().ok_or("bitwise shift amount must be integer")?;
                let rv = if rty.bits < lty.bits {
                    if rty.signed {
                        builder.ins().sextend(cl_type(&l.ty)?, rv_raw)
                    } else {
                        builder.ins().uextend(cl_type(&l.ty)?, rv_raw)
                    }
                } else if rty.bits > lty.bits {
                    builder.ins().ireduce(cl_type(&l.ty)?, rv_raw)
                } else {
                    rv_raw
                };
                let v = match b.op {
                    syn::BinOp::BitAnd(_) => builder.ins().band(lv, rv),
                    syn::BinOp::BitOr(_) => builder.ins().bor(lv, rv),
                    syn::BinOp::BitXor(_) => builder.ins().bxor(lv, rv),
                    syn::BinOp::Shl(_) => builder.ins().ishl(lv, rv),
                    syn::BinOp::Shr(_) => {
                        if lty.signed {
                            builder.ins().sshr(lv, rv)
                        } else {
                            builder.ins().ushr(lv, rv)
                        }
                    }
                    _ => unreachable!(),
                };
                return Ok(Val { ty: l.ty.clone(), kind: ValKind::Scalar(v) });
            }
            Err(format!("unsupported binary op: {}", quote::quote!(#b.op)))
        }
        syn::BinOp::Eq(_)
        | syn::BinOp::Ne(_)
        | syn::BinOp::Lt(_)
        | syn::BinOp::Le(_)
        | syn::BinOp::Gt(_)
        | syn::BinOp::Ge(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, None)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &l.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let fname = format!("{}_cmp", bits_prefix(n));
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[types::I32],
                    &[lp, rp],
                )?;
                let zero = builder.ins().iconst(types::I32, 0);
                let cc = match b.op {
                    syn::BinOp::Eq(_) => IntCC::Equal,
                    syn::BinOp::Ne(_) => IntCC::NotEqual,
                    syn::BinOp::Lt(_) => IntCC::SignedLessThan,
                    syn::BinOp::Le(_) => IntCC::SignedLessThanOrEqual,
                    syn::BinOp::Gt(_) => IntCC::SignedGreaterThan,
                    syn::BinOp::Ge(_) => IntCC::SignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let v = builder.ins().icmp(cc, res[0], zero);
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(v) });
            }
            let mut l = l;
            let mut r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
            if let (Some(li), Some(ri)) = (l.ty.int(), r.ty.int()) {
                if l.ty != r.ty {
                    let bits = li.bits.max(ri.bits);
                    let signed = li.signed && ri.signed;
                    let target = Ty::Int(IntTy::new(signed, bits));
                    l = coerce_val(builder, &l, &target)?;
                    r = coerce_val(builder, &r, &target)?;
                }
            }
            if l.ty.is_enum() {
                let ekey = l.ty.key();
                let lt = enum_tag_with_state(builder, module, shared, state, &ekey, &l)?;
                let rt = enum_tag_with_state(builder, module, shared, state, &ekey, &r)?;
                let cc = match b.op {
                    syn::BinOp::Eq(_) => IntCC::Equal,
                    syn::BinOp::Ne(_) => IntCC::NotEqual,
                    _ => return Err("ordering comparison on enum".to_string()),
                };
                let v = builder.ins().icmp(cc, lt, rt);
                return Ok(Val {
                    ty: Ty::Bool,
                    kind: ValKind::Scalar(v),
                });
            }
            if l.ty.is_scalar() {
                let lv = load_scalar(builder, &l)?;
                let rv = load_scalar(builder, &r)?;
                let cc = match (&l.ty, &b.op) {
                    (Ty::Bool, syn::BinOp::Eq(_)) => IntCC::Equal,
                    (Ty::Bool, syn::BinOp::Ne(_)) => IntCC::NotEqual,
                    (Ty::Int(_), syn::BinOp::Eq(_)) => IntCC::Equal,
                    (Ty::Int(_), syn::BinOp::Ne(_)) => IntCC::NotEqual,
                    (Ty::Int(it), syn::BinOp::Lt(_)) => {
                        if it.signed { IntCC::SignedLessThan } else { IntCC::UnsignedLessThan }
                    }
                    (Ty::Int(it), syn::BinOp::Le(_)) => {
                        if it.signed { IntCC::SignedLessThanOrEqual } else { IntCC::UnsignedLessThanOrEqual }
                    }
                    (Ty::Int(it), syn::BinOp::Gt(_)) => {
                        if it.signed { IntCC::SignedGreaterThan } else { IntCC::UnsignedGreaterThan }
                    }
                    (Ty::Int(it), syn::BinOp::Ge(_)) => {
                        if it.signed { IntCC::SignedGreaterThanOrEqual } else { IntCC::UnsignedGreaterThanOrEqual }
                    }
                    _ => return Err("unsupported comparison".to_string()),
                };
                let v = builder.ins().icmp(cc, lv, rv);
                return Ok(Val {
                    ty: Ty::Bool,
                    kind: ValKind::Scalar(v),
                });
            }
            Err(format!("comparison on unsupported type {}", l.ty.key()))
        }
        _ => Err(format!("unsupported binary op: {}", quote::quote!(#b.op))),
    }
}

fn emit_int_add_overflow(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    it: &IntTy,
    lv: Value,
    rv: Value,
) -> Result<(Value, Value), String> {
    if it.bits == 128 {
        let zero = emit_iconst(builder, ty, 0)?;
        let res = builder.ins().iadd(lv, rv);
        let ov = if it.signed {
            let a = builder.ins().bxor(lv, res);
            let b = builder.ins().bxor(rv, res);
            let t = builder.ins().band(a, b);
            builder.ins().icmp(IntCC::SignedLessThan, t, zero)
        } else {
            builder.ins().icmp(IntCC::UnsignedLessThan, res, lv)
        };
        return Ok((res, ov));
    }
    Ok(if it.signed {
        builder.ins().sadd_overflow(lv, rv)
    } else {
        builder.ins().uadd_overflow(lv, rv)
    })
}

fn emit_int_sub_overflow(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    it: &IntTy,
    lv: Value,
    rv: Value,
) -> Result<(Value, Value), String> {
    if it.bits == 128 {
        let zero = emit_iconst(builder, ty, 0)?;
        let res = builder.ins().isub(lv, rv);
        let ov = if it.signed {
            let a = builder.ins().bxor(lv, rv);
            let b = builder.ins().bxor(lv, res);
            let t = builder.ins().band(a, b);
            builder.ins().icmp(IntCC::SignedLessThan, t, zero)
        } else {
            builder.ins().icmp(IntCC::UnsignedLessThan, lv, rv)
        };
        return Ok((res, ov));
    }
    Ok(if it.signed {
        builder.ins().ssub_overflow(lv, rv)
    } else {
        builder.ins().usub_overflow(lv, rv)
    })
}

fn emit_int_mul_overflow(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    it: &IntTy,
    lv: Value,
    rv: Value,
) -> Result<(Value, Value), String> {
    if it.bits == 128 {
        let zero = emit_iconst(builder, ty, 0)?;
        if it.signed {
            let sign_a = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
            let sign_b = builder.ins().icmp(IntCC::SignedLessThan, rv, zero);
            let neg_a = builder.ins().ineg(lv);
            let neg_b = builder.ins().ineg(rv);
            let abs_a = builder.ins().select(sign_a, neg_a, lv);
            let abs_b = builder.ins().select(sign_b, neg_b, rv);
            let (low, h_lo, h_hi) = emit_umul128_limbs(builder, abs_a, abs_b);
            let z64 = builder.ins().iconst(types::I64, 0);
            let h_lo_nz = builder.ins().icmp(IntCC::NotEqual, h_lo, z64);
            let h_hi_nz = builder.ins().icmp(IntCC::NotEqual, h_hi, z64);
            let h_nz = builder.ins().bor(h_lo_nz, h_hi_nz);
            let sign_diff = builder.ins().icmp(IntCC::NotEqual, sign_a, sign_b);
            let max_lo = builder.ins().iconst(types::I64, -1);
            let max_hi = builder.ins().iconst(types::I64, i64::MAX);
            let max_signed = builder.ins().iconcat(max_lo, max_hi);
            let min_lo = builder.ins().iconst(types::I64, 0);
            let min_hi = builder.ins().iconst(types::I64, i64::MIN);
            let min_mag = builder.ins().iconcat(min_lo, min_hi);
            let limit = builder.ins().select(sign_diff, min_mag, max_signed);
            let too_big = builder.ins().icmp(IntCC::UnsignedGreaterThan, low, limit);
            let ov = builder.ins().bor(h_nz, too_big);
            let neg_low = builder.ins().ineg(low);
            let res = builder.ins().select(sign_diff, neg_low, low);
            return Ok((res, ov));
        }
        let (low, h_lo, h_hi) = emit_umul128_limbs(builder, lv, rv);
        let z64 = builder.ins().iconst(types::I64, 0);
        let h_lo_nz = builder.ins().icmp(IntCC::NotEqual, h_lo, z64);
        let h_hi_nz = builder.ins().icmp(IntCC::NotEqual, h_hi, z64);
        let h_nz = builder.ins().bor(h_lo_nz, h_hi_nz);
        return Ok((low, h_nz));
    }
    Ok(if it.signed {
        builder.ins().smul_overflow(lv, rv)
    } else {
        builder.ins().umul_overflow(lv, rv)
    })
}

fn emit_umul128_limbs(
    builder: &mut FunctionBuilder,
    a: Value,
    b: Value,
) -> (Value, Value, Value) {
    let (a0, a1) = builder.ins().isplit(a);
    let (b0, b1) = builder.ins().isplit(b);
    let p00_lo = builder.ins().imul(a0, b0);
    let p00_hi = builder.ins().umulhi(a0, b0);
    let p01_lo = builder.ins().imul(a0, b1);
    let p01_hi = builder.ins().umulhi(a0, b1);
    let p10_lo = builder.ins().imul(a1, b0);
    let p10_hi = builder.ins().umulhi(a1, b0);
    let p11_lo = builder.ins().imul(a1, b1);
    let p11_hi = builder.ins().umulhi(a1, b1);
    let (m1, c1) = builder.ins().uadd_overflow(p00_hi, p01_lo);
    let (m2, c2) = builder.ins().uadd_overflow(m1, p10_lo);
    let c1 = builder.ins().uextend(types::I64, c1);
    let c2 = builder.ins().uextend(types::I64, c2);
    let (h1, hc1) = builder.ins().uadd_overflow(p11_lo, p01_hi);
    let (h2, hc2) = builder.ins().uadd_overflow(h1, p10_hi);
    let (h3, hc3) = builder.ins().uadd_overflow(h2, c1);
    let (h4, hc4) = builder.ins().uadd_overflow(h3, c2);
    let hc1 = builder.ins().uextend(types::I64, hc1);
    let hc2 = builder.ins().uextend(types::I64, hc2);
    let hc3 = builder.ins().uextend(types::I64, hc3);
    let hc4 = builder.ins().uextend(types::I64, hc4);
    let (hh1, _) = builder.ins().uadd_overflow(p11_hi, hc1);
    let (hh2, _) = builder.ins().uadd_overflow(hh1, hc2);
    let (hh3, _) = builder.ins().uadd_overflow(hh2, hc3);
    let (hh4, _) = builder.ins().uadd_overflow(hh3, hc4);
    let low = builder.ins().iconcat(p00_lo, m2);
    (low, h4, hh4)
}

fn emit_arith(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    op: ArithOp,
    l: &Val,
    r: &Val,
) -> Result<Val, String> {
    let ty = l.ty.clone();
    let it = ty.int().ok_or("arithmetic on non-integer")?;
    let lv = load_scalar(builder, l)?;
    let rv = load_scalar(builder, r)?;
    if it.bits == 128 {
        let (res, fault) = match op {
            ArithOp::Add => {
                let (res, ov) = emit_int_add_overflow(builder, &ty, &it, lv, rv)?;
                (res, Some((ov, FAULT_ADD_OVERFLOW)))
            }
            ArithOp::Sub => {
                let (res, ov) = emit_int_sub_overflow(builder, &ty, &it, lv, rv)?;
                (res, Some((ov, FAULT_SUB_OVERFLOW)))
            }
            ArithOp::Mul => {
                let (res, ov) = emit_int_mul_overflow(builder, &ty, &it, lv, rv)?;
                (res, Some((ov, FAULT_MUL_OVERFLOW)))
            }
            ArithOp::Div | ArithOp::Rem => {
                let zero = emit_iconst(builder, &ty, 0)?;
                let is_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
                let zero_fault = if matches!(op, ArithOp::Div) {
                    FAULT_DIV_ZERO
                } else {
                    FAULT_REM_ZERO
                };
                emit_cond_fault(builder, state, is_zero, zero_fault);
                if it.signed {
                    let min = emit_iconst(builder, &ty, i128::MIN)?;
                    let neg1 = emit_iconst(builder, &ty, -1)?;
                    let is_min = builder.ins().icmp(IntCC::Equal, lv, min);
                    let is_neg1 = builder.ins().icmp(IntCC::Equal, rv, neg1);
                    let both = builder.ins().band(is_min, is_neg1);
                    let ovf_fault = if matches!(op, ArithOp::Div) {
                        FAULT_DIV_OVERFLOW
                    } else {
                        FAULT_REM_OVERFLOW
                    };
                    emit_cond_fault(builder, state, both, ovf_fault);
                }
                let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                let (l_lo, l_hi) = builder.ins().isplit(lv);
                let (r_lo, r_hi) = builder.ins().isplit(rv);
                let fname = match (op, it.signed) {
                    (ArithOp::Div, true) => "__cl_i128_div",
                    (ArithOp::Div, false) => "__cl_u128_div",
                    (ArithOp::Rem, true) => "__cl_i128_rem",
                    (ArithOp::Rem, false) => "__cl_u128_rem",
                    _ => unreachable!(),
                };
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    fname,
                    &[types::I64, types::I64, types::I64, types::I64, types::I64],
                    &[],
                    &[l_lo, l_hi, r_lo, r_hi, out_addr],
                )?;
                let res = builder
                    .ins()
                    .load(types::I128, MemFlagsData::trusted(), out_addr, 0);
                return Ok(Val {
                    ty,
                    kind: ValKind::Scalar(res),
                });
            }
        };
        if let Some((ov, code)) = fault {
            emit_cond_fault(builder, state, ov, code);
        }
        return Ok(Val {
            ty,
            kind: ValKind::Scalar(res),
        });
    }
    let cty = cl_type(&ty)?;
    let (res, fault) = match op {
        ArithOp::Add => {
            let (res, ov) = if it.signed {
                builder.ins().sadd_overflow(lv, rv)
            } else {
                builder.ins().uadd_overflow(lv, rv)
            };
            (res, Some((ov, FAULT_ADD_OVERFLOW)))
        }
        ArithOp::Sub => {
            let (res, ov) = if it.signed {
                builder.ins().ssub_overflow(lv, rv)
            } else {
                builder.ins().usub_overflow(lv, rv)
            };
            (res, Some((ov, FAULT_SUB_OVERFLOW)))
        }
        ArithOp::Mul => {
            let (res, ov) = if it.signed {
                builder.ins().smul_overflow(lv, rv)
            } else {
                builder.ins().umul_overflow(lv, rv)
            };
            (res, Some((ov, FAULT_MUL_OVERFLOW)))
        }
        ArithOp::Div => {
            let zero = builder.ins().iconst(cty, 0);
            let is_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
            emit_cond_fault(builder, state, is_zero, FAULT_DIV_ZERO);
            if it.signed {
                let min = if it.bits == 64 {
                    i64::MIN
                } else {
                    -(1i64 << (it.bits - 1))
                };
                let is_min = builder.ins().icmp_imm_s(IntCC::Equal, lv, min);
                let neg1 = builder.ins().iconst(cty, -1);
                let is_neg1 = builder.ins().icmp(IntCC::Equal, rv, neg1);
                let both = builder.ins().band(is_min, is_neg1);
                emit_cond_fault(builder, state, both, FAULT_DIV_OVERFLOW);
                let res = builder.ins().sdiv(lv, rv);
                (res, None)
            } else {
                let res = builder.ins().udiv(lv, rv);
                (res, None)
            }
        }
        ArithOp::Rem => {
            let zero = builder.ins().iconst(cty, 0);
            let is_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
            emit_cond_fault(builder, state, is_zero, FAULT_REM_ZERO);
            if it.signed {
                let min = if it.bits == 64 {
                    i64::MIN
                } else {
                    -(1i64 << (it.bits - 1))
                };
                let is_min = builder.ins().icmp_imm_s(IntCC::Equal, lv, min);
                let neg1 = builder.ins().iconst(cty, -1);
                let is_neg1 = builder.ins().icmp(IntCC::Equal, rv, neg1);
                let both = builder.ins().band(is_min, is_neg1);
                emit_cond_fault(builder, state, both, FAULT_REM_OVERFLOW);
                let res = builder.ins().srem(lv, rv);
                (res, None)
            } else {
                let res = builder.ins().urem(lv, rv);
                (res, None)
            }
        }
    };
    if let Some((ov, code)) = fault {
        emit_cond_fault(builder, state, ov, code);
    }
    Ok(Val {
        ty,
        kind: ValKind::Scalar(res),
    })
}

fn lower_cast(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    c: &syn::ExprCast,
) -> Result<Val, String> {
    let v = lower_expr(builder, module, shared, state, &c.expr, None)?;
    let target = resolve_state_ty(&c.ty, shared, state)?;
    coerce_val(builder, &v, &target)
}

fn lower_struct_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    s: &syn::ExprStruct,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let mut name = match s.path.segments.last() {
        Some(seg) => seg.ident.to_string(),
        None => return Err("empty struct path".to_string()),
    };
    if name == "Self" {
        name = state
            .impl_type
            .clone()
            .unwrap_or_else(|| state.comp_name.clone());
    }
    if let Some(Ty::Struct(n)) = expected {
        if let Some(sd) = shared.model.structs.get(n) {
            if sd.rust_name.starts_with(&format!("{name}<")) {
                name = n.clone();
            }
        }
    }
    let ty = Ty::Struct(name.clone());
    let sd = shared
        .model
        .structs
        .get(&name)
        .ok_or_else(|| format!("unknown struct {name}"))?
        .clone();
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    for fv in &s.fields {
        let fname = match &fv.member {
            syn::Member::Named(id) => id.to_string(),
            syn::Member::Unnamed(_) => return Err("tuple struct literal not supported".to_string()),
        };
        let fd = sd
            .fields
            .iter()
            .find(|f| f.name == fname)
            .ok_or_else(|| format!("unknown field {name}.{fname}"))?;
        let val = lower_expr(builder, module, shared, state, &fv.expr, Some(&fd.ty))?;
        let key = format!("ty.s_{name}.f.{fname}.off");
        let off = load_layout(builder, shared, state, &key)?;
        let faddr = builder.ins().iadd(addr, off);
        store_value_state(builder, module, shared, state, &val, faddr)?;
    }
    let _ = expected;
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}

fn lower_tuple_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    t: &syn::ExprTuple,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if t.elems.is_empty() {
        return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
    }
    let exp_elems = expected.and_then(|e| e.tuple_elems()).map(|s| s.to_vec());
    let mut vals = Vec::new();
    let mut tys = Vec::new();
    for (i, e) in t.elems.iter().enumerate() {
        let exp = exp_elems.as_ref().and_then(|v| v.get(i));
        let v = lower_expr(builder, module, shared, state, e, exp)?;
        tys.push(v.ty.clone());
        vals.push(v);
    }
    let ty = Ty::Tuple(tys.clone());
    let offsets = tuple_offsets_dynamic(builder, shared, state, &tys)?;
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    for (i, v) in vals.iter().enumerate() {
        let faddr = builder.ins().iadd(addr, offsets[i]);
        store_value_state(builder, module, shared, state, v, faddr)?;
    }
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}

fn lower_repeat_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    rep: &syn::ExprRepeat,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let exp_elem = expected.and_then(|e| e.array_elem().map(|(t, _)| t.clone()));
    let v = lower_expr(builder, module, shared, state, &rep.expr, exp_elem.as_ref())?;
    let consts = state_const_vals(shared, state);
    let len = eval_const_int(&rep.len, &consts)? as usize;
    let ty = Ty::Array(Box::new(v.ty.clone()), ArrayLen::Const(len));
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    let esize = size_of_ty(builder, shared, state, &v.ty)?;
    for i in 0..len {
        let off = builder.ins().imul_imm_s(esize, i as i64);
        let eaddr = builder.ins().iadd(addr, off);
        store_value_state(builder, module, shared, state, &v, eaddr)?;
    }
    Ok(Val { ty, kind: ValKind::Addr(addr) })
}

fn lower_array_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    a: &syn::ExprArray,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let exp_elem = expected.and_then(|e| e.array_elem().map(|(t, _)| t.clone()));
    if a.elems.len() == 1 {
        if let syn::Expr::Repeat(rep) = &a.elems[0] {
            let v = lower_expr(builder, module, shared, state, &rep.expr, exp_elem.as_ref())?;
            let consts = state_const_vals(shared, state);
            let len = eval_const_int(&rep.len, &consts)? as usize;
            let ty = Ty::Array(Box::new(v.ty.clone()), ArrayLen::Const(len));
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            let esize = size_of_ty(builder, shared, state, &v.ty)?;
            for i in 0..len {
                let off = builder.ins().imul_imm_s(esize, i as i64);
                let eaddr = builder.ins().iadd(addr, off);
                store_value_state(builder, module, shared, state, &v, eaddr)?;
            }
            return Ok(Val {
                ty,
                kind: ValKind::Addr(addr),
            });
        }
    }
    let mut vals = Vec::new();
    let mut elem_ty: Option<Ty> = exp_elem;
    for e in &a.elems {
        let v = lower_expr(builder, module, shared, state, e, elem_ty.as_ref())?;
        if elem_ty.is_none() {
            elem_ty = Some(v.ty.clone());
        }
        vals.push(v);
    }
    let elem_ty = elem_ty.ok_or("empty array literal")?;
    let ty = Ty::Array(Box::new(elem_ty.clone()), ArrayLen::Const(vals.len()));
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    let esize = size_of_ty(builder, shared, state, &elem_ty)?;
    for (i, v) in vals.iter().enumerate() {
        let off = builder.ins().imul_imm_s(esize, i as i64);
        let eaddr = builder.ins().iadd(addr, off);
        store_value_state(builder, module, shared, state, v, eaddr)?;
    }
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}

fn infer_expr_ty(
    shared: &Shared,
    state: &State,
    expr: &syn::Expr,
) -> Option<Ty> {
    match expr {
        syn::Expr::Path(p) => {
            if p.path.segments.len() == 2 {
                let tname = p.path.segments[0].ident.to_string();
                let cname = p.path.segments[1].ident.to_string();
                if let Some((ty, _)) = shared.model.assoc_consts.get(&(tname, cname)) {
                    return Some(ty.clone());
                }
            }
            if p.path.segments.len() == 1 {
                let name = p.path.segments[0].ident.to_string();
                if name == "self" {
                    return Some(Ty::Struct(state.comp_name.clone()));
                }
                if let Some(l) = state.lookup(&name) {
                    return Some(l.ty.clone());
                }
                if let Some(v) = state.const_values.get(&name) {
                    let ty = state
                        .const_types
                        .get(&name)
                        .cloned()
                        .unwrap_or(Ty::Int(IntTy::usize()));
                    let _ = v;
                    return Some(ty);
                }
                if let Some(c) = const_lookup(shared, &name) {
                    return Some(c.ty.clone());
                }
            }
            None
        }
        syn::Expr::Reference(r) => {
            let inner = infer_expr_ty(shared, state, &r.expr)?;
            if r.mutability.is_some() {
                Some(Ty::RefMut(Box::new(inner)))
            } else {
                Some(Ty::Ref(Box::new(inner)))
            }
        }
        syn::Expr::Paren(p) => infer_expr_ty(shared, state, &p.expr),
        syn::Expr::Cast(c) => resolve_state_ty(&c.ty, shared, state).ok(),
        syn::Expr::Field(f) => {
            let base = infer_expr_ty(shared, state, &f.base)?;
            let base = match base {
                Ty::Ref(inner) | Ty::RefMut(inner) => *inner,
                t => t,
            };
            if let Ty::Tuple(elems) = &base {
                if let syn::Member::Unnamed(i) = &f.member {
                    return elems.get(i.index as usize).cloned();
                }
                return None;
            }
            let Ty::Struct(sname) = base else { return None };
            let fname = match &f.member {
                syn::Member::Named(id) => id.to_string(),
                syn::Member::Unnamed(i) => i.index.to_string(),
            };
            shared
                .model
                .structs
                .get(&sname)?
                .fields
                .iter()
                .find(|x| x.name == fname)
                .map(|x| x.ty.clone())
        }
        syn::Expr::Index(ix) => {
            let base = infer_expr_ty(shared, state, &ix.expr)?;
            let base = match base {
                Ty::Ref(inner) | Ty::RefMut(inner) => *inner,
                t => t,
            };
            match base {
                Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) | Ty::PendingBatch(e, _) => Some(*e),
                _ => None,
            }
        }
        syn::Expr::MethodCall(m) => {
            let recv = infer_expr_ty(shared, state, &m.receiver)?;
            let recv = match recv {
                Ty::Ref(inner) | Ty::RefMut(inner) => *inner,
                t => t,
            };
            let method = m.method.to_string();
            match recv {
                Ty::Bits(_) => match method.as_str() {
                    "slice" | "zext" | "sext" | "sign_extend" => {
                        let n = method_turbofish_const(m, shared, state).ok()??;
                        Some(Ty::Bits(ArrayLen::Const(n)))
                    }
                    "to_u64" => Some(Ty::Int(IntTy::new(false, 64))),
                    "to_bool" | "is_zero" | "get" => Some(Ty::Bool),
                    "width" => Some(Ty::Int(IntTy::usize())),
                    _ => Some(Ty::Bits(ArrayLen::Const(0))),
                },
                Ty::Int(_) => Some(Ty::Int(IntTy::usize())),
                Ty::Array(_, _) | Ty::Slice(_) => match method.as_str() {
                    "len" => Some(Ty::Int(IntTy::usize())),
                    "is_empty" => Some(Ty::Bool),
                    _ => None,
                },
                Ty::PendingBatch(_, _) => match method.as_str() {
                    "len" | "capacity" => Some(Ty::Int(IntTy::usize())),
                    "is_empty" | "is_full" => Some(Ty::Bool),
                    _ => None,
                },
                _ => None,
            }
        }
        syn::Expr::Binary(b) => infer_expr_ty(shared, state, &b.left),
        syn::Expr::Unary(u) => infer_expr_ty(shared, state, &u.expr),
        syn::Expr::Struct(s) => {
            let name = s.path.segments.last()?.ident.to_string();
            Some(Ty::Struct(name))
        }
        syn::Expr::Array(a) => {
            let first = a.elems.first()?;
            let et = infer_expr_ty(shared, state, first)?;
            Some(Ty::Array(Box::new(et), ArrayLen::Const(a.elems.len())))
        }
        syn::Expr::Tuple(t) => {
            let mut ts = Vec::new();
            for e in &t.elems {
                ts.push(infer_expr_ty(shared, state, e)?);
            }
            Some(Ty::Tuple(ts))
        }
        _ => None,
    }
}

fn unify_ty_infer(
    param: &Ty,
    actual: &Ty,
    type_map: &mut HashMap<String, Ty>,
    const_map: &mut HashMap<String, i128>,
) {
    match (param, actual) {
        (Ty::Param(p), a) => {
            type_map.entry(p.clone()).or_insert_with(|| a.clone());
        }
        (Ty::Bits(ArrayLen::Param(p)), Ty::Bits(ArrayLen::Const(n))) => {
            const_map.entry(p.clone()).or_insert(*n as i128);
        }
        (Ty::Array(pe, pl), Ty::Array(ae, al)) => {
            unify_ty_infer(pe, ae, type_map, const_map);
            if let (ArrayLen::Param(p), ArrayLen::Const(n)) = (pl, al) {
                const_map.entry(p.clone()).or_insert(*n as i128);
            }
        }
        (Ty::PendingBatch(pe, pl), Ty::PendingBatch(ae, al)) => {
            unify_ty_infer(pe, ae, type_map, const_map);
            if let (ArrayLen::Param(p), ArrayLen::Const(n)) = (pl, al) {
                const_map.entry(p.clone()).or_insert(*n as i128);
            }
        }
        (Ty::Option(pe), Ty::Option(ae))
        | (Ty::Pending(pe), Ty::Pending(ae))
        | (Ty::Next(pe), Ty::Next(ae))
        | (Ty::Poison(pe), Ty::Poison(ae))
        | (Ty::Probe(pe), Ty::Probe(ae))
        | (Ty::Vec(pe), Ty::Vec(ae)) => unify_ty_infer(pe, ae, type_map, const_map),
        (Ty::Ref(pe), Ty::Ref(ae)) | (Ty::RefMut(pe), Ty::RefMut(ae)) => {
            unify_ty_infer(pe, ae, type_map, const_map)
        }
        (Ty::Tuple(ps), Ty::Tuple(as_)) if ps.len() == as_.len() => {
            for (p, a) in ps.iter().zip(as_.iter()) {
                unify_ty_infer(p, a, type_map, const_map);
            }
        }
        _ => {}
    }
}

fn lower_call(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    c: &syn::ExprCall,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 2 && p.path.segments[0].ident == "Bits" {
            let method = p.path.segments[1].ident.to_string();
            let n = bits_width_from_seg(&p.path.segments[0], shared, state, expected)?;
            shared.bits_widths.insert(n);
            let ty = Ty::Bits(ArrayLen::Const(n));
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            match method.as_str() {
                "from_u64" => {
                    if c.args.len() != 1 {
                        return Err("Bits::from_u64 expects one arg".to_string());
                    }
                    let u64ty = Ty::Int(IntTy::new(false, 64));
                    let v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &c.args[0],
                        Some(&u64ty),
                    )?;
                    let v = coerce_val(builder, &v, &u64ty)?;
                    let sv = load_scalar(builder, &v)?;
                    let fname = format!("{}_from_u64", bits_prefix(n));
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[sv, addr],
                    )?;
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
                "from_u128" => {
                    if c.args.len() != 1 {
                        return Err("Bits::from_u128 expects one arg".to_string());
                    }
                    let u128ty = Ty::Int(IntTy::new(false, 128));
                    let v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &c.args[0],
                        Some(&u128ty),
                    )?;
                    let v = coerce_val(builder, &v, &u128ty)?;
                    let sv = load_scalar(builder, &v)?;
                    let (lo, hi) = builder.ins().isplit(sv);
                    let fname = format!("{}_from_u128", bits_prefix(n));
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[],
                        &[lo, hi, addr],
                    )?;
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
                "from_bool" => {
                    if c.args.len() != 1 {
                        return Err("Bits::from_bool expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &c.args[0], Some(&Ty::Bool))?;
                    let sv = load_scalar(builder, &v)?;
                    let fname = format!("{}_from_bool", bits_prefix(n));
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I32, types::I64],
                        &[],
                        &[sv, addr],
                    )?;
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
                _ => return Err(format!("unsupported Bits constructor `{method}`")),
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 1 {
            let name = p.path.segments[0].ident.to_string();
            if name == "Some" {
                if c.args.len() != 1 {
                    return Err("Some expects one argument".to_string());
                }
                let exp_elem = expected.and_then(|e| e.option_elem().cloned());
                let v = lower_expr(
                    builder,
                    module,
                    shared,
                    state,
                    &c.args[0],
                    exp_elem.as_ref(),
                )?;
                let elem = exp_elem.unwrap_or_else(|| v.ty.clone());
                let ty = Ty::Option(Box::new(elem.clone()));
                let addr = alloc_local(builder, state, &ty, shared.model)?;
                let payload = val_ptr(builder, module, shared, state, &v)?;
                let fname = option_helper(shared, &ty, "some")?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[],
                    &[payload, addr],
                )?;
                return Ok(Val {
                    ty,
                    kind: ValKind::Addr(addr),
                });
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 2 {
            let mut tname = p.path.segments[0].ident.to_string();
            let mname = p.path.segments[1].ident.to_string();
            if tname == "Self" {
                tname = state
                    .impl_type
                    .clone()
                    .unwrap_or_else(|| state.comp_name.clone());
            }
            if mname == "new" {
                match tname.as_str() {
                    "Box" => {
                        let inner = match expected {
                            Some(Ty::Box(inner)) => (**inner).clone(),
                            _ => {
                                let av = lower_expr(builder, module, shared, state, &c.args[0], None)?;
                                av.ty.clone()
                            }
                        };
                        let box_ty = Ty::Box(Box::new(inner.clone()));
                        let av = lower_expr(builder, module, shared, state, &c.args[0], Some(&inner))?;
                        let ap = val_ptr(builder, module, shared, state, &av)?;
                        let out_addr = alloc_local(builder, state, &box_ty, shared.model)?;
                        request_std_shim(shared, "box_new", &box_ty);
                        let fname = format!("__cl_box_new_{}", box_ty.key());
                        let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[out_addr, ap])?;
                        return Ok(Val { ty: box_ty, kind: ValKind::Addr(out_addr) });
                    }
                    "HashMap" => {
                        let Some(Ty::HashMap(_, _)) = expected else {
                            return Err("HashMap::new needs an expected HashMap type".to_string());
                        };
                        let ty = expected.unwrap().clone();
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        request_std_shim(shared, "hashmap_new", &ty);
                        let fname = format!("__cl_hashmap_new_{}", ty.key());
                        let _ = call_extern(builder, module, shared, &fname, &[types::I64], &[], &[out_addr])?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    "Vec" => {
                        let Some(Ty::Vec(_)) = expected else {
                            return Err("Vec::new needs an expected Vec type".to_string());
                        };
                        let ty = expected.unwrap().clone();
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        request_std_shim(shared, "vec_new", &ty);
                        let fname = format!("__cl_vec_new_{}", ty.key());
                        let _ = call_extern(builder, module, shared, &fname, &[types::I64], &[], &[out_addr])?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    "VecDeque" => {
                        let Some(Ty::VecDeque(_)) = expected else {
                            return Err("VecDeque::new needs an expected VecDeque type".to_string());
                        };
                        let ty = expected.unwrap().clone();
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        request_std_shim(shared, "vecdeque_new", &ty);
                        let fname = format!("__cl_vecdeque_new_{}", ty.key());
                        let _ = call_extern(builder, module, shared, &fname, &[types::I64], &[], &[out_addr])?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    "Sim" => {
                        let ty = expected.cloned().unwrap_or_else(|| Ty::Opaque("Sim".to_string()));
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        let _ = call_extern(builder, module, shared, "ratchet_sim_new_into", &[types::I64], &[], &[out_addr])?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    _ => {}
                }
            }
            if let Some(pm) = shared
                .model
                .plain_methods
                .get(&(tname.clone(), mname.clone()))
                .cloned()
            {
                if matches!(pm.self_kind, SelfKind::None) {
                    if c.args.len() != pm.args.len() {
                        return Err(format!("method {tname}::{mname} arity mismatch"));
                    }
                    let mut ptrs = vec![builder.ins().iconst(types::I64, 0)];
                    for (i, (_, aty)) in pm.args.iter().enumerate() {
                        let av = lower_expr(builder, module, shared, state, &c.args[i], Some(aty))?;
                        let ap = val_ptr(builder, module, shared, state, &av)?;
                        ptrs.push(ap);
                    }
                    let is_unit = matches!(pm.ret, Ty::Unit);
                    let out_addr = if is_unit {
                        None
                    } else {
                        Some(alloc_local(builder, state, &pm.ret, shared.model)?)
                    };
                    if let Some(o) = out_addr {
                        ptrs.push(o);
                    }
                    ptrs.push(state.desc);
                    let fname = format!("__cl_method_{tname}_{mname}");
                    let params = vec![types::I64; ptrs.len()];
                    let _ = call_extern(builder, module, shared, &fname, &params, &[], &ptrs)?;
                    if is_unit {
                        return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                    }
                    let out = out_addr.unwrap();
                    if pm.ret.is_scalar() {
                        let v = builder
                            .ins()
                            .load(cl_type(&pm.ret)?, MemFlagsData::trusted(), out, 0);
                        return Ok(Val { ty: pm.ret, kind: ValKind::Scalar(v) });
                    }
                    if matches!(pm.ret, Ty::Ref(_) | Ty::RefMut(_)) {
                        let ptr = builder
                            .ins()
                            .load(types::I64, MemFlagsData::trusted(), out, 0);
                        return Ok(Val { ty: pm.ret, kind: ValKind::Addr(ptr) });
                    }
                    return Ok(Val { ty: pm.ret, kind: ValKind::Addr(out) });
                }
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 2 {
        let tname = p.path.segments[0].ident.to_string();
        let cname = p.path.segments[1].ident.to_string();
        if let Some((ty, expr)) = shared
            .model
            .assoc_consts
            .get(&(tname, cname))
            .cloned()
        {
            return lower_expr(builder, module, shared, state, &expr, Some(&ty));
        }
    }
    if let Some((ety, vname, fields)) = resolve_enum_variant(shared, state, p, expected) {
            if c.args.len() != fields.len() {
                return Err(format!("enum variant {vname} arity mismatch"));
            }
            let mut ptrs = Vec::new();
            for (i, fty) in fields.iter().enumerate() {
                let av = lower_expr(builder, module, shared, state, &c.args[i], Some(fty))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                ptrs.push(ap);
            }
            let out_addr = alloc_local(builder, state, &ety, shared.model)?;
            let tykey = ety.key();
            let key = format!("{tykey}_{vname}");
            shared.enum_makes.insert(key, (ety.clone(), vname.clone(), fields.clone()));
            let fname = format!("__cl_enum_{tykey}_make_{vname}");
            let params = vec![types::I64; ptrs.len() + 1];
            ptrs.push(out_addr);
            let _ = call_extern(builder, module, shared, &fname, &params, &[], &ptrs)?;
            return Ok(Val { ty: ety, kind: ValKind::Addr(out_addr) });
        }
        // Tuple struct construction.
        if let Some(last_seg) = p.path.segments.last() {
            let mut sname = last_seg.ident.to_string();
            if sname == "Self" {
                sname = state
                    .impl_type
                    .clone()
                    .unwrap_or_else(|| state.comp_name.clone());
            }
            if let Some(sd) = shared.model.structs.get(&sname).cloned() {
                if !sd.is_component
                    && !sd.fields.is_empty()
                    && sd.fields.iter().all(|f| f.name.chars().all(|c| c.is_ascii_digit()))
                    && c.args.len() == sd.fields.len()
                {
                    let ty = Ty::Struct(sname.clone());
                    let addr = alloc_local(builder, state, &ty, shared.model)?;
                    for (i, fd) in sd.fields.iter().enumerate() {
                        let av = lower_expr(builder, module, shared, state, &c.args[i], Some(&fd.ty))?;
                        let key = format!("ty.s_{sname}.f.{}.off", fd.name);
                        let off = load_layout(builder, shared, state, &key)?;
                        let faddr = builder.ins().iadd(addr, off);
                        store_value_state(builder, module, shared, state, &av, faddr)?;
                    }
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
            }
        }
        let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let last = segs.last().cloned().unwrap_or_default();
        if last == "new" || last == "default" || last == "uninit" {
            let mut target_ty: Option<Ty> = expected.cloned();
            for seg in p.path.segments.iter() {
                if seg.ident == "PendingBatch" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        let mut ts: Vec<Ty> = Vec::new();
                        let mut cs: Vec<ArrayLen> = Vec::new();
                        for a in &ab.args {
                            match a {
                                syn::GenericArgument::Type(t) => {
                                    ts.push(resolve_state_ty(t, shared, state)?);
                                }
                                syn::GenericArgument::Const(e) => {
                                    let consts = state_const_vals(shared, state);
                                    let cp: HashSet<String> = state.const_values.keys().cloned().collect();
                                    cs.push(resolve_const_arg(e, &consts, &cp)?);
                                }
                                _ => {}
                            }
                        }
                        if let (Some(t), Some(n)) = (ts.first(), cs.first()) {
                            target_ty = Some(Ty::PendingBatch(Box::new(t.clone()), n.clone()));
                        }
                    }
                } else if seg.ident == "Poison" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(t) = a {
                                let ty = resolve_state_ty(t, shared, state)?;
                                target_ty = Some(Ty::Poison(Box::new(ty)));
                                break;
                            }
                        }
                    }
                }
            }
            if let Some(ty) = target_ty {
                match &ty {
                    Ty::PendingBatch(_, _) if last == "new" || last == "default" => {
                        let addr = alloc_local(builder, state, &ty, shared.model)?;
                        let key = ty.key();
                        let fname = format!("__cl_batch_{key}_new");
                        let _ = call_extern(
                            builder,
                            module,
                            shared,
                            &fname,
                            &[types::I64],
                            &[],
                            &[addr],
                        )?;
                        return Ok(Val { ty, kind: ValKind::Addr(addr) });
                    }
                    Ty::Poison(_) if last == "uninit" => {
                        let addr = alloc_local(builder, state, &ty, shared.model)?;
                        let key = ty.key();
                        let fname = format!("__cl_poison_{key}_uninit");
                        let _ = call_extern(
                            builder,
                            module,
                            shared,
                            &fname,
                            &[types::I64],
                            &[],
                            &[addr],
                        )?;
                        return Ok(Val { ty, kind: ValKind::Addr(addr) });
                    }
                    _ => {}
                }
            }
        }
        if let Some(seg) = p.path.segments.last() {
            let name = seg.ident.to_string();
            let expected_module = if state.module_path.is_empty() {
                "crate::pure".to_string()
            } else {
                format!("crate::{}::pure", state.module_path.join("::"))
            };
            let qualifier = if p.path.segments.len() > 1 {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .take(p.path.segments.len() - 1)
                    .map(|s| s.ident.to_string())
                    .collect();
                Some(segs.join("::"))
            } else {
                None
            };
            let chosen_helper = shared
                .model
                .helper_overloads
                .get(&name)
                .and_then(|v| {
                    let arity: Vec<&crate::model::HelperDef> = v
                        .iter()
                        .filter(|h| h.args.len() == c.args.len())
                        .collect();
                    let found = if let Some(q) = &qualifier {
                        let q_resolved = if q == "Self" {
                            state.impl_type.clone().unwrap_or_else(|| q.clone())
                        } else {
                            q.clone()
                        };
                        let q_norm = q_resolved.trim_start_matches("crate::");
                        arity.iter().find(|h| {
                            h.module.as_deref().is_some_and(|m| {
                                if let Some(impl_ty) = m.strip_prefix("impl::") {
                                    return impl_ty == q_norm
                                        || q_norm.ends_with(&format!("::{impl_ty}"));
                                }
                                let m_norm = m.trim_start_matches("crate::");
                                m_norm == q_norm
                                    || m_norm.ends_with(&format!("::{q_norm}"))
                                    || q_norm.ends_with(&format!("::{m_norm}"))
                            })
                        })
                    } else {
                        arity
                            .iter()
                            .find(|h| h.module.as_deref() == Some(expected_module.as_str()))
                            .or_else(|| arity.first())
                    };
                    found.map(|h| (*h).clone())
                })
                .or_else(|| shared.model.helper_fns.get(&name).cloned());
            if let Some(h) = chosen_helper {
                let mut concrete_args = h.args.clone();
                let mut concrete_ret = h.ret.clone();
                let module_prefix = match &h.module {
                    Some(m) => format!("{}_", m.trim_start_matches("crate::").replace("::", "_")),
                    None => String::new(),
                };
                let mut wrapper_name = format!(
                    "__cl_helper_{module_prefix}{name}_{}",
                    h.args.len()
                );
                if h.is_generic {
                    let mut type_map: HashMap<String, Ty> = HashMap::new();
                    let mut const_map: HashMap<String, i128> = HashMap::new();
                    let mut turbofish: Vec<String> = Vec::new();
                    let mut mangled_parts: Vec<String> = Vec::new();
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        if ab.args.len() != h.generic_order.len() {
                            return Err(format!(
                                "helper `{name}` expects {} generic args, got {}",
                                h.generic_order.len(),
                                ab.args.len()
                            ));
                        }
                        for ((is_const, pname), garg) in h.generic_order.iter().zip(ab.args.iter()) {
                            if *is_const {
                                let consts = state_const_vals(shared, state);
                                let cp: HashSet<String> = state.const_values.keys().cloned().collect();
                                let v = match garg {
                                    syn::GenericArgument::Const(e) => {
                                        eval_const_int(e, &consts).map_err(|e| {
                                            format!("helper `{name}` const arg `{pname}`: {e}")
                                        })?
                                    }
                                    syn::GenericArgument::Type(t) => {
                                        if let syn::Type::Path(tp) = t {
                                            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                                                let id = tp.path.segments[0].ident.to_string();
                                                if let Some(v) = state.const_values.get(&id) {
                                                    *v
                                                } else if let Some(c) = const_lookup(shared, &id) {
                                                    c.value
                                                } else {
                                                    return Err(format!(
                                                        "unknown const `{id}` for helper `{name}`"
                                                    ));
                                                }
                                            } else {
                                                return Err(format!(
                                                    "unsupported const arg for helper `{name}`"
                                                ));
                                            }
                                        } else {
                                            return Err(format!(
                                                "unsupported const arg for helper `{name}`"
                                            ));
                                        }
                                    }
                                    _ => {
                                        return Err(format!(
                                            "unsupported const arg for helper `{name}`"
                                        ))
                                    }
                                };
                                let _ = cp;
                                const_map.insert(pname.clone(), v);
                            } else {
                                let syn::GenericArgument::Type(t) = garg else {
                                    return Err(format!(
                                        "helper `{name}` type arg `{pname}` must be a type"
                                    ));
                                };
                                let ty = resolve_state_ty(t, shared, state)?;
                                type_map.insert(pname.clone(), ty);
                            }
                        }
                    } else {
                        for (arg_expr, (_, pty)) in c.args.iter().zip(h.args.iter()) {
                            if let Some(actual) = infer_expr_ty(shared, state, arg_expr) {
                                unify_ty_infer(pty, &actual, &mut type_map, &mut const_map);
                            }
                        }
                    }
                    for (is_const, pname) in h.generic_order.iter() {
                        if *is_const {
                            let v = *const_map.get(pname).ok_or_else(|| {
                                format!("cannot infer const generic `{pname}` for helper `{name}`")
                            })?;
                            let is_bool = h
                                .const_param_types
                                .iter()
                                .find(|(n, _)| n == pname)
                                .map(|(_, t)| matches!(t, Ty::Bool))
                                .unwrap_or(false);
                            if is_bool {
                                turbofish.push(if v != 0 { "true".to_string() } else { "false".to_string() });
                                mangled_parts.push(if v != 0 { "true".to_string() } else { "false".to_string() });
                            } else {
                                turbofish.push(v.to_string());
                                mangled_parts.push(v.to_string());
                            }
                        } else {
                            let ty = type_map.get(pname).cloned().ok_or_else(|| {
                                format!("cannot infer type generic `{pname}` for helper `{name}`")
                            })?;
                            let rt = rust_type(&ty, &shared.model.structs);
                            turbofish.push(rt);
                            mangled_parts.push(ty.key());
                        }
                    }
                    concrete_args = h
                        .args
                        .iter()
                        .map(|(n, t)| {
                            (
                                n.clone(),
                                rewrite_ty_struct_insts(
                                    &subst_ty(t, &type_map, &const_map),
                                    &shared.model.structs,
                                ),
                            )
                        })
                        .collect();
                    concrete_ret = rewrite_ty_struct_insts(
                        &subst_ty(&h.ret, &type_map, &const_map),
                        &shared.model.structs,
                    );
                    let mangled: String = mangled_parts
                        .iter()
                        .map(|p| sanitize_ident(p))
                        .collect::<Vec<_>>()
                        .join("__");
                    wrapper_name = format!("__cl_helper_{module_prefix}{name}__{mangled}");
                    if !shared.helper_instances.iter().any(|i| i.wrapper_name == wrapper_name) {
                        let mut type_args: Vec<(String, Ty)> = type_map
                            .iter()
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect();
                        type_args.sort_by(|a, b| a.0.cmp(&b.0));
                        let mut const_args: Vec<(String, Ty, i128)> = const_map
                            .iter()
                            .map(|(k, v)| {
                                let ty = h
                                    .const_param_types
                                    .iter()
                                    .find(|(n, _)| n == k)
                                    .map(|(_, t)| t.clone())
                                    .unwrap_or(Ty::Int(IntTy::usize()));
                                (k.clone(), ty, *v)
                            })
                            .collect();
                        const_args.sort_by(|a, b| a.0.cmp(&b.0));
                        shared.helper_instances.push(HelperInstance {
                            wrapper_name: wrapper_name.clone(),
                            module: h.module.clone(),
                            name: h.name.clone(),
                            turbofish,
                            args: concrete_args.clone(),
                            ret: concrete_ret.clone(),
                            type_args,
                            const_args,
                        });
                    }
                }
                if !h.is_generic {
                    concrete_args = concrete_args
                        .iter()
                        .map(|(n, t)| {
                            (
                                n.clone(),
                                rewrite_ty_struct_insts(t, &shared.model.structs),
                            )
                        })
                        .collect();
                    concrete_ret = rewrite_ty_struct_insts(&concrete_ret, &shared.model.structs);
                }
                if c.args.len() != concrete_args.len() {
                    return Err(format!(
                        "helper `{name}` expects {} args, got {}",
                        concrete_args.len(),
                        c.args.len()
                    ));
                }
                let mut arg_ptrs = Vec::new();
                for (arg_expr, (_, aty)) in c.args.iter().zip(concrete_args.iter()) {
                    let mut v = lower_expr(builder, module, shared, state, arg_expr, Some(aty))?;
                    if let Ty::Ref(inner) = aty {
                        if let Ty::Slice(elem) = inner.as_ref() {
                            if let Ty::Array(ae, len) = &v.ty {
                                if ae == elem {
                                    let data_ptr = match &v.kind {
                                        ValKind::Addr(a) => *a,
                                        _ => return Err("slice argument must be an address".to_string()),
                                    };
                                    let count = match len {
                                        ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                                        ArrayLen::Param(_) => {
                                            let key = format!("ty.{}.len", v.ty.key());
                                            load_layout(builder, shared, state, &key)?
                                        }
                                    };
                                    let fat_ty = Ty::Array(
                                        Box::new(Ty::Int(IntTy::usize())),
                                        ArrayLen::Const(2),
                                    );
                                    let fat = alloc_local(builder, state, &fat_ty, shared.model)?;
                                    builder.ins().store(MemFlagsData::trusted(), data_ptr, fat, 0);
                                    builder.ins().store(MemFlagsData::trusted(), count, fat, 8);
                                    v = Val { ty: aty.clone(), kind: ValKind::Addr(fat) };
                                }
                            }
                        }
                    }
                    let v = coerce_val(builder, &v, aty)?;
                    arg_ptrs.push(val_ptr(builder, module, shared, state, &v)?);
                }
                let out_ptr = if concrete_ret.is_unit() {
                    builder.ins().iconst(types::I64, 0)
                } else {
                    alloc_local(builder, state, &concrete_ret, shared.model)?
                };
                let params = vec![types::I64; arg_ptrs.len() + 1];
                let mut call_args = arg_ptrs;
                call_args.push(out_ptr);
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &wrapper_name,
                    &params,
                    &[types::I32],
                    &call_args,
                )?;
                emit_dynamic_fault(builder, state, res[0]);
                if concrete_ret.is_unit() {
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                return load_from_addr(builder, &concrete_ret, out_ptr);
            }
        }
    }
    Err(format!(
        "unsupported call: {}",
        quote::quote!(#c)
    ))
}

fn lower_drain_iter_method(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    di: &DrainIter,
    m: &syn::ExprMethodCall,
    method: &str,
) -> Result<Val, String> {
    match method {
        "next" => {
            if !m.args.is_empty() {
                return Err("drain iterator next expects no args".to_string());
            }
            let opt_ty = Ty::Option(Box::new(di.elem_ty.clone()));
            let opt_addr = alloc_local(builder, state, &opt_ty, shared.model)?;
            let none_fname = option_helper(shared, &opt_ty, "none")?;
            let _ = call_extern(
                builder,
                module,
                shared,
                &none_fname,
                &[types::I64],
                &[],
                &[opt_addr],
            )?;
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.idx_addr, 0);
            let end_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.end_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_v);
            let some_block = new_block(builder, state);
            let done_block = new_block(builder, state);
            builder.ins().brif(cond, some_block, &[], done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, some_block);
            let esize = size_of_ty(builder, shared, state, &di.elem_ty)?;
            let off = builder.ins().imul(idx_v, esize);
            let eaddr = builder.ins().iadd(di.arr_addr, off);
            let some_fname = option_helper(shared, &opt_ty, "some")?;
            let _ = call_extern(
                builder,
                module,
                shared,
                &some_fname,
                &[types::I64, types::I64],
                &[],
                &[eaddr, opt_addr],
            )?;
            let next_idx = builder.ins().iadd_imm_s(idx_v, 1);
            builder.ins().store(MemFlagsData::trusted(), next_idx, di.idx_addr, 0);
            builder.ins().jump(done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, done_block);
            Ok(Val {
                ty: opt_ty,
                kind: ValKind::Addr(opt_addr),
            })
        }
        "count" => {
            if !m.args.is_empty() {
                return Err("drain iterator count expects no args".to_string());
            }
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.idx_addr, 0);
            let end_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.end_addr, 0);
            let rem = builder.ins().isub(end_v, idx_v);
            builder.ins().store(MemFlagsData::trusted(), end_v, di.idx_addr, 0);
            Ok(Val {
                ty: Ty::Int(IntTy::usize()),
                kind: ValKind::Scalar(rem),
            })
        }
        _ => Err(format!("unsupported drain iterator method `{method}`")),
    }
}

fn lower_method_call(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let method = m.method.to_string();
    if method == "or_insert_with" && m.args.len() == 1 {
        if let syn::Expr::MethodCall(entry_call) = &*m.receiver {
            if entry_call.method == "entry" && entry_call.args.len() == 1 {
                let map_val = lower_expr(builder, module, shared, state, &entry_call.receiver, None)?;
                let map_addr = match map_val.kind {
                    ValKind::Addr(a) => a,
                    _ => return Err("HashMap::entry receiver must be an address".to_string()),
                };
                let Ty::HashMap(k, v) = map_val.ty.clone() else {
                    return Err("entry() on non-HashMap".to_string());
                };
                let key_val = lower_expr(builder, module, shared, state, &entry_call.args[0], Some(&k))?;
                let key_ptr = val_ptr(builder, module, shared, state, &key_val)?;
                let syn::Expr::Closure(closure) = &m.args[0] else {
                    return Err("or_insert_with expects a closure".to_string());
                };
                let (fid, ctx_addr) = compile_closure_with_captures(builder, module, shared, state, closure, &[], &v)?;
                let local = module.declare_func_in_func(fid, builder.func);
                let faddr = builder.ins().func_addr(types::I64, local);
                let out_ty = Ty::RefMut(Box::new((*v).clone()));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                request_std_shim(shared, "hashmap_entry_or_insert_with", &map_val.ty);
                let fname = format!("__cl_hashmap_entry_or_insert_with_{}", map_val.ty.key());
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64, types::I64, types::I64],
                    &[],
                    &[map_addr, key_ptr, faddr, ctx_addr, out_addr],
                )?;
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), out_addr, 0);
                return Ok(Val { ty: out_ty, kind: ValKind::Addr(ptr) });
            }
        }
    }
    if method == "any" && m.args.len() == 1 {
        if let syn::Expr::MethodCall(iter_call) = &*m.receiver {
            if iter_call.method == "iter" && iter_call.args.is_empty() {
                let vec_val = lower_expr(builder, module, shared, state, &iter_call.receiver, None)?;
                let vec_addr = match vec_val.kind {
                    ValKind::Addr(a) => a,
                    _ => return Err("Vec::iter receiver must be an address".to_string()),
                };
                let Ty::Vec(elem) = vec_val.ty.clone() else {
                    return Err("iter() on non-Vec".to_string());
                };
                let key = vec_val.ty.key();
                let len = call_extern(
                    builder,
                    module,
                    shared,
                    &format!("__cl_vec_{key}_len"),
                    &[types::I64],
                    &[types::I64],
                    &[vec_addr],
                )?[0];
                let data = call_extern(
                    builder,
                    module,
                    shared,
                    &format!("__cl_vec_{key}_data"),
                    &[types::I64],
                    &[types::I64],
                    &[vec_addr],
                )?[0];
                let syn::Expr::Closure(closure) = &m.args[0] else {
                    return Err("any expects a closure".to_string());
                };
                let (fid, ctx_addr) = compile_closure_with_captures(
                    builder,
                    module,
                    shared,
                    state,
                    closure,
                    &[(*elem).clone()],
                    &Ty::Bool,
                )?;
                let local = module.declare_func_in_func(fid, builder.func);
                let faddr = builder.ins().func_addr(types::I64, local);
                let idx_ty = Ty::Int(IntTy::usize());
                let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                let zero = builder.ins().iconst(types::I64, 0);
                builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
                let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
                let f8 = builder.ins().iconst(types::I8, 0);
                builder.ins().store(MemFlagsData::trusted(), f8, res_addr, 0);
                let loop_b = new_block(builder, state);
                let body_b = new_block(builder, state);
                let set_b = new_block(builder, state);
                let next_b = new_block(builder, state);
                let done_b = new_block(builder, state);
                builder.ins().jump(loop_b, &[]);
                switch_block(builder, state, loop_b);
                let idx = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
                let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                builder.ins().brif(cond, body_b, &[], done_b, &[]);
                switch_block(builder, state, body_b);
                let esize = size_of_ty(builder, shared, state, &elem)?;
                let off = builder.ins().imul(idx, esize);
                let elem_ptr = builder.ins().iadd(data, off);
                let out_b = alloc_local(builder, state, &Ty::Bool, shared.model)?;
                let sig = sysv_sig(&[types::I64, types::I64, types::I64], &[types::I32]);
                let sig_ref = builder.import_signature(sig);
                let call = builder.ins().call_indirect(sig_ref, faddr, &[ctx_addr, elem_ptr, out_b]);
                let _ = builder.inst_results(call);
                let bval = builder.ins().load(types::I8, MemFlagsData::trusted(), out_b, 0);
                let is_true = builder.ins().icmp_imm_s(IntCC::NotEqual, bval, 0);
                builder.ins().brif(is_true, set_b, &[], next_b, &[]);
                switch_block(builder, state, set_b);
                let one8 = builder.ins().iconst(types::I8, 1);
                builder.ins().store(MemFlagsData::trusted(), one8, res_addr, 0);
                builder.ins().jump(done_b, &[]);
                switch_block(builder, state, next_b);
                let one = builder.ins().iconst(types::I64, 1);
                let next_idx = builder.ins().iadd(idx, one);
                builder.ins().store(MemFlagsData::trusted(), next_idx, idx_addr, 0);
                builder.ins().jump(loop_b, &[]);
                switch_block(builder, state, done_b);
                let res = builder.ins().load(types::I8, MemFlagsData::trusted(), res_addr, 0);
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(res) });
            }
        }
    }
    if let syn::Expr::Path(p) = &*m.receiver {
        if p.path.segments.len() == 1 {
            let rname = p.path.segments[0].ident.to_string();
            if let Some(di) = state.lookup_drain_iter(&rname) {
                return lower_drain_iter_method(builder, module, shared, state, &di, m, &method);
            }
        }
    }
    if method == "fold" || method == "count" {
        return lower_iter_fold(builder, module, shared, state, m, &method);
    }
    let recv = lower_expr(builder, module, shared, state, &m.receiver, None)?;
    let recv_ty = match &recv.ty {
        Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
        t => t.clone(),
    };
    let recv_val = Val {
        ty: recv_ty.clone(),
        kind: recv.kind.clone(),
    };
    if recv_ty.is_int() {
        return lower_int_method(builder, module, shared, state, &recv_val, m, &method);
    }
    if let Ty::Float(_) = &recv_ty {
        if method == "sqrt" {
            let v = load_scalar(builder, &recv_val)?;
            let out = builder.ins().sqrt(v);
            return Ok(Val { ty: recv_ty.clone(), kind: ValKind::Scalar(out) });
        }
        return Err(format!("unsupported float method `{method}`"));
    }
    let recv_addr = match &recv.kind {
        ValKind::Addr(a) => *a,
        _ => return Err(format!("method call on non-address value {}", recv_ty.key())),
    };
    if method == "fold" || method == "count" {
        return lower_iter_fold(builder, module, shared, state, m, &method);
    }
    if let Ty::CompHandle(cname) = &recv_ty {
        match method.as_str() {
            "borrow" | "borrow_mut" => {
                let fname = if method == "borrow" {
                    "ratchet_comp_borrow_typed"
                } else {
                    "ratchet_comp_borrow_mut_typed"
                };
                let guard = call_extern(
                    builder,
                    module,
                    shared,
                    fname,
                    &[types::I64],
                    &[types::I64],
                    &[recv_addr],
                )?[0];
                let data = call_extern(
                    builder,
                    module,
                    shared,
                    "ratchet_guard_ptr",
                    &[types::I64],
                    &[types::I64],
                    &[guard],
                )?[0];
                state.temp_guards.push(guard);
                let inner = Ty::Struct(cname.clone());
                let ty = if method == "borrow" {
                    Ty::Ref(Box::new(inner))
                } else {
                    Ty::RefMut(Box::new(inner))
                };
                return Ok(Val { ty, kind: ValKind::Addr(data) });
            }
            _ => return Err(format!("unsupported CompHandle method `{method}`")),
        }
    }
    if let Ty::Opaque(name) = &recv_ty {
        if name == "Sim" {
            match method.as_str() {
                "set_sched_seed" => {
                    if m.args.len() != 1 {
                        return Err("Sim::set_sched_seed expects one arg".to_string());
                    }
                    let av = lower_expr(builder, module, shared, state, &m.args[0], Some(&Ty::Int(IntTy::new(false, 64))))?;
                    let sv = load_scalar(builder, &av)?;
                    let _ = call_extern(builder, module, shared, "ratchet_sim_set_sched_seed", &[types::I64, types::I64], &[], &[recv_addr, sv])?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                "tick_reset" => {
                    let _ = call_extern(builder, module, shared, "ratchet_sim_tick_reset", &[types::I64], &[], &[recv_addr])?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                "tick_with" => {
                    if m.args.len() != 1 {
                        return Err("Sim::tick_with expects one closure".to_string());
                    }
                    let syn::Expr::Closure(closure) = &m.args[0] else {
                        return Err("Sim::tick_with expects a closure".to_string());
                    };
                    let (fid, ctx_addr) = compile_closure_with_captures(
                        builder,
                        module,
                        shared,
                        state,
                        closure,
                        &[],
                        &Ty::Unit,
                    )?;
                    let local = module.declare_func_in_func(fid, builder.func);
                    let faddr = builder.ins().func_addr(types::I64, local);
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        "ratchet_sim_tick_with_ctx",
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, ctx_addr, faddr],
                    )?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                _ => {}
            }
        }
    }
    if let Ty::Struct(cname) = &recv_ty {
        if let Some(pm) = shared.model.plain_methods.get(&(cname.clone(), method.clone())).cloned() {
            if m.args.len() != pm.args.len() {
                return Err(format!("method {cname}::{method} arity mismatch"));
            }
            let mut ptrs = vec![recv_addr];
            for (i, (_, aty)) in pm.args.iter().enumerate() {
                let av = lower_expr(builder, module, shared, state, &m.args[i], Some(aty))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                ptrs.push(ap);
            }
            let is_unit = matches!(pm.ret, Ty::Unit);
            let out_addr = if is_unit {
                None
            } else {
                Some(alloc_local(builder, state, &pm.ret, shared.model)?)
            };
            if let Some(o) = out_addr {
                ptrs.push(o);
            }
            let fname = format!("__cl_method_{cname}_{method}");
            let mut params = vec![types::I64; ptrs.len()];
            ptrs.push(state.desc);
            params.push(types::I64);
            let _ = call_extern(builder, module, shared, &fname, &params, &[], &ptrs)?;
            if is_unit {
                return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
            }
            let out = out_addr.unwrap();
            if pm.ret.is_scalar() {
                let v = builder
                    .ins()
                    .load(cl_type(&pm.ret)?, MemFlagsData::trusted(), out, 0);
                return Ok(Val { ty: pm.ret, kind: ValKind::Scalar(v) });
            }
            if matches!(pm.ret, Ty::Ref(_) | Ty::RefMut(_)) {
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), out, 0);
                return Ok(Val { ty: pm.ret, kind: ValKind::Addr(ptr) });
            }
            return Ok(Val { ty: pm.ret, kind: ValKind::Addr(out) });
        }
    }
    match &recv_ty {
        Ty::Pending(elem) => {
            let key = recv_ty.key();
            match method.as_str() {
                "set" => {
                    if m.args.len() != 1 {
                        return Err("Pending::set expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                    let fname = format!("__cl_pending_{key}_set");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "valid" => {
                    let fname = format!("__cl_pending_{key}_valid");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "consume" => {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = format!("__cl_pending_{key}_consume");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "peek" => {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = format!("__cl_pending_{key}_peek");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "consumed" => {
                    let fname = format!("__cl_pending_{key}_consumed");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "try_consume" => {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = format!("__cl_pending_{key}_try_consume");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, tmp],
                    )?;
                    let is_fault = builder.ins().icmp_imm_s(IntCC::SignedLessThan, res[0], 0);
                    emit_cond_fault(builder, state, is_fault, FAULT_TRY_CONSUME_TWICE);
                    let opt_ty = Ty::Option(Box::new((**elem).clone()));
                    let opt_addr = alloc_local(builder, state, &opt_ty, shared.model)?;
                    let is_some = builder.ins().icmp_imm_s(IntCC::NotEqual, res[0], 0);
                    let some_b = new_block(builder, state);
                    let none_b = new_block(builder, state);
                    let merge_b = new_block(builder, state);
                    builder.ins().brif(is_some, some_b, &[], none_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, some_b);
                    let some_fname = option_helper(shared, &opt_ty, "some")?;
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &some_fname,
                        &[types::I64, types::I64],
                        &[],
                        &[tmp, opt_addr],
                    )?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, none_b);
                    let none_fname = option_helper(shared, &opt_ty, "none")?;
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &none_fname,
                        &[types::I64],
                        &[],
                        &[opt_addr],
                    )?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, merge_b);
                    Ok(Val { ty: opt_ty, kind: ValKind::Addr(opt_addr) })
                }
                _ => Err(format!("unsupported Pending method `{method}`")),
            }
        }
        Ty::Next(elem) => {
            let key = recv_ty.key();
            match method.as_str() {
                "set" => {
                    if m.args.len() != 1 {
                        return Err("Next::set expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                    let fname = format!("__cl_next_{key}_set");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "valid" => {
                    let fname = format!("__cl_next_{key}_valid");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "peek" => {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = format!("__cl_next_{key}_peek");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "take" => {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = format!("__cl_next_{key}_take");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                _ => Err(format!("unsupported Next method `{method}`")),
            }
        }
        Ty::Poison(elem) => {
            let key = recv_ty.key();
            match method.as_str() {
                "set" => {
                    if m.args.len() != 1 {
                        return Err("Poison::set expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                    let fname = format!("__cl_poison_{key}_set");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "get" => {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = format!("__cl_poison_{key}_get");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "is_init" => {
                    let fname = format!("__cl_poison_{key}_is_init");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                _ => Err(format!("unsupported Poison method `{method}`")),
            }
        }
        Ty::LatencyCaller(arg_ty, ret_ty) => {
            let key = recv_ty.key();
            match method.as_str() {
                "rdy" => {
                    let fname = format!("__cl_latcaller_{key}_rdy");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "call" => {
                    if m.args.len() != 1 {
                        return Err("LatencyCaller::call expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(arg_ty))?;
                    let ap = val_ptr(builder, module, shared, state, &v)?;
                    let fname = format!("__cl_latcaller_{key}_call");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, ap],
                    )?;
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "resp_valid" => {
                    let fname = format!("__cl_latcaller_{key}_resp_valid");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "resp" => {
                    let out_addr = alloc_local(builder, state, ret_ty, shared.model)?;
                    let fname = format!("__cl_latcaller_{key}_resp");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, out_addr],
                    )?;
                    if ret_ty.is_scalar() {
                        let v = builder
                            .ins()
                            .load(cl_type(ret_ty)?, MemFlagsData::trusted(), out_addr, 0);
                        Ok(Val { ty: (**ret_ty).clone(), kind: ValKind::Scalar(v) })
                    } else {
                        Ok(Val { ty: (**ret_ty).clone(), kind: ValKind::Addr(out_addr) })
                    }
                }
                _ => Err(format!("unsupported LatencyCaller method `{method}`")),
            }
        }
        Ty::Caller(arg_ty, ret_ty) => {
            let key = recv_ty.key();
            match method.as_str() {
                "try_call" => {
                    if m.args.len() != 1 {
                        return Err("Caller::try_call expects one arg".to_string());
                    }
                    let arg = lower_expr(builder, module, shared, state, &m.args[0], Some(arg_ty))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &arg)?;
                    let ret_tmp = if ret_ty.is_unit() {
                        builder.ins().iconst(types::I64, 0)
                    } else {
                        alloc_local(builder, state, ret_ty, shared.model)?
                    };
                    let fname = format!("__cl_caller_{key}_try_call");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr, ret_tmp],
                    )?;
                    let opt_ty = Ty::Option(ret_ty.clone());
                    let opt_addr = alloc_local(builder, state, &opt_ty, shared.model)?;
                    let called = res[0];
                    let is_unbound = builder.ins().icmp_imm_s(IntCC::SignedLessThan, called, 0);
                    emit_cond_fault(builder, state, is_unbound, FAULT_CALLER_RDY_UNBOUND);
                    let is_some = builder.ins().icmp_imm_s(IntCC::NotEqual, called, 0);
                    let some_b = new_block(builder, state);
                    let none_b = new_block(builder, state);
                    let merge_b = new_block(builder, state);
                    builder.ins().brif(is_some, some_b, &[], none_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, some_b);
                    let some_fname = option_helper(shared, &opt_ty, "some")?;
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &some_fname,
                        &[types::I64, types::I64],
                        &[],
                        &[ret_tmp, opt_addr],
                    )?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, none_b);
                    let none_fname = option_helper(shared, &opt_ty, "none")?;
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &none_fname,
                        &[types::I64],
                        &[],
                        &[opt_addr],
                    )?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, merge_b);
                    Ok(Val { ty: opt_ty, kind: ValKind::Addr(opt_addr) })
                }
                "call" => {
                    if m.args.len() != 1 {
                        return Err("Caller::call expects one arg".to_string());
                    }
                    let arg = lower_expr(builder, module, shared, state, &m.args[0], Some(arg_ty))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &arg)?;
                    let ret_tmp = if ret_ty.is_unit() {
                        builder.ins().iconst(types::I64, 0)
                    } else {
                        alloc_local(builder, state, ret_ty, shared.model)?
                    };
                    let fname = format!("__cl_caller_{key}_call");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr, ret_tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    if ret_ty.is_unit() {
                        Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                    } else {
                        load_from_addr(builder, ret_ty, ret_tmp)
                    }
                }
                "rdy" => {
                    let fname = format!("__cl_caller_{key}_rdy");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let is_unbound = builder.ins().icmp_imm_s(IntCC::SignedLessThan, res[0], 0);
                    emit_cond_fault(builder, state, is_unbound, FAULT_CALLER_RDY_UNBOUND);
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                _ => Err(format!("unsupported Caller method `{method}`")),
            }
        }
        Ty::Slice(_) => match method.as_str() {
            "len" => {
                let v = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), recv_addr, 8);
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(v) })
            }
            "is_empty" => {
                let v = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), recv_addr, 8);
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, v, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            _ => Err(format!("unsupported slice method `{method}`")),
        },
        Ty::Array(_, len) => match method.as_str() {
            "len" => {
                let v = match len {
                    ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                    ArrayLen::Param(_) => {
                        let key = format!("ty.{}.len", recv_ty.key());
                        load_layout(builder, shared, state, &key)?
                    }
                };
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(v) })
            }
            "is_empty" => {
                let v = match len {
                    ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                    ArrayLen::Param(_) => {
                        let key = format!("ty.{}.len", recv_ty.key());
                        load_layout(builder, shared, state, &key)?
                    }
                };
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, v, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            _ => Err(format!("unsupported array method `{method}`")),
        },
        Ty::Bits(width) => {
            let n = match width {
                ArrayLen::Const(n) => *n,
                ArrayLen::Param(_) => {
                    return Err("Bits width must be concrete in specialized component".to_string())
                }
            };
            shared.bits_widths.insert(n);
            let pfx = bits_prefix(n);
            match method.as_str() {
                "to_u64" => {
                    let fname = format!("{pfx}_to_u64");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I64],
                        &[recv_addr],
                    )?;
                    Ok(Val { ty: Ty::Int(IntTy::new(false, 64)), kind: ValKind::Scalar(res[0]) })
                }
                "is_zero" => {
                    let fname = format!("{pfx}_is_zero");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "width" => {
                    let v = builder.ins().iconst(types::I64, n as i64);
                    Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(v) })
                }
                "to_bool" => {
                    let fname = format!("{pfx}_to_bool");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "get" => {
                    if m.args.len() != 1 {
                        return Err("Bits::get expects one arg".to_string());
                    }
                    let idx_v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &m.args[0],
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    let idx = load_scalar(builder, &idx_v)?;
                    let fname = format!("{pfx}_get");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, idx],
                    )?;
                    let bad = builder.ins().icmp_imm_s(IntCC::SignedLessThan, res[0], 0);
                    emit_cond_fault(builder, state, bad, 7001);
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "set" => {
                    if m.args.len() != 2 {
                        return Err("Bits::set expects two args".to_string());
                    }
                    let idx_v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &m.args[0],
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    let idx = load_scalar(builder, &idx_v)?;
                    let val_v = lower_expr(builder, module, shared, state, &m.args[1], Some(&Ty::Bool))?;
                    let val = load_scalar(builder, &val_v)?;
                    let val_i32 = builder.ins().uextend(types::I32, val);
                    let fname = format!("{pfx}_set");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I32],
                        &[types::I32],
                        &[recv_addr, idx, val_i32],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "slice" => {
                    if m.args.len() != 1 {
                        return Err("Bits::slice expects one arg".to_string());
                    }
                    let target = method_turbofish_const(m, shared, state)?
                        .ok_or("Bits::slice requires a target width turbofish")?;
                    shared.bits_slices.insert((n, target));
                    shared.bits_widths.insert(target);
                    let lo_v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &m.args[0],
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    let lo = load_scalar(builder, &lo_v)?;
                    let out_ty = Ty::Bits(ArrayLen::Const(target));
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    let fname = format!("{pfx}_slice_{target}");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, lo, out_addr],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                }
                "zext" | "sext" | "sign_extend" => {
                    let target = method_turbofish_const(m, shared, state)?
                        .ok_or("Bits extension requires a target width turbofish")?;
                    let is_sext = method != "zext";
                    shared.bits_exts.insert((n, target, is_sext));
                    shared.bits_widths.insert(target);
                    let out_ty = Ty::Bits(ArrayLen::Const(target));
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    let op = if is_sext { "sext" } else { "zext" };
                    let fname = format!("{pfx}_{op}_{target}");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, out_addr],
                    )?;
                    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                }
                "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                    if m.args.len() != 1 {
                        return Err(format!("Bits::{method} expects one arg"));
                    }
                    let bits_ty = Ty::Bits(ArrayLen::Const(n));
                    let rhs = lower_expr(builder, module, shared, state, &m.args[0], Some(&bits_ty))?;
                    let rhs_ptr = val_ptr(builder, module, shared, state, &rhs)?;
                    let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                    let op = match method.as_str() {
                        "wrapping_add" => "add",
                        "wrapping_sub" => "sub",
                        _ => "mul",
                    };
                    let fname = format!("{pfx}_{op}");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[],
                        &[recv_addr, rhs_ptr, out_addr],
                    )?;
                    Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) })
                }
                "concat" => {
                    if m.args.len() != 1 {
                        return Err("Bits::concat expects one arg".to_string());
                    }
                    let rhs = lower_expr(builder, module, shared, state, &m.args[0], None)?;
                    let mw = match &rhs.ty {
                        Ty::Bits(ArrayLen::Const(m)) => *m,
                        _ => return Err("Bits::concat argument must be Bits<M>".to_string()),
                    };
                    let rw = match expected {
                        Some(Ty::Bits(ArrayLen::Const(r))) => *r,
                        _ => return Err("Bits::concat requires expected result width".to_string()),
                    };
                    shared.bits_concat.insert((n, mw, rw));
                    shared.bits_widths.insert(rw);
                    let rhs_ptr = val_ptr(builder, module, shared, state, &rhs)?;
                    let out_ty = Ty::Bits(ArrayLen::Const(rw));
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    let fname = format!("{pfx}_concat_{mw}_{rw}");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[],
                        &[recv_addr, rhs_ptr, out_addr],
                    )?;
                    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                }
                "wrapping_neg" => {
                    let bits_ty = Ty::Bits(ArrayLen::Const(n));
                    let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                    let fname = format!("{pfx}_neg");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, out_addr],
                    )?;
                    Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) })
                }
                _ => Err(format!("unsupported Bits method `{method}`")),
            }
        }
        Ty::PendingBatch(elem, len) => match method.as_str() {
            "as_slice" => {
                let key = recv_ty.key();
                let fname = format!("__cl_batch_{key}_entry");
                let zero = builder.ins().iconst(types::I64, 0);
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[types::I64],
                    &[recv_addr, zero],
                )?;
                let n = len.const_val().unwrap_or(0);
                let arr_ty = Ty::Array(elem.clone(), ArrayLen::Const(n));
                Ok(Val { ty: arr_ty, kind: ValKind::Addr(res[0]) })
            }
            "push" => {
                if m.args.len() != 1 {
                    return Err("PendingBatch::push expects one arg".to_string());
                }
                let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                let key = recv_ty.key();
                let fname = format!("__cl_batch_{key}_push");
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[types::I32],
                    &[recv_addr, arg_ptr],
                )?;
                emit_dynamic_fault(builder, state, res[0]);
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "len" => {
                let key = recv_ty.key();
                let fname = format!("__cl_batch_{key}_len");
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I64],
                    &[recv_addr],
                )?;
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(res[0]) })
            }
            "is_empty" => {
                let key = recv_ty.key();
                let fname = format!("__cl_batch_{key}_len");
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I64],
                    &[recv_addr],
                )?;
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, res[0], zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "is_full" => {
                let key = recv_ty.key();
                let fname = format!("__cl_batch_{key}_len");
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I64],
                    &[recv_addr],
                )?;
                let cap = match len {
                    ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                    ArrayLen::Param(_) => {
                        let lk = format!("ty.{key}.len");
                        load_layout(builder, shared, state, &lk)?
                    }
                };
                let b = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, res[0], cap);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "capacity" => {
                let key = recv_ty.key();
                let cap = match len {
                    ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                    ArrayLen::Param(_) => {
                        let lk = format!("ty.{key}.len");
                        load_layout(builder, shared, state, &lk)?
                    }
                };
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(cap) })
            }
            "clear" => {
                let key = recv_ty.key();
                let fname = format!("__cl_batch_{key}_clear");
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[],
                    &[recv_addr],
                )?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            _ => Err(format!("unsupported PendingBatch method `{method}`")),
        },
        Ty::Vec(elem) => match method.as_str() {
            "push" => {
                if m.args.len() != 1 {
                    return Err("Vec::push expects one arg".to_string());
                }
                let av = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                let key = recv_ty.key();
                request_std_shim(shared, "vec_push", &recv_ty);
                let fname = format!("__cl_vec_push_{key}");
                let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, ap])?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "len" => {
                let key = recv_ty.key();
                let fname = format!("__cl_vec_{key}_len");
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I64],
                    &[recv_addr],
                )?;
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(res[0]) })
            }
            "is_empty" => {
                let key = recv_ty.key();
                let fname = format!("__cl_vec_{key}_len");
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I64],
                    &[recv_addr],
                )?;
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, res[0], zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "clear" => {
                let key = recv_ty.key();
                let fname = format!("__cl_vec_{key}_clear");
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[],
                    &[recv_addr],
                )?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            _ => Err(format!("unsupported Vec method `{method}`")),
        },
        Ty::VecDeque(elem) => match method.as_str() {
            "clear" => {
                let key = recv_ty.key();
                request_std_shim(shared, "vecdeque_clear", &recv_ty);
                let fname = format!("__cl_vecdeque_clear_{key}");
                let _ = call_extern(builder, module, shared, &fname, &[types::I64], &[], &[recv_addr])?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "len" => {
                let key = recv_ty.key();
                request_std_shim(shared, "vecdeque_len", &recv_ty);
                let fname = format!("__cl_vecdeque_len_{key}");
                let res = call_extern(builder, module, shared, &fname, &[types::I64], &[types::I64], &[recv_addr])?;
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(res[0]) })
            }
            "is_empty" => {
                let key = recv_ty.key();
                request_std_shim(shared, "vecdeque_len", &recv_ty);
                let fname = format!("__cl_vecdeque_len_{key}");
                let res = call_extern(builder, module, shared, &fname, &[types::I64], &[types::I64], &[recv_addr])?;
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, res[0], zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "push_back" | "push_front" => {
                if m.args.len() != 1 {
                    return Err(format!("VecDeque::{method} expects one arg"));
                }
                let av = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                let key = recv_ty.key();
                let kind = if method == "push_back" { "vecdeque_push_back" } else { "vecdeque_push_front" };
                request_std_shim(shared, kind, &recv_ty);
                let fname = format!("__cl_{kind}_{key}");
                let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, ap])?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "pop_front" => {
                let out_ty = Ty::Option(elem.clone());
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let key = recv_ty.key();
                request_std_shim(shared, "vecdeque_pop_front", &recv_ty);
                let fname = format!("__cl_vecdeque_pop_front_{key}");
                let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, out_addr])?;
                Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
            }
            "front" => {
                let out_ty = Ty::Option(Box::new(Ty::Ref(elem.clone())));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let key = recv_ty.key();
                request_std_shim(shared, "vecdeque_front", &recv_ty);
                let fname = format!("__cl_vecdeque_front_{key}");
                let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, out_addr])?;
                Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
            }
            _ => Err(format!("unsupported VecDeque method `{method}`")),
        },
        Ty::Option(elem) => match method.as_str() {
            "or" => {
                if m.args.len() != 1 {
                    return Err("Option::or expects one arg".to_string());
                }
                let arg = lower_expr(builder, module, shared, state, &m.args[0], Some(&recv_ty))?;
                let arg_addr = val_ptr(builder, module, shared, state, &arg)?;
                let res_addr = alloc_local(builder, state, &recv_ty, shared.model)?;
                let fname = option_helper(shared, &recv_ty, "or")?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[recv_addr, arg_addr, res_addr],
                )?;
                Ok(Val { ty: recv_ty.clone(), kind: ValKind::Addr(res_addr) })
            }
            "is_some" | "is_none" => {
                let fname = option_helper(shared, &recv_ty, "is_some")?;
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I32],
                    &[recv_addr],
                )?;
                let zero = builder.ins().iconst(types::I32, 0);
                let b = if method == "is_some" {
                    builder.ins().icmp(IntCC::NotEqual, res[0], zero)
                } else {
                    builder.ins().icmp(IntCC::Equal, res[0], zero)
                };
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "unwrap" => {
                let fname = option_helper(shared, &recv_ty, "is_some")?;
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64],
                    &[types::I32],
                    &[recv_addr],
                )?;
                let is_none = builder.ins().icmp_imm_s(IntCC::Equal, res[0], 0);
                emit_cond_fault(builder, state, is_none, 5001);
                let tmp = alloc_local(builder, state, elem, shared.model)?;
                let payload_fname = option_helper(shared, &recv_ty, "payload")?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &payload_fname,
                    &[types::I64, types::I64],
                    &[],
                    &[recv_addr, tmp],
                )?;
                load_from_addr(builder, elem, tmp)
            }
            "unwrap_or" => {
                if m.args.len() != 1 {
                    return Err("Option::unwrap_or expects one arg".to_string());
                }
                let default = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let default_ptr = val_ptr(builder, module, shared, state, &default)?;
                let res_addr = alloc_local(builder, state, elem, shared.model)?;
                let fname = option_helper(shared, &recv_ty, "unwrap_or")?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[recv_addr, default_ptr, res_addr],
                )?;
                load_from_addr(builder, elem, res_addr)
            }
            _ => Err(format!("unsupported Option method `{method}`")),
        },
        _ => Err(format!(
            "unsupported method `{method}` on {}",
            recv.ty.key()
        )),
    }
}

fn lower_int_method(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    recv: &Val,
    m: &syn::ExprMethodCall,
    method: &str,
) -> Result<Val, String> {
    let ty = recv.ty.clone();
    let it = ty.int().ok_or("integer method on non-integer")?;
    let lv = load_scalar(builder, recv)?;
    let cty = cl_type(&ty)?;
    let lower_rhs = |builder: &mut FunctionBuilder,
                     module: &mut ObjectModule,
                     shared: &mut Shared,
                     state: &mut State|
     -> Result<Value, String> {
        if m.args.len() != 1 {
            return Err(format!("integer method `{method}` expects one arg"));
        }
        let r = lower_expr(builder, module, shared, state, &m.args[0], Some(&ty))?;
        let rv_raw = load_scalar(builder, &r)?;
        let rty = r.ty.int().ok_or("integer method arg must be integer")?;
        let rv = if rty.bits < it.bits {
            if rty.signed {
                builder.ins().sextend(cty, rv_raw)
            } else {
                builder.ins().uextend(cty, rv_raw)
            }
        } else if rty.bits > it.bits {
            builder.ins().ireduce(cty, rv_raw)
        } else {
            rv_raw
        };
        Ok(rv)
    };
    let mut out_ty = ty.clone();
    let v = match method {
        "unsigned_abs" => {
            if it.signed {
                out_ty = Ty::Int(IntTy::new(false, it.bits));
                let zero = emit_iconst(builder, &ty, 0)?;
                let neg = builder.ins().isub(zero, lv);
                let is_neg = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                builder.ins().select(is_neg, neg, lv)
            } else {
                lv
            }
        }
        "saturating_neg" => {
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let neg = builder.ins().isub(zero, lv);
                let is_min = builder.ins().icmp(IntCC::Equal, lv, min);
                builder.ins().select(is_min, max, neg)
            } else {
                emit_iconst(builder, &ty, 0)?
            }
        }
        "saturating_add" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let (res, ov) = emit_int_add_overflow(builder, &ty, &it, lv, rv)?;
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let is_neg = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                let sat = builder.ins().select(is_neg, min, max);
                builder.ins().select(ov, sat, res)
            } else {
                let max = emit_iconst(builder, &ty, -1)?;
                builder.ins().select(ov, max, res)
            }
        }
        "saturating_sub" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let (res, ov) = emit_int_sub_overflow(builder, &ty, &it, lv, rv)?;
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let is_neg = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                let sat = builder.ins().select(is_neg, min, max);
                builder.ins().select(ov, sat, res)
            } else {
                let zero = emit_iconst(builder, &ty, 0)?;
                builder.ins().select(ov, zero, res)
            }
        }
        "saturating_mul" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let (res, ov) = emit_int_mul_overflow(builder, &ty, &it, lv, rv)?;
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let sa = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                let sb = builder.ins().icmp(IntCC::SignedLessThan, rv, zero);
                let diff = builder.ins().icmp(IntCC::NotEqual, sa, sb);
                let sat = builder.ins().select(diff, min, max);
                builder.ins().select(ov, sat, res)
            } else {
                let max = emit_iconst(builder, &ty, -1)?;
                builder.ins().select(ov, max, res)
            }
        }
        "min" | "max" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let cc = match (method, it.signed) {
                ("min", true) => IntCC::SignedLessThan,
                ("min", false) => IntCC::UnsignedLessThan,
                ("max", true) => IntCC::SignedGreaterThan,
                _ => IntCC::UnsignedGreaterThan,
            };
            let cmp = builder.ins().icmp(cc, lv, rv);
            builder.ins().select(cmp, lv, rv)
        }
        "wrapping_add" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().iadd(lv, rv)
        }
        "wrapping_sub" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().isub(lv, rv)
        }
        "wrapping_mul" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().imul(lv, rv)
        }
        "wrapping_div" | "wrapping_rem" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            if it.bits == 128 {
                let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                let (l_lo, l_hi) = builder.ins().isplit(lv);
                let (r_lo, r_hi) = builder.ins().isplit(rv);
                let is_div = method == "wrapping_div";
                let fname = match (is_div, it.signed) {
                    (true, true) => "__cl_i128_div",
                    (true, false) => "__cl_u128_div",
                    (false, true) => "__cl_i128_rem",
                    (false, false) => "__cl_u128_rem",
                };
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    fname,
                    &[types::I64, types::I64, types::I64, types::I64, types::I64],
                    &[],
                    &[l_lo, l_hi, r_lo, r_hi, out_addr],
                )?;
                builder
                    .ins()
                    .load(types::I128, MemFlagsData::trusted(), out_addr, 0)
            } else if it.signed {
                if method == "wrapping_div" {
                    builder.ins().sdiv(lv, rv)
                } else {
                    builder.ins().srem(lv, rv)
                }
            } else if method == "wrapping_div" {
                builder.ins().udiv(lv, rv)
            } else {
                builder.ins().urem(lv, rv)
            }
        }
        "wrapping_neg" => builder.ins().ineg(lv),
        "wrapping_shl" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().ishl(lv, rv)
        }
        "wrapping_shr" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            if it.signed { builder.ins().sshr(lv, rv) } else { builder.ins().ushr(lv, rv) }
        }
        "rotate_left" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().rotl(lv, rv)
        }
        "rotate_right" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().rotr(lv, rv)
        }
        "count_ones" => builder.ins().popcnt(lv),
        "leading_zeros" => builder.ins().clz(lv),
        "trailing_zeros" => builder.ins().ctz(lv),
        _ => return Err(format!("unsupported integer method `{method}` on {}", ty.key())),
    };
    Ok(Val { ty: out_ty, kind: ValKind::Scalar(v) })
}

fn load_from_addr(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    addr: Value,
) -> Result<Val, String> {
    if ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(ty)?, MemFlagsData::trusted(), addr, 0);
        Ok(Val {
            ty: ty.clone(),
            kind: ValKind::Scalar(v),
        })
    } else {
        Ok(Val {
            ty: ty.clone(),
            kind: ValKind::Addr(addr),
        })
    }
}

fn val_ptr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    v: &Val,
) -> Result<Value, String> {
    match &v.kind {
        ValKind::Addr(a) => Ok(*a),
        ValKind::Scalar(_) => {
            let tmp = alloc_local(builder, state, &v.ty, shared.model)?;
            store_scalar(builder, v, tmp)?;
            Ok(tmp)
        }
        ValKind::EnumConst { .. } => {
            let tmp = alloc_local(builder, state, &v.ty, shared.model)?;
            store_value_state(builder, module, shared, state, v, tmp)?;
            Ok(tmp)
        }
        ValKind::Unit => {
            let tmp = alloc_local(builder, state, &Ty::Unit, shared.model)?;
            Ok(tmp)
        }
    }
}

fn int_ty_from_suffix(suffix: &str) -> Option<Ty> {
    let t = match suffix {
        "u8" => IntTy::new(false, 8),
        "u16" => IntTy::new(false, 16),
        "u32" => IntTy::new(false, 32),
        "u64" => IntTy::new(false, 64),
        "u128" => IntTy::new(false, 128),
        "usize" => IntTy::usize(),
        "i8" => IntTy::new(true, 8),
        "i16" => IntTy::new(true, 16),
        "i32" => IntTy::new(true, 32),
        "i64" => IntTy::new(true, 64),
        "i128" => IntTy::new(true, 128),
        "isize" => IntTy::isize(),
        _ => return None,
    };
    Some(Ty::Int(t))
}

fn eval_const_expr(
    expr: &syn::Expr,
    consts: &HashMap<String, i128>,
    const_types: &HashMap<String, Ty>,
    expected: Option<&Ty>,
) -> Result<(i128, Ty), String> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => {
                let ty = int_ty_from_suffix(i.suffix())
                    .or_else(|| expected.cloned().filter(|t| t.is_int()))
                    .unwrap_or(Ty::Int(IntTy::new(true, 32)));
                let v = i
                    .base10_parse::<i128>()
                    .map_err(|e| format!("bad const int literal: {e}"))?;
                Ok((v, ty))
            }
            syn::Lit::Bool(b) => Ok((if b.value { 1 } else { 0 }, Ty::Bool)),
            _ => Err("unsupported const_lit literal".to_string()),
        },
        syn::Expr::Path(p) => {
            if p.path.segments.len() == 1 {
                let name = p.path.segments[0].ident.to_string();
                if let Some(v) = consts.get(&name) {
                    let ty = const_types
                        .get(&name)
                        .cloned()
                        .unwrap_or(Ty::Int(IntTy::usize()));
                    return Ok((*v, ty));
                }
                return Err(format!("unknown const `{name}` in const_lit!"));
            }
            if p.path.segments.len() == 2 {
                let tname = p.path.segments[0].ident.to_string();
                let assoc = p.path.segments[1].ident.to_string();
                let ty = int_ty_from_suffix(&tname)
                    .ok_or_else(|| format!("unknown const type `{tname}`"))?;
                let it = ty.int().unwrap();
                let v = match assoc.as_str() {
                    "MAX" => {
                        if it.signed {
                            if it.bits >= 128 { i128::MAX } else { (1i128 << (it.bits - 1)) - 1 }
                        } else if it.bits >= 128 {
                            u128::MAX as i128
                        } else {
                            (1i128 << it.bits) - 1
                        }
                    }
                    "MIN" => {
                        if it.signed {
                            if it.bits >= 128 { i128::MIN } else { -(1i128 << (it.bits - 1)) }
                        } else {
                            0
                        }
                    }
                    _ => return Err(format!("unsupported const path `{tname}::{assoc}`")),
                };
                return Ok((v, ty));
            }
            Err("unsupported const_lit path".to_string())
        }
        syn::Expr::Unary(u) => {
            let (v, ty) = eval_const_expr(&u.expr, consts, const_types, expected)?;
            match u.op {
                syn::UnOp::Neg(_) => Ok((-v, ty)),
                syn::UnOp::Not(_) => {
                    if ty == Ty::Bool {
                        Ok((if v == 0 { 1 } else { 0 }, Ty::Bool))
                    } else {
                        Ok((!v, ty))
                    }
                }
                _ => Err("unsupported unary op in const_lit!".to_string()),
            }
        }
        syn::Expr::Cast(c) => {
            let (v, _) = eval_const_expr(&c.expr, consts, const_types, None)?;
            let target = resolve_type(
                &c.ty,
                consts,
                &HashSet::new(),
                &HashSet::new(),
                None,
                &HashSet::new(),
                &HashSet::new(),
            )?;
            let it = target.int().ok_or("const_lit cast target must be integer")?;
            let mask = if it.bits >= 128 {
                u128::MAX
            } else {
                (1u128 << it.bits) - 1
            };
            let mut r = (v as u128) & mask;
            if it.signed && it.bits < 128 && (r & (1u128 << (it.bits - 1))) != 0 {
                r |= !mask;
            }
            Ok((r as i128, target))
        }
        syn::Expr::Binary(b) => {
            let (lv, lty) = eval_const_expr(&b.left, consts, const_types, expected)?;
            let (rv, rty) = eval_const_expr(&b.right, consts, const_types, Some(&lty))?;
            let ty = if lty.is_int() { lty } else { rty };
            let v = match b.op {
                syn::BinOp::Add(_) => lv.wrapping_add(rv),
                syn::BinOp::Sub(_) => lv.wrapping_sub(rv),
                syn::BinOp::Mul(_) => lv.wrapping_mul(rv),
                syn::BinOp::Div(_) => {
                    if rv == 0 { return Err("const_lit! divide by zero".to_string()); }
                    lv / rv
                }
                syn::BinOp::Rem(_) => {
                    if rv == 0 { return Err("const_lit! remainder by zero".to_string()); }
                    lv % rv
                }
                syn::BinOp::BitAnd(_) => lv & rv,
                syn::BinOp::BitOr(_) => lv | rv,
                syn::BinOp::BitXor(_) => lv ^ rv,
                syn::BinOp::Shl(_) => lv.wrapping_shl(rv as u32),
                syn::BinOp::Shr(_) => lv.wrapping_shr(rv as u32),
                syn::BinOp::Eq(_) => return Ok((if lv == rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Ne(_) => return Ok((if lv != rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Lt(_) => return Ok((if lv < rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Le(_) => return Ok((if lv <= rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Gt(_) => return Ok((if lv > rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Ge(_) => return Ok((if lv >= rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::And(_) => return Ok((if lv != 0 && rv != 0 { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Or(_) => return Ok((if lv != 0 || rv != 0 { 1 } else { 0 }, Ty::Bool)),
                _ => return Err("unsupported binary op in const_lit!".to_string()),
            };
            Ok((v, ty))
        }
        syn::Expr::Paren(p) => eval_const_expr(&p.expr, consts, const_types, expected),
        syn::Expr::Group(g) => eval_const_expr(&g.expr, consts, const_types, expected),
        _ => Err(format!(
            "unsupported const_lit! expression: {}",
            quote::quote!(#expr)
        )),
    }
}

fn lower_macro(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    mac: &syn::Macro,
) -> Result<Val, String> {
    let name = mac
        .path
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default();
    match name.as_str() {
        "assert" => {
            let args: syn::punctuated::Punctuated<syn::Expr, syn::Token![,]> =
                syn::parse::Parser::parse2(
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
                    mac.tokens.clone(),
                )
                .map_err(|e| format!("parse assert!: {e}"))?;
            let mut it = args.into_iter();
            let cond_expr = it.next().ok_or("assert! needs a condition")?;
            let msg_expr = it.next();
            let cond = lower_expr(builder, module, shared, state, &cond_expr, Some(&Ty::Bool))?;
            let cv = load_scalar(builder, &cond)?;
            let code = shared.next_assert_code;
            shared.next_assert_code += 1;
            let msg = match msg_expr {
                Some(syn::Expr::Lit(l)) => match &l.lit {
                    syn::Lit::Str(s) => s.value(),
                    _ => "assertion failed".to_string(),
                },
                Some(_) => "assertion failed".to_string(),
                None => format!("assertion failed: {}", quote::quote!(#cond_expr)),
            };
            shared.faults.push((code, msg));
            let is_false = builder.ins().icmp_imm_s(IntCC::Equal, cv, 0);
            emit_cond_fault(builder, state, is_false, code);
            Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
        }
        "panic" => {
            let code = shared.next_assert_code;
            shared.next_assert_code += 1;
            let msg = match syn::parse2::<syn::LitStr>(mac.tokens.clone()) {
                Ok(s) => s.value(),
                Err(_) => "explicit panic".to_string(),
            };
            shared.faults.push((code, msg));
            let fault_block = new_block(builder, state);
            let after_block = new_block(builder, state);
            builder.ins().jump(fault_block, &[]);
            state.terminated = true;
            switch_block(builder, state, fault_block);
            let c = builder.ins().iconst(types::I32, code as i64);
            builder.ins().return_(&[c]);
            state.terminated = true;
            switch_block(builder, state, after_block);
            Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
        }
        "const_lit" => {
            let expr: syn::Expr = syn::parse2(mac.tokens.clone())
                .map_err(|e| format!("parse const_lit!: {e}"))?;
            let (v, ty) = eval_const_expr(&expr, &state.const_values, &state.const_types, None)?;
            let cty = cl_type(&ty)?;
            let val = builder.ins().iconst(cty, v as i64);
            Ok(Val { ty, kind: ValKind::Scalar(val) })
        }
        "ghost" => {
            // ghost!(self.hist += 1): compile the inner statement/expression.
            let expr: syn::Expr = syn::parse2(mac.tokens.clone())
                .map_err(|e| format!("parse ghost!: {e}"))?;
            lower_expr(builder, module, shared, state, &expr, None)
        }
        _ => Err(format!("unsupported macro `{name}!`")),
    }
}

fn collect_iter_chain<'a>(
    expr: &'a syn::Expr,
    ops: &mut Vec<&'a syn::ExprMethodCall>,
) -> Result<&'a syn::Expr, String> {
    if let syn::Expr::MethodCall(mc) = expr {
        let name = mc.method.to_string();
        if matches!(name.as_str(), "iter" | "copied" | "map" | "drain") {
            let base = collect_iter_chain(&mc.receiver, ops)?;
            ops.push(mc);
            return Ok(base);
        }
    }
    Ok(expr)
}

fn collect_pat_names(pat: &syn::Pat, out: &mut HashSet<String>) {
    match pat {
        syn::Pat::Ident(pi) => {
            out.insert(pi.ident.to_string());
        }
        syn::Pat::Reference(pr) => collect_pat_names(&pr.pat, out),
        syn::Pat::Tuple(tp) => {
            for e in &tp.elems {
                collect_pat_names(e, out);
            }
        }
        syn::Pat::Type(pt) => collect_pat_names(&pt.pat, out),
        _ => {}
    }
}

struct FreeVarCollector {
    names: Vec<String>,
    bound: HashSet<String>,
}

impl<'ast> Visit<'ast> for FreeVarCollector {
    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        if p.qself.is_none() && p.path.segments.len() == 1 {
            let n = p.path.segments[0].ident.to_string();
            if !self.bound.contains(&n) && !self.names.contains(&n) {
                self.names.push(n);
            }
        }
        syn::visit::visit_expr_path(self, p);
    }
}

fn bind_closure_pattern(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    pat: &syn::Pat,
    ty: &Ty,
    addr: Value,
) -> Result<(), String> {
    match pat {
        syn::Pat::Ident(pi) => {
            state.bind(pi.ident.to_string(), Local { ty: ty.clone(), addr });
            Ok(())
        }
        syn::Pat::Wild(_) => Ok(()),
        syn::Pat::Reference(pr) => bind_closure_pattern(builder, module, shared, state, &pr.pat, ty, addr),
        syn::Pat::Tuple(tp) => {
            let elems = ty
                .tuple_elems()
                .ok_or_else(|| "tuple pattern on non-tuple".to_string())?
                .to_vec();
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            for (i, ep) in tp.elems.iter().enumerate() {
                let ety = elems[i].clone();
                let eaddr = builder.ins().iadd(addr, offsets[i]);
                bind_closure_pattern(builder, module, shared, state, ep, &ety, eaddr)?;
            }
            Ok(())
        }
        syn::Pat::Type(pt) => bind_closure_pattern(builder, module, shared, state, &pt.pat, ty, addr),
        _ => Err("unsupported closure parameter pattern".to_string()),
    }
}

fn compile_closure_fn(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    outer: &State,
    closure: &syn::ExprClosure,
    arg_tys: &[Ty],
    ret_ty: &Ty,
    captures: &[(String, Ty, usize)],
) -> Result<FuncId, String> {
    let name = format!("__cl_closure_{}", shared.closure_counter);
    shared.closure_counter += 1;
    let mut params: Vec<Type> = vec![types::I64]; // ctx
    params.extend(vec![types::I64; arg_tys.len()]);
    params.push(types::I64); // out_ptr
    let sig = sysv_sig(&params, &[types::I32]);
    let fid = module
        .declare_function(&name, Linkage::Local, &sig)
        .map_err(|e| format!("declare {name}: {e}"))?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let entry_params = b.block_params(entry).to_vec();
    let ctx_ptr = entry_params[0];
    let arg_ptrs = entry_params[1..1 + arg_tys.len()].to_vec();
    let out_ptr = entry_params[1 + arg_tys.len()];
    let stack_slot = b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        STACK_SIZE as u32,
        4,
    ));
    let max_locals = STACK_SIZE / LOCAL_STRIDE;
    let mut local_addrs = Vec::with_capacity(max_locals);
    for i in 0..max_locals {
        local_addrs.push(
            b.ins()
                .stack_addr(types::I64, stack_slot, (i * LOCAL_STRIDE) as i32),
        );
    }
    let zero_self = b.ins().iconst(types::I64, 0);
    let mut cstate = State {
        comp_name: outer.comp_name.clone(),
        module_path: outer.module_path.clone(),
        action_name: name.clone(),
        self_ptr: zero_self,
        out_ptr,
        desc: outer.desc,
        ret_ty: ret_ty.clone(),
        local_addrs,
        next_local_idx: 0,
        scopes: vec![HashMap::new()],
        blocks: vec![entry],
        terminated: false,
        const_values: outer.const_values.clone(),
        const_types: outer.const_types.clone(),
        type_subst: outer.type_subst.clone(),
        impl_type: outer.impl_type.clone(),
        drain_iters: vec![HashMap::new()],
        loops: Vec::new(),
        temp_guards: Vec::new(),
        scope_guards: vec![Vec::new()],
    };
    for (name, ty, off) in captures {
        let val = b
            .ins()
            .load(types::I64, MemFlagsData::trusted(), ctx_ptr, *off as i32);
        if name == "__cl_desc" {
            cstate.desc = val;
            continue;
        }
        cstate.bind(name.clone(), Local { ty: ty.clone(), addr: val });
    }
    for (i, pat) in closure.inputs.iter().enumerate() {
        bind_closure_pattern(&mut b, module, shared, &mut cstate, pat, &arg_tys[i], arg_ptrs[i])?;
    }
    let body_val = lower_expr(&mut b, module, shared, &mut cstate, &closure.body, Some(ret_ty))?;
    if !cstate.terminated {
        if !ret_ty.is_unit() {
            store_value_state(&mut b, module, shared, &mut cstate, &body_val, out_ptr)?;
        }
        let zero = b.ins().iconst(types::I32, 0);
        b.ins().return_(&[zero]);
        cstate.terminated = true;
    }
    for blk in &cstate.blocks {
        b.seal_block(*blk);
    }
    b.finalize(module.target_config());
    if let Err(e) = module.define_function(fid, &mut ctx) {
        return Err(format!("define {name}: {e:?}"));
    }
    let _ = builder;
    Ok(fid)
}

fn compile_closure_with_captures(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    closure: &syn::ExprClosure,
    arg_tys: &[Ty],
    ret_ty: &Ty,
) -> Result<(FuncId, Value), String> {
    let mut bound = HashSet::new();
    for p in &closure.inputs {
        collect_pat_names(p, &mut bound);
    }
    let mut collector = FreeVarCollector { names: Vec::new(), bound };
    collector.visit_expr(&closure.body);
    let mut captures: Vec<(String, Ty, Value)> = Vec::new();
    for name in collector.names {
        if name == "self" {
            captures.push((name, Ty::Struct(state.comp_name.clone()), state.self_ptr));
        } else if let Some(local) = state.lookup(&name) {
            captures.push((name, local.ty, local.addr));
        }
    }
    let ctx_ty = Ty::Array(
        Box::new(Ty::Int(IntTy::new(false, 64))),
        ArrayLen::Const(captures.len() + 1),
    );
    let ctx_addr = alloc_local(builder, state, &ctx_ty, shared.model)?;
    builder
        .ins()
        .store(MemFlagsData::trusted(), state.desc, ctx_addr, 0);
    for (i, (_, _, addr)) in captures.iter().enumerate() {
        builder
            .ins()
            .store(MemFlagsData::trusted(), *addr, ctx_addr, ((i + 1) * 8) as i32);
    }
    let mut cap_meta: Vec<(String, Ty, usize)> =
        vec![("__cl_desc".to_string(), Ty::Unknown, 0)];
    for (i, (n, t, _)) in captures.iter().enumerate() {
        cap_meta.push((n.clone(), t.clone(), (i + 1) * 8));
    }
    let fid = compile_closure_fn(
        builder,
        module,
        shared,
        state,
        closure,
        arg_tys,
        ret_ty,
        &cap_meta,
    )?;
    Ok((fid, ctx_addr))
}

fn apply_closure(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    closure: &syn::ExprClosure,
    args: &[Val],
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if closure.inputs.len() != args.len() {
        return Err("closure arity mismatch".to_string());
    }
    state.push_scope();
    for (pat, val) in closure.inputs.iter().zip(args.iter()) {
        let name = match pat {
            syn::Pat::Ident(pi) => pi.ident.to_string(),
            _ => return Err("unsupported closure parameter pattern".to_string()),
        };
        let addr = alloc_local(builder, state, &val.ty, shared.model)?;
        store_value_state(builder, module, shared, state, val, addr)?;
        state.bind(name, Local { ty: val.ty.clone(), addr });
    }
    let res = lower_expr(builder, module, shared, state, &closure.body, expected);
    state.pop_scope();
    res
}

fn lower_iter_fold(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    method: &str,
) -> Result<Val, String> {
    let mut ops: Vec<&syn::ExprMethodCall> = Vec::new();
    let base_expr = collect_iter_chain(&m.receiver, &mut ops)?;
    let base = lower_expr(builder, module, shared, state, base_expr, None)?;
    let (base_addr, base_ty) = match &base.kind {
        ValKind::Addr(a) => {
            let ty = match &base.ty {
                Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
                t => t.clone(),
            };
            (*a, ty)
        }
        _ => return Err("iterator base must be an address".to_string()),
    };
    let mut map_closure: Option<&syn::ExprClosure> = None;
    let mut drain = false;
    for op in &ops {
        match op.method.to_string().as_str() {
            "iter" | "copied" => {}
            "drain" => drain = true,
            "map" => {
                if op.args.len() != 1 {
                    return Err("map expects one closure".to_string());
                }
                match &op.args[0] {
                    syn::Expr::Closure(c) => map_closure = Some(c),
                    _ => return Err("map expects a closure".to_string()),
                }
            }
            other => return Err(format!("unsupported iterator method `{other}`")),
        }
    }
    if drain {
        let di = lower_drain_iter_from_val(builder, module, shared, state, &base)?;
        let end_v = builder
            .ins()
            .load(types::I64, MemFlagsData::trusted(), di.end_addr, 0);
        return lower_iter_fold_loop(
            builder,
            module,
            shared,
            state,
            m,
            method,
            di.arr_addr,
            di.elem_ty,
            end_v,
            None,
            map_closure,
        );
    }
    let (elem_ty, len_val, batch_key): (Ty, Value, Option<String>) = match &base_ty {
        Ty::Array(elem, len) => {
            let n = match len {
                ArrayLen::Const(n) => *n,
                ArrayLen::Param(_) => {
                    let key = format!("ty.{}.len", base_ty.key());
                    let v = load_layout(builder, shared, state, &key)?;
                    return lower_iter_fold_loop(
                        builder, module, shared, state, m, method, base_addr, (**elem).clone(),
                        v, None, map_closure,
                    );
                }
            };
            let v = builder.ins().iconst(types::I64, n as i64);
            ((**elem).clone(), v, None)
        }
        Ty::PendingBatch(elem, _) => {
            let key = base_ty.key();
            let fname = format!("__cl_batch_{key}_len");
            let res = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64],
                &[types::I64],
                &[base_addr],
            )?;
            ((**elem).clone(), res[0], Some(key))
        }
        _ => return Err(format!("unsupported iterator base type {}", base_ty.key())),
    };
    lower_iter_fold_loop(
        builder, module, shared, state, m, method, base_addr, elem_ty, len_val, batch_key,
        map_closure,
    )
}

fn lower_iter_fold_loop(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    method: &str,
    base_addr: Value,
    elem_ty: Ty,
    len_val: Value,
    batch_key: Option<String>,
    map_closure: Option<&syn::ExprClosure>,
) -> Result<Val, String> {
    if method == "count" {
        return Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(len_val) });
    }
    if m.args.len() != 2 {
        return Err("fold expects init and closure".to_string());
    }
    let init = lower_expr(builder, module, shared, state, &m.args[0], None)?;
    let fold_closure = match &m.args[1] {
        syn::Expr::Closure(c) => c,
        _ => return Err("fold expects a closure".to_string()),
    };
    let acc_ty = init.ty.clone();
    let acc_addr = alloc_local(builder, state, &acc_ty, shared.model)?;
    store_value_state(builder, module, shared, state, &init, acc_addr)?;
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), len_val, end_addr, 0);
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let step = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let idx_v = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let end_v = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), end_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_v);
    builder.ins().brif(cond, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: step,
    });
    let eaddr = if let Some(key) = &batch_key {
        let entry_fname = format!("__cl_batch_{key}_entry");
        let res = call_extern(
            builder,
            module,
            shared,
            &entry_fname,
            &[types::I64, types::I64],
            &[types::I64],
            &[base_addr, idx_v],
        )?;
        res[0]
    } else {
        let esize = size_of_ty(builder, shared, state, &elem_ty)?;
        let off = builder.ins().imul(idx_v, esize);
        builder.ins().iadd(base_addr, off)
    };
    let elem_val = if elem_ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(&elem_ty)?, MemFlagsData::trusted(), eaddr, 0);
        Val { ty: elem_ty.clone(), kind: ValKind::Scalar(v) }
    } else {
        Val { ty: elem_ty.clone(), kind: ValKind::Addr(eaddr) }
    };
    let elem_val = if let Some(c) = map_closure {
        apply_closure(builder, module, shared, state, c, &[elem_val], None)?
    } else {
        elem_val
    };
    let acc_val = if acc_ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(&acc_ty)?, MemFlagsData::trusted(), acc_addr, 0);
        Val { ty: acc_ty.clone(), kind: ValKind::Scalar(v) }
    } else {
        Val { ty: acc_ty.clone(), kind: ValKind::Addr(acc_addr) }
    };
    let next_acc = apply_closure(
        builder,
        module,
        shared,
        state,
        fold_closure,
        &[acc_val, elem_val],
        Some(&acc_ty),
    )?;
    store_value_state(builder, module, shared, state, &next_acc, acc_addr)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(step, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, step);
    let cur = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let next = builder.ins().iadd_imm_s(cur, 1);
    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, exit);
    let out = if acc_ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(&acc_ty)?, MemFlagsData::trusted(), acc_addr, 0);
        Val { ty: acc_ty, kind: ValKind::Scalar(v) }
    } else {
        Val { ty: acc_ty, kind: ValKind::Addr(acc_addr) }
    };
    Ok(out)
}

fn lower_while(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    w: &syn::ExprWhile,
) -> Result<Val, String> {
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let cond = lower_expr(builder, module, shared, state, &w.cond, Some(&Ty::Bool))?;
    let cv = load_scalar(builder, &cond)?;
    builder.ins().brif(cv, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: header,
    });
    let _ = lower_block(builder, module, shared, state, &w.body, None)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(header, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, exit);
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_loop(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    l: &syn::ExprLoop,
) -> Result<Val, String> {
    let body = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(body, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: body,
    });
    let _ = lower_block(builder, module, shared, state, &l.body, None)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(body, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, exit);
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_drain_iter_from_val(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    recv: &Val,
) -> Result<DrainIter, String> {
    let recv_addr = match &recv.kind {
        ValKind::Addr(a) => *a,
        _ => return Err("PendingBatch::drain receiver must be an address".to_string()),
    };
    let recv_ty = match &recv.ty {
        Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
        t => t.clone(),
    };
    let Ty::PendingBatch(elem, len) = &recv_ty else {
        return Err("drain() is only supported on PendingBatch".to_string());
    };
    let elem = (**elem).clone();
    let n = len
        .const_val()
        .ok_or_else(|| "PendingBatch::drain requires a concrete capacity".to_string())?;
    let arr_ty = Ty::Array(Box::new(elem.clone()), ArrayLen::Const(n));
    let arr_addr = alloc_local(builder, state, &arr_ty, shared.model)?;
    let key = recv_ty.key();
    let drain_fname = format!("__cl_batch_{key}_drain");
    let drain_res = call_extern(
        builder,
        module,
        shared,
        &drain_fname,
        &[types::I64, types::I64],
        &[types::I64],
        &[recv_addr, arr_addr],
    )?;
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), drain_res[0], end_addr, 0);
    Ok(DrainIter {
        arr_addr,
        idx_addr,
        end_addr,
        elem_ty: elem,
    })
}

fn lower_drain_iter_expr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
) -> Result<DrainIter, String> {
    let recv = lower_expr(builder, module, shared, state, expr, None)?;
    lower_drain_iter_from_val(builder, module, shared, state, &recv)
}

fn lower_for(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    f: &syn::ExprForLoop,
) -> Result<Val, String> {
    if let syn::Expr::MethodCall(mc) = &*f.expr {
        if mc.method == "drain" && mc.args.is_empty() {
            let di = lower_drain_iter_expr(builder, module, shared, state, &mc.receiver)?;
            let arr_addr = di.arr_addr;
            let idx_addr = di.idx_addr;
            let end_addr = di.end_addr;
            let elem = di.elem_ty;
            let header = new_block(builder, state);
            let body = new_block(builder, state);
            let step = new_block(builder, state);
            let exit = new_block(builder, state);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, header);
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let end_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), end_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_v);
            builder.ins().brif(cond, body, &[], exit, &[]);
            state.terminated = true;
            switch_block(builder, state, body);
            state.loops.push(LoopCtx {
                break_block: exit,
                continue_block: step,
            });
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let off = builder.ins().imul(idx_v, esize);
            let eaddr = builder.ins().iadd(arr_addr, off);
            state.push_scope();
            bind_pat_at(builder, module, shared, state, &f.pat, &elem, eaddr)?;
            let _ = lower_block(builder, module, shared, state, &f.body, None)?;
            state.pop_scope();
            state.loops.pop();
            if !state.terminated {
                builder.ins().jump(step, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, step);
            let cur = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let next = builder.ins().iadd_imm_s(cur, 1);
            builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, exit);
            return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
        }
    }
    if let syn::Expr::MethodCall(mc) = &*f.expr {
        if mc.method == "as_slice" && mc.args.is_empty() {
            let arr_val = lower_expr(builder, module, shared, state, &f.expr, None)?;
            let (elem, len) = match &arr_val.ty {
                Ty::Array(e, l) => ((**e).clone(), l.clone()),
                _ => return Err(format!("as_slice for-loop on non-array {}", arr_val.ty.key())),
            };
            let arr_addr = match &arr_val.kind {
                ValKind::Addr(a) => *a,
                _ => return Err("as_slice for-loop receiver must be an address".to_string()),
            };
            let idx_ty = Ty::Int(IntTy::usize());
            let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
            let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
            let zero = builder.ins().iconst(types::I64, 0);
            let end_v = match len {
                ArrayLen::Const(n) => builder.ins().iconst(types::I64, n as i64),
                ArrayLen::Param(_) => {
                    let key = format!("ty.{}.len", arr_val.ty.key());
                    load_layout(builder, shared, state, &key)?
                }
            };
            builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
            builder.ins().store(MemFlagsData::trusted(), end_v, end_addr, 0);
            let header = new_block(builder, state);
            let body = new_block(builder, state);
            let step = new_block(builder, state);
            let exit = new_block(builder, state);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, header);
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let end_cur = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), end_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_cur);
            builder.ins().brif(cond, body, &[], exit, &[]);
            state.terminated = true;
            switch_block(builder, state, body);
            state.loops.push(LoopCtx {
                break_block: exit,
                continue_block: step,
            });
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let off = builder.ins().imul(idx_v, esize);
            let eaddr = builder.ins().iadd(arr_addr, off);
            state.push_scope();
            bind_pat_at(builder, module, shared, state, &f.pat, &elem, eaddr)?;
            let _ = lower_block(builder, module, shared, state, &f.body, None)?;
            state.pop_scope();
            state.loops.pop();
            if !state.terminated {
                builder.ins().jump(step, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, step);
            let cur = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let next = builder.ins().iadd_imm_s(cur, 1);
            builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, exit);
            return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
        }
    }
    let syn::Expr::Range(range) = &*f.expr else {
        return Err(format!(
            "unsupported for-loop iterator: {}",
            quote::quote!(#f.expr)
        ));
    };
    let from_expr = range
        .start
        .as_ref()
        .ok_or_else(|| "for range needs a start".to_string())?;
    let to_expr = range
        .end
        .as_ref()
        .ok_or_else(|| "for range needs an end".to_string())?;
    let start_val = lower_expr(builder, module, shared, state, from_expr, None)?;
    let idx_ty = if start_val.ty.is_int() {
        start_val.ty.clone()
    } else {
        Ty::Int(IntTy::usize())
    };
    let end_val = lower_expr(builder, module, shared, state, to_expr, Some(&idx_ty))?;
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    store_value_state(builder, module, shared, state, &start_val, idx_addr)?;
    store_value_state(builder, module, shared, state, &end_val, end_addr)?;
    let inclusive = matches!(range.limits, syn::RangeLimits::Closed(_));
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let step = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let idx_v = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), idx_addr, 0);
    let end_v = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), end_addr, 0);
    let it = idx_ty.int().ok_or("for range index must be integer")?;
    let cc = match (it.signed, inclusive) {
        (true, false) => IntCC::SignedLessThan,
        (true, true) => IntCC::SignedLessThanOrEqual,
        (false, false) => IntCC::UnsignedLessThan,
        (false, true) => IntCC::UnsignedLessThanOrEqual,
    };
    let cond = builder.ins().icmp(cc, idx_v, end_v);
    builder.ins().brif(cond, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: step,
    });
    state.push_scope();
    bind_pat_at(builder, module, shared, state, &f.pat, &idx_ty, idx_addr)?;
    let _ = lower_block(builder, module, shared, state, &f.body, None)?;
    state.pop_scope();
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(step, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, step);
    let cur = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), idx_addr, 0);
    let next = builder.ins().iadd_imm_s(cur, 1);
    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, exit);
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_break(
    builder: &mut FunctionBuilder,
    state: &mut State,
    b: &syn::ExprBreak,
) -> Result<Val, String> {
    if b.expr.is_some() {
        return Err("break with value is not supported".to_string());
    }
    let ctx = *state
        .loops
        .last()
        .ok_or_else(|| "break outside loop".to_string())?;
    builder.ins().jump(ctx.break_block, &[]);
    state.terminated = true;
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_continue(
    builder: &mut FunctionBuilder,
    state: &mut State,
    _c: &syn::ExprContinue,
) -> Result<Val, String> {
    let ctx = *state
        .loops
        .last()
        .ok_or_else(|| "continue outside loop".to_string())?;
    builder.ins().jump(ctx.continue_block, &[]);
    state.terminated = true;
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_if(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    i: &syn::ExprIf,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if let syn::Expr::Let(let_expr) = &*i.cond {
        let pat = &let_expr.pat;
        let expr = &let_expr.expr;
        let then_block = &i.then_branch;
        let else_expr: syn::Expr = match &i.else_branch {
            Some((_, e)) => (**e).clone(),
            None => syn::parse_quote!({}),
        };
        let m: syn::ExprMatch = syn::parse_quote! {
            match #expr {
                #pat => #then_block,
                _ => #else_expr,
            }
        };
        return lower_match(builder, module, shared, state, &m, expected);
    }
    let cond = lower_expr(builder, module, shared, state, &i.cond, Some(&Ty::Bool))?;
    let cv = load_scalar(builder, &cond)?;
    let mut result_ty = expected.cloned().filter(|t| !t.is_unit());
    let mut result_addr: Option<Value> = None;
    let then_block = new_block(builder, state);
    let else_block = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder
        .ins()
        .brif(cv, then_block, &[], else_block, &[]);
    switch_block(builder, state, then_block);
    let then_val = lower_block(
        builder,
        module,
        shared,
        state,
        &i.then_branch,
        result_ty.as_ref(),
    )?;
    if result_ty.is_none() && i.else_branch.is_some() && !then_val.ty.is_unit() {
        result_ty = Some(then_val.ty.clone());
    }
    if let Some(t) = &result_ty {
        result_addr = Some(alloc_local(builder, state, t, shared.model)?);
    }
    if !state.terminated {
        if let (Some(addr), Some(_)) = (&result_addr, &result_ty) {
            store_value_state(builder, module, shared, state, &then_val, *addr)?;
        }
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, else_block);
    if let Some((_, else_branch)) = &i.else_branch {
        let else_val = lower_expr(
            builder,
            module,
            shared,
            state,
            else_branch,
            result_ty.as_ref(),
        )?;
        if !state.terminated {
            if let (Some(addr), Some(_)) = (&result_addr, &result_ty) {
                store_value_state(builder, module, shared, state, &else_val, *addr)?;
            }
            builder.ins().jump(merge_block, &[]);
            state.terminated = true;
        }
    } else {
        if result_ty.is_some() {
            return Err("if expression without else must have unit type".to_string());
        }
        if !state.terminated {
            builder.ins().jump(merge_block, &[]);
            state.terminated = true;
        }
    }
    switch_block(builder, state, merge_block);
    match (result_ty, result_addr) {
        (Some(t), Some(addr)) => load_from_addr(builder, &t, addr),
        _ => Ok(Val { ty: Ty::Unit, kind: ValKind::Unit }),
    }
}

fn lower_match(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMatch,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let scrut = lower_expr(builder, module, shared, state, &m.expr, None)?;
    let scrut_ty = scrut.ty.clone();
    let scrut_addr = match &scrut.kind {
        ValKind::Addr(a) => *a,
        ValKind::Scalar(_) => {
            let tmp = alloc_local(builder, state, &scrut_ty, shared.model)?;
            store_scalar(builder, &scrut, tmp)?;
            tmp
        }
        ValKind::EnumConst { .. } => {
            let tmp = alloc_local(builder, state, &scrut_ty, shared.model)?;
            store_value_state(builder, module, shared, state, &scrut, tmp)?;
            tmp
        }
        ValKind::Unit => alloc_local(builder, state, &scrut_ty, shared.model)?,
    };
    let mut result_ty = expected.cloned().filter(|t| !t.is_unit());
    let mut result_addr: Option<Value> = None;
    let merge_block = new_block(builder, state);
    let arms = &m.arms;
    for (ai, arm) in arms.iter().enumerate() {
        let is_last = ai + 1 == arms.len();
        // Determine whether this arm is a wildcard/binding (always matches)
        // and, if not, the condition under which it matches.
        let mut bind_ident: Option<String> = None;
        let mut cond: Option<Value> = None;
        match &arm.pat {
            syn::Pat::Wild(_) => {}
            syn::Pat::Ident(pi) => {
                let ident = pi.ident.to_string();
                if scrut_ty.is_option() && ident == "None" {
                    let fname = option_helper(shared, &scrut_ty, "is_some")?;
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[scrut_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    cond = Some(builder.ins().icmp(IntCC::Equal, res[0], zero));
                } else if scrut_ty.is_enum() {
                    let ename = match &scrut_ty {
                        Ty::Enum(n) | Ty::EnumInst(n, _) => n.clone(),
                        _ => unreachable!(),
                    };
                    if shared
                        .model
                        .enums
                        .get(&ename)
                        .map(|ed| ed.variants.iter().any(|v| v == &ident))
                        .unwrap_or(false)
                    {
                        let ekey = scrut_ty.key();
                        let key = format!("ty.{ekey}.v.{ident}.tag");
                        let tag = load_layout(builder, shared, state, &key)?;
                        let actual = enum_tag_with_state(
                            builder,
                            module,
                            shared,
                            state,
                            &ekey,
                            &Val {
                                ty: scrut_ty.clone(),
                                kind: ValKind::Addr(scrut_addr),
                            },
                        )?;
                        cond = Some(builder.ins().icmp(IntCC::Equal, actual, tag));
                    } else {
                        bind_ident = Some(ident);
                    }
                } else {
                    bind_ident = Some(ident);
                }
            }
            syn::Pat::Path(p) => {
                let vname = p
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if scrut_ty.is_option() && vname == "None" {
                    let fname = option_helper(shared, &scrut_ty, "is_some")?;
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[scrut_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    cond = Some(builder.ins().icmp(IntCC::Equal, res[0], zero));
                } else if scrut_ty.is_enum() {
                    let ekey = scrut_ty.key();
                    let key = format!("ty.{ekey}.v.{vname}.tag");
                    let tag = load_layout(builder, shared, state, &key)?;
                    let actual = enum_tag_with_state(
                        builder,
                        module,
                        shared,
                        state,
                        &ekey,
                        &Val {
                            ty: scrut_ty.clone(),
                            kind: ValKind::Addr(scrut_addr),
                        },
                    )?;
                    cond = Some(builder.ins().icmp(IntCC::Equal, actual, tag));
                } else {
                    return Err(format!("unsupported match pattern path `{vname}`"));
                }
            }
            syn::Pat::TupleStruct(ts) => {
                let vname = ts
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if scrut_ty.is_option() && vname == "Some" {
                    let fname = option_helper(shared, &scrut_ty, "is_some")?;
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[scrut_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    cond = Some(builder.ins().icmp(IntCC::NotEqual, res[0], zero));
                } else if scrut_ty.is_enum() {
                    let ekey = scrut_ty.key();
                    let key = format!("ty.{ekey}.v.{vname}.tag");
                    let tag = load_layout(builder, shared, state, &key)?;
                    let actual = enum_tag_with_state(
                        builder,
                        module,
                        shared,
                        state,
                        &ekey,
                        &Val {
                            ty: scrut_ty.clone(),
                            kind: ValKind::Addr(scrut_addr),
                        },
                    )?;
                    cond = Some(builder.ins().icmp(IntCC::Equal, actual, tag));
                } else {
                    return Err(format!("unsupported tuple-struct pattern `{vname}`"));
                }
            }
            syn::Pat::Lit(pl) => {
                if !scrut_ty.is_scalar() {
                    return Err(format!(
                        "literal match pattern on non-scalar {}",
                        scrut_ty.key()
                    ));
                }
                let lit_val = lower_lit(builder, pl, Some(&scrut_ty))?;
                let lv = load_scalar(builder, &lit_val)?;
                let sv = builder
                    .ins()
                    .load(cl_type(&scrut_ty)?, MemFlagsData::trusted(), scrut_addr, 0);
                cond = Some(builder.ins().icmp(IntCC::Equal, sv, lv));
            }
            syn::Pat::Or(po) => {
                if !scrut_ty.is_scalar() {
                    return Err(format!(
                        "or-pattern on non-scalar {}",
                        scrut_ty.key()
                    ));
                }
                let sv = builder
                    .ins()
                    .load(cl_type(&scrut_ty)?, MemFlagsData::trusted(), scrut_addr, 0);
                let mut acc: Option<Value> = None;
                let mut always = false;
                for case in &po.cases {
                    let c = match case {
                        syn::Pat::Wild(_) => {
                            always = true;
                            break;
                        }
                        syn::Pat::Lit(pl) => {
                            let lit_val = lower_lit(builder, pl, Some(&scrut_ty))?;
                            let lv = load_scalar(builder, &lit_val)?;
                            builder.ins().icmp(IntCC::Equal, sv, lv)
                        }
                        syn::Pat::Path(pp) => {
                            let vname = pp
                                .path
                                .segments
                                .last()
                                .map(|s| s.ident.to_string())
                                .unwrap_or_default();
                            if scrut_ty.is_enum() {
                                let ekey = scrut_ty.key();
                                let key = format!("ty.{ekey}.v.{vname}.tag");
                                let tag = load_layout(builder, shared, state, &key)?;
                                let actual = enum_tag_with_state(
                                    builder,
                                    module,
                                    shared,
                                    state,
                                    &ekey,
                                    &Val {
                                        ty: scrut_ty.clone(),
                                        kind: ValKind::Addr(scrut_addr),
                                    },
                                )?;
                                builder.ins().icmp(IntCC::Equal, actual, tag)
                            } else {
                                return Err(format!(
                                    "unsupported or-pattern path `{vname}`"
                                ));
                            }
                        }
                        _ => return Err("unsupported or-pattern".to_string()),
                    };
                    acc = Some(match acc {
                        Some(a) => builder.ins().bor(a, c),
                        None => c,
                    });
                }
                if !always {
                    cond = acc;
                }
            }
            _ => return Err("unsupported match pattern".to_string()),
        };

        let body_block = new_block(builder, state);
        if let Some(c) = cond {
            let next_block = if is_last {
                None
            } else {
                Some(new_block(builder, state))
            };
            if let Some(nb) = next_block {
                builder.ins().brif(c, body_block, &[], nb, &[]);
                switch_block(builder, state, body_block);
                // lower arm body below; then switch to nb
                lower_match_arm(
                    builder,
                    module,
                    shared,
                    state,
                    arm,
                    &scrut_ty,
                    scrut_addr,
                    &mut result_ty,
                    &mut result_addr,
                    merge_block,
                )?;
                switch_block(builder, state, nb);
            } else {
                let fail_block = new_block(builder, state);
                builder.ins().brif(c, body_block, &[], fail_block, &[]);
                switch_block(builder, state, fail_block);
                let fc = builder.ins().iconst(types::I32, FAULT_NON_EXHAUSTIVE as i64);
                builder.ins().return_(&[fc]);
                state.terminated = true;
                switch_block(builder, state, body_block);
                lower_match_arm(
                    builder,
                    module,
                    shared,
                    state,
                    arm,
                    &scrut_ty,
                    scrut_addr,
                    &mut result_ty,
                    &mut result_addr,
                    merge_block,
                )?;
                break;
            }
        } else {
            // Wildcard or binding arm: always matches.
            builder.ins().jump(body_block, &[]);
            state.terminated = true;
            switch_block(builder, state, body_block);
            state.push_scope();
            if let Some(name) = bind_ident {
                state.bind(
                    name,
                    Local {
                        ty: scrut_ty.clone(),
                        addr: scrut_addr,
                    },
                );
            }
            let body_val = lower_expr(
                builder,
                module,
                shared,
                state,
                &arm.body,
                result_ty.as_ref(),
            )?;
            if result_ty.is_none() && !body_val.ty.is_unit() {
                result_ty = Some(body_val.ty.clone());
            }
            if let Some(t) = &result_ty {
                if result_addr.is_none() {
                    result_addr = Some(alloc_local(builder, state, t, shared.model)?);
                }
                if !state.terminated {
                    store_value_state(
                        builder,
                        module,
                        shared,
                        state,
                        &body_val,
                        result_addr.unwrap(),
                    )?;
                }
            }
            state.pop_scope();
            if !state.terminated {
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
            }
            break;
        }
    }
    switch_block(builder, state, merge_block);
    match (result_ty, result_addr) {
        (Some(t), Some(addr)) => load_from_addr(builder, &t, addr),
        _ => Ok(Val { ty: Ty::Unit, kind: ValKind::Unit }),
    }
}

fn bind_pat_at(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    pat: &syn::Pat,
    ty: &Ty,
    addr: Value,
) -> Result<(), String> {
    match pat {
        syn::Pat::Ident(pi) => {
            state.bind(pi.ident.to_string(), Local { ty: ty.clone(), addr });
            Ok(())
        }
        syn::Pat::Wild(_) => Ok(()),
        syn::Pat::Reference(pr) => bind_pat_at(builder, module, shared, state, &pr.pat, ty, addr),
        syn::Pat::Tuple(tp) => {
            let elems = ty
                .tuple_elems()
                .ok_or_else(|| "tuple pattern on non-tuple".to_string())?
                .to_vec();
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            for (i, ep) in tp.elems.iter().enumerate() {
                let ety = elems.get(i).cloned().unwrap_or(Ty::Unknown);
                let eaddr = builder.ins().iadd(addr, offsets[i]);
                bind_pat_at(builder, module, shared, state, ep, &ety, eaddr)?;
            }
            Ok(())
        }
        syn::Pat::TupleStruct(ts) if ty.is_option() => {
            if let Some(ep) = ts.elems.first() {
                if let Some(elem) = ty.option_elem() {
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let fname = option_helper(shared, &ty, "payload")?;
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[addr, tmp],
                    )?;
                    bind_pat_at(builder, module, shared, state, ep, elem, tmp)?;
                }
            }
            Ok(())
        }
        _ => Err("unsupported nested pattern".to_string()),
    }
}

fn lower_match_arm(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    arm: &syn::Arm,
    scrut_ty: &Ty,
    scrut_addr: Value,
    result_ty: &mut Option<Ty>,
    result_addr: &mut Option<Value>,
    merge_block: Block,
) -> Result<(), String> {
    state.push_scope();
    match &arm.pat {
        syn::Pat::Ident(pi) => {
            state.bind(
                pi.ident.to_string(),
                Local {
                    ty: scrut_ty.clone(),
                    addr: scrut_addr,
                },
            );
        }
        syn::Pat::TupleStruct(ts) => {
            if scrut_ty.is_option() {
                if let Some(ep) = ts.elems.first() {
                    if let Some(elem) = scrut_ty.option_elem() {
                        let tmp = alloc_local(builder, state, elem, shared.model)?;
                        let fname = option_helper(shared, &scrut_ty, "payload")?;
                        let _ = call_extern(
                            builder,
                            module,
                            shared,
                            &fname,
                            &[types::I64, types::I64],
                            &[],
                            &[scrut_addr, tmp],
                        )?;
                        bind_pat_at(builder, module, shared, state, ep, elem, tmp)?;
                    }
                }
            } else if scrut_ty.is_enum() {
                let vname = ts
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                let ekey = scrut_ty.key();
                let (ename, args) = match scrut_ty {
                    Ty::Enum(n) => (n.clone(), Vec::new()),
                    Ty::EnumInst(n, ts) => (n.clone(), ts.clone()),
                    _ => unreachable!(),
                };
                let ed = shared.model.enums.get(&ename).cloned();
                let raw_fields = ed
                    .as_ref()
                    .and_then(|e| e.variant_fields.get(&vname).cloned())
                    .unwrap_or_default();
                let mut map = HashMap::new();
                if let Some(e) = &ed {
                    for (tp, arg) in e.type_params.iter().zip(args.iter()) {
                        map.insert(tp.clone(), arg.clone());
                    }
                }
                let fields: Vec<Ty> = raw_fields
                    .iter()
                    .map(|t| subst_ty_simple(t, &map))
                    .collect();
                let key = format!("{ekey}_{vname}");
                shared
                    .enum_fields
                    .insert(key.clone(), (scrut_ty.clone(), vname.clone(), fields.clone()));
                for (i, ep) in ts.elems.iter().enumerate() {
                    if !matches!(ep, syn::Pat::Wild(_)) {
                        let fname = format!("__cl_enum_{ekey}_field_{vname}_{i}");
                        let res = call_extern(
                            builder,
                            module,
                            shared,
                            &fname,
                            &[types::I64],
                            &[types::I64],
                            &[scrut_addr],
                        )?;
                        let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                        bind_pat_at(builder, module, shared, state, ep, &fty, res[0])?;
                    }
                }
            }
        }
        _ => {}
    }
    let body_val = lower_expr(
        builder,
        module,
        shared,
        state,
        &arm.body,
        result_ty.as_ref(),
    )?;
    if result_ty.is_none() && !body_val.ty.is_unit() {
        *result_ty = Some(body_val.ty.clone());
    }
    if let Some(t) = result_ty.as_ref() {
        if result_addr.is_none() {
            *result_addr = Some(alloc_local(builder, state, t, shared.model)?);
        }
        if !state.terminated {
            store_value_state(
                builder,
                module,
                shared,
                state,
                &body_val,
                result_addr.unwrap(),
            )?;
        }
    }
    state.pop_scope();
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    Ok(())
}

const CACHE_VERSION: &str = "1";

fn fnv1a(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn context_hash(model: &Model) -> u64 {
    use std::fmt::Write as _;
    let mut s = String::new();
    for (name, sd) in &model.structs {
        let _ = write!(s, "S{}|{}|{}|{}|{}|{}|", name, sd.is_component, sd.rust_name, sd.rust_path, sd.is_generic, sd.type_params.join(","));
        for f in &sd.fields {
            let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
        }
        let _ = write!(s, "|{}|", sd.const_params.join(","));
    }
    for (name, ed) in &model.enums {
        let _ = write!(s, "E{}|{}|{}|{}|", name, ed.rust_path, ed.is_generic, ed.type_params.join(","));
        for v in &ed.variants {
            let _ = write!(s, "{};", v);
        }
        for (v, ts) in &ed.variant_fields {
            let _ = write!(s, "{}:", v);
            for t in ts {
                let _ = write!(s, "{},", t.key());
            }
        }
    }
    for (name, c) in &model.consts {
        let _ = write!(s, "C{}:{}:{};", name, c.ty.key(), c.value);
    }
    for (name, c) in &model.components {
        let _ = write!(s, "K{}|{}|{}|{}|{}|{}|", name, c.module_path.join("::"), c.rust_path, c.rust_name, c.synth, c.is_generic);
        for f in &c.fields {
            let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
        }
        let _ = write!(s, "|{}|{}|", c.type_params.join(","), c.const_params.join(","));
        for (n, t) in &c.const_param_types {
            let _ = write!(s, "{}:{},", n, t.key());
        }
        for (n, t, v) in &c.const_args {
            let _ = write!(s, "{}:{}={},", n, t.key(), v);
        }
        for (n, t) in &c.type_args {
            let _ = write!(s, "{}:{},", n, t.key());
        }
    }
    for inst in &model.instantiations {
        let _ = write!(s, "I{}|{}|{}|", inst.comp_name, inst.mangled, inst.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","));
        for (n, t, v) in &inst.const_args {
            let _ = write!(s, "{}:{}={},", n, t.key(), v);
        }
    }
    for (name, h) in &model.helper_fns {
        let _ = write!(s, "H{}|{:?}|{}|{}|{}|{:?}|", name, h.module, h.is_generic, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), h.generic_order);
        for (n, t) in &h.const_param_types {
            let _ = write!(s, "{}:{},", n, t.key());
        }
    }
    for (name, hs) in &model.helper_overloads {
        let _ = write!(s, "O{}|", name);
        for h in hs {
            let _ = write!(s, "{:?}:{}:{}:{}|", h.module, h.is_generic, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
        }
    }
    for ((c, m), pm) in &model.plain_methods {
        let _ = write!(s, "P{}::{}|{:?}|{}|{}|", c, m, pm.self_kind, pm.ret.key(), pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
    }
    let mut aliases: Vec<_> = model.type_aliases.iter().collect();
    aliases.sort();
    for (k, v) in aliases {
        let _ = write!(s, "A{}={};", k, v);
    }
    for (k, g) in &model.generic_structs {
        let _ = write!(s, "G{}|{}|{:?}|", k, g.is_enum, g.params);
    }
    fnv1a(&s)
}

fn action_cache_key(comp: &ComponentDef, action: &ActionDef, ctx: u64) -> String {
    use std::fmt::Write as _;
    let mut s = String::new();
    let _ = write!(s, "{}|{}|{}|{}|{:?}|{:?}|{}|", CACHE_VERSION, ctx, comp.name, action.name, action.kind, action.self_kind, action.ret.key());
    for (n, t) in &action.args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    let body = &action.body;
    let _ = write!(s, "|{}", quote::quote!(#body).to_string());
    format!("{:016x}", fnv1a(&s))
}

fn safe_name(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect()
}

fn bump_counters(next_assert: &mut i32, next_oob: &mut i32, faults: &[(i32, String)]) {
    for (code, _) in faults {
        if *code >= 4000 {
            *next_assert = (*next_assert).max(*code + 1);
        } else if *code >= 2000 && *code < 3000 {
            *next_oob = (*next_oob).max(*code + 1);
        }
    }
}

fn merge_output(global: &mut CodegenOutput, part: CodegenOutput) {
    global.faults.extend(part.faults);
    global.bits_widths.extend(part.bits_widths);
    global.bits_slices.extend(part.bits_slices);
    global.bits_exts.extend(part.bits_exts);
    global.bits_concat.extend(part.bits_concat);
    global.struct_binops.extend(part.struct_binops);
    global.enum_makes.extend(part.enum_makes);
    global.enum_fields.extend(part.enum_fields);
    for h in part.helper_instances {
        if !global.helper_instances.iter().any(|x| x.wrapper_name == h.wrapper_name) {
            global.helper_instances.push(h);
        }
    }
    global.compiled_helpers.extend(part.compiled_helpers);
    global.std_shims.extend(part.std_shims);
    global.option_helpers.extend(part.option_helpers);
    global.fallback_plain_methods.extend(part.fallback_plain_methods);
    global.fallback_actions.extend(part.fallback_actions);
}

fn request_std_shim(shared: &mut Shared, kind: &str, ty: &Ty) {
    shared.std_shims.insert(format!("{kind}:{}", ty.key()));
}

fn option_helper(shared: &mut Shared, opt_ty: &Ty, op: &str) -> Result<String, String> {
    let Ty::Option(elem) = opt_ty else {
        return Err(format!("expected Option type, got {}", opt_ty.key()));
    };
    let key = opt_ty.key();
    shared.option_helpers.entry(key.clone()).or_insert((**elem).clone());
    Ok(format!("__cl_opt_{op}_{key}"))
}

fn compile_one_action(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    comp: &ComponentDef,
    action: &ActionDef,
    fctx: &mut FunctionBuilderContext,
    next_assert: i32,
    next_oob: i32,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: HashMap::new(),
        faults: Vec::new(),
        next_assert_code: next_assert,
        oob_codes: HashMap::new(),
        next_oob_code: next_oob,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeSet::new(),
        option_helpers: BTreeMap::new(),
        closure_counter: 0,
    };
    compile_action(&mut module, &mut shared, comp, action, fctx)
        .map_err(|e| format!("{}:{}: {}.{}: {e}", action.line, action.col, comp.name, action.name))?;
    let product = module.finish();
    let bytes = product.emit().map_err(|e| format!("emit object: {e}"))?;
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
    };
    Ok((bytes, out))
}

pub fn helper_wrapper_name(h: &HelperDef) -> String {
    let module_prefix = match &h.module {
        Some(m) => format!("{}_", m.trim_start_matches("crate::").replace("::", "_")),
        None => String::new(),
    };
    format!("__cl_helper_{module_prefix}{}_{}", h.name, h.args.len())
}

pub fn pure_fn_name(wrapper_name: &str) -> String {
    wrapper_name.replacen("__cl_helper_", "__cl_pure_", 1)
}

fn helper_cache_key(
    ctx: u64,
    h: &HelperDef,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_args: &[(String, Ty)],
    const_args: &[(String, Ty, i128)],
) -> String {
    use std::fmt::Write as _;
    let mut s = format!("{}|{}|{}|{:?}|{}|{}|", CACHE_VERSION, ctx, h.name, h.module, h.line, h.col);
    for (n, t) in concrete_args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    let _ = write!(s, "|{}|", concrete_ret.key());
    for (n, t) in type_args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    for (n, t, v) in const_args {
        let _ = write!(s, "{}:{}={},", n, t.key(), v);
    }
    if let Some(body) = &h.body {
        let _ = write!(s, "|{}", quote::quote!(#body));
    }
    format!("{:016x}", fnv1a(&s))
}

fn find_helper_def<'a>(model: &'a Model, inst: &HelperInstance) -> Option<&'a HelperDef> {
    if let Some(v) = model.helper_overloads.get(&inst.name) {
        if let Some(h) = v
            .iter()
            .find(|h| h.module == inst.module && h.args.len() == inst.args.len())
        {
            return Some(h);
        }
        if let Some(h) = v.iter().find(|h| h.args.len() == inst.args.len()) {
            return Some(h);
        }
    }
    model.helper_fns.get(&inst.name)
}

fn compile_helper_fn(
    module: &mut ObjectModule,
    shared: &mut Shared,
    helper: &HelperDef,
    fname: &str,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_subst: HashMap<String, Ty>,
    const_values: HashMap<String, i128>,
    const_types: HashMap<String, Ty>,
    fctx: &mut FunctionBuilderContext,
) -> Result<(), String> {
    let mut params: Vec<Type> = Vec::new();
    for _ in concrete_args {
        params.push(types::I64);
    }
    params.push(types::I64);
    params.push(types::I64);
    let sig = sysv_sig(&params, &[types::I32]);
    let fid = module
        .declare_function(fname, Linkage::Export, &sig)
        .map_err(|e| format!("declare {fname}: {e}"))?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut builder = FunctionBuilder::new(&mut ctx.func, fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let entry_params = builder.block_params(entry).to_vec();
    let mut arg_ptrs = Vec::new();
    for i in 0..concrete_args.len() {
        arg_ptrs.push(entry_params[i]);
    }
    let out_ptr = entry_params[concrete_args.len()];
    let desc = entry_params[concrete_args.len() + 1];
    let stack_slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        STACK_SIZE as u32,
        4,
    ));
    let max_locals = STACK_SIZE / LOCAL_STRIDE;
    let mut local_addrs = Vec::with_capacity(max_locals);
    for i in 0..max_locals {
        local_addrs.push(
            builder
                .ins()
                .stack_addr(types::I64, stack_slot, (i * LOCAL_STRIDE) as i32),
        );
    }
    let zero_self = builder.ins().iconst(types::I64, 0);
    let mut helper_module: Vec<String> = helper
        .module
        .as_deref()
        .unwrap_or("")
        .trim_start_matches("crate::")
        .trim_end_matches("::pure")
        .split("::")
        .filter(|x| !x.is_empty())
        .map(|x| x.to_string())
        .collect();
    if helper_module.len() == 1 && helper_module[0] == "pure" {
        helper_module.clear();
    }
    let impl_type = helper
        .module
        .as_deref()
        .and_then(|m| m.strip_prefix("impl::"))
        .map(|s| s.to_string());
    let mut state = State {
        comp_name: String::new(),
        module_path: helper_module,
        action_name: helper.name.clone(),
        self_ptr: zero_self,
        out_ptr,
        desc,
        ret_ty: concrete_ret.clone(),
        local_addrs,
        next_local_idx: 0,
        scopes: vec![HashMap::new()],
        blocks: vec![entry],
        terminated: false,
        const_values,
        const_types,
        type_subst,
        impl_type,
        drain_iters: vec![HashMap::new()],
        loops: Vec::new(),
        temp_guards: Vec::new(),
        scope_guards: vec![Vec::new()],
    };
    if let Some(m) = shared.model.module_maps.get(&state.module_path) {
        crate::types::set_name_map(m.clone());
    } else {
        crate::types::set_name_map(HashMap::new());
    }
    for ((aname, aty), aptr) in concrete_args.iter().zip(arg_ptrs.iter()) {
        if matches!(aty, Ty::Ref(_) | Ty::RefMut(_))
            && !matches!(aty, Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Slice(_)))
        {
            let slot = alloc_local(&mut builder, &mut state, aty, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), *aptr, slot, 0);
            state.bind(aname.clone(), Local { ty: aty.clone(), addr: slot });
        } else {
            state.bind(aname.clone(), Local { ty: aty.clone(), addr: *aptr });
        }
    }
    let body = helper.body.as_ref().ok_or("helper has no body")?;
    let body_val = lower_block(&mut builder, module, shared, &mut state, body, Some(concrete_ret))?;
    if !state.terminated {
        if !concrete_ret.is_unit() {
            store_value_state(&mut builder, module, shared, &mut state, &body_val, out_ptr)?;
        }
        let zero = builder.ins().iconst(types::I32, 0);
        builder.ins().return_(&[zero]);
        state.terminated = true;
    }
    for b in &state.blocks {
        builder.seal_block(*b);
    }
    builder.finalize(module.target_config());
    if std::env::var_os("RATCHET_FRONTEND_TB_TRACE").is_some() {
        eprintln!("finalized {fname}: entry={:?} blocks={} insts={}", ctx.func.layout.entry_block(), ctx.func.layout.blocks().count(), ctx.func.dfg.num_insts());
    }
    if let Err(e) = module.define_function(fid, &mut ctx) {
        return Err(format!("define {fname}: {e:?}\n--- IR ---\n{}", ctx.func));
    }
    Ok(())
}

fn compile_one_helper(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    helper: &HelperDef,
    fname: &str,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_subst: HashMap<String, Ty>,
    const_values: HashMap<String, i128>,
    const_types: HashMap<String, Ty>,
    next_assert: i32,
    next_oob: i32,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let mut fctx = FunctionBuilderContext::new();
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: HashMap::new(),
        faults: Vec::new(),
        next_assert_code: next_assert,
        oob_codes: HashMap::new(),
        next_oob_code: next_oob,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeSet::new(),
        option_helpers: BTreeMap::new(),
        closure_counter: 0,
    };
    compile_helper_fn(
        &mut module,
        &mut shared,
        helper,
        fname,
        concrete_args,
        concrete_ret,
        type_subst,
        const_values,
        const_types,
        &mut fctx,
    )
    .map_err(|e| format!("{}:{}: helper {}: {e}", helper.line, helper.col, helper.name))?;
    let product = module.finish();
    let bytes = product.emit().map_err(|e| format!("emit object: {e}"))?;
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
    };
    Ok((bytes, out))
}

fn compile_one_plain_method(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    pm: &PlainMethodDef,
    fctx: &mut FunctionBuilderContext,
    next_assert: i32,
    next_oob: i32,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let comp = if let Some(c) = model.components.get(&pm.comp) {
        let mut c = c.clone();
        c.actions.clear();
        c
    } else {
        let sd = model
            .structs
            .get(&pm.comp)
            .ok_or_else(|| format!("plain method {}::{}: unknown struct", pm.comp, pm.name))?;
        ComponentDef {
            name: sd.name.clone(),
            module_path: Vec::new(),
            rust_path: sd.rust_path.clone(),
            fields: sd
                .fields
                .iter()
                .map(|f| FieldDef {
                    name: f.name.clone(),
                    ty: f.ty.clone(),
                    class: FieldClass::Plain,
                    probe_expr: None,
                    probe_target: None,
                })
                .collect(),
            actions: Vec::new(),
            synth: false,
            rust_name: sd.rust_name.clone(),
            is_generic: false,
            generics: sd.generics.clone(),
            type_params: Vec::new(),
            const_params: Vec::new(),
            const_param_types: Vec::new(),
            const_args: Vec::new(),
            type_args: Vec::new(),
        }
    };
    let action = ActionDef {
        name: pm.name.clone(),
        kind: ActionKind::Callee,
        self_kind: pm.self_kind,
        args: pm.args.clone(),
        ret: pm.ret.clone(),
        body: pm.body.clone(),
        vis: pm.vis.clone(),
        sig: pm.sig.clone(),
        line: pm.line,
        col: pm.col,
    };
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: HashMap::new(),
        faults: Vec::new(),
        next_assert_code: next_assert,
        oob_codes: HashMap::new(),
        next_oob_code: next_oob,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeSet::new(),
        option_helpers: BTreeMap::new(),
        closure_counter: 0,
    };
    let fname = format!("__cl_method_{}_{}", pm.comp, pm.name);
    let mut local_fctx = FunctionBuilderContext::new();
    let _ = fctx;
    compile_action_named(&mut module, &mut shared, &comp, &action, &mut local_fctx, &fname, true)
        .map_err(|e| format!("{}:{}: {}::{}: {e}", pm.line, pm.col, pm.comp, pm.name))?;
    let product = module.finish();
    let bytes = product.emit().map_err(|e| format!("emit object: {e}"))?;
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
    };
    Ok((bytes, out))
}

pub fn emit_object(
    model: &Model,
    layouts: &LayoutPlan,
    out_dir: &Path,
) -> Result<CodegenOutput, String> {
    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", "none")
        .map_err(|e| format!("cranelift settings: {e}"))?;
    flag_builder
        .enable("is_pic")
        .map_err(|e| format!("cranelift is_pic: {e}"))?;
    let isa_builder = cranelift_native::builder().map_err(|e| format!("native isa: {e}"))?;
    let isa = isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| format!("isa finish: {e}"))?;

    let cache_dir = out_dir.join(".ratchet-cache");
    std::fs::create_dir_all(&cache_dir).map_err(|e| format!("mkdir cache: {e}"))?;
    let ctx = context_hash(model);
    let mut global = CodegenOutput {
        faults: Vec::new(),
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        compiled_helpers: BTreeMap::new(),
        std_shims: BTreeSet::new(),
        option_helpers: BTreeMap::new(),
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
    };
    let mut next_assert = 4000;
    let mut next_oob = 2000;
    let mut fctx = FunctionBuilderContext::new();
    let mut expected_objects: HashSet<String> = HashSet::new();

    let skip_component_actions = std::env::var_os("RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS").is_some();
    for comp in model.components.values() {
        if comp.is_generic || skip_component_actions {
            continue;
        }
        for action in &comp.actions {
            if std::env::var_os("RATCHET_FRONTEND_TB_TRACE").is_some() {
                eprintln!("action compile: {}::{}", comp.name, action.name);
            }
            let key = action_cache_key(comp, action, ctx);
            let obj_cache = cache_dir.join(format!("{key}.o"));
            let meta_cache = cache_dir.join(format!("{key}.json"));
            let (bytes, part) = if obj_cache.exists() && meta_cache.exists() {
                let bytes = std::fs::read(&obj_cache)
                    .map_err(|e| format!("read cache {}: {e}", obj_cache.display()))?;
                let meta = std::fs::read_to_string(&meta_cache)
                    .map_err(|e| format!("read cache meta {}: {e}", meta_cache.display()))?;
                let part: CodegenOutput = serde_json::from_str(&meta)
                    .map_err(|e| format!("parse cache meta {}: {e}", meta_cache.display()))?;
                (bytes, part)
            } else {
                    let (bytes, part) = match compile_one_action(
                    &isa,
                    model,
                    layouts,
                    comp,
                    action,
                    &mut fctx,
                    next_assert,
                    next_oob,
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        if std::env::var_os("RATCHET_FRONTEND_TB_WARN").is_some() {
                            eprintln!("action fallback: {}::{}: {e}", comp.name, action.name);
                        }
                        global
                            .fallback_actions
                            .insert(format!("{}::{}", comp.name, action.name));
                        fctx = FunctionBuilderContext::new();
                        continue;
                    }
                };
                std::fs::write(&obj_cache, &bytes)
                    .map_err(|e| format!("write cache {}: {e}", obj_cache.display()))?;
                let meta = serde_json::to_string(&part)
                    .map_err(|e| format!("serialize cache meta: {e}"))?;
                std::fs::write(&meta_cache, meta)
                    .map_err(|e| format!("write cache meta {}: {e}", meta_cache.display()))?;
                (bytes, part)
            };
            bump_counters(&mut next_assert, &mut next_oob, &part.faults);
            merge_output(&mut global, part);
            let fname = format!("model_{}_{}.o", safe_name(&comp.name), safe_name(&action.name));
            expected_objects.insert(fname.clone());
            let out_path = out_dir.join(fname);
            let unchanged = std::fs::read(&out_path).map(|old| old == bytes).unwrap_or(false);
            if !unchanged {
                std::fs::write(&out_path, &bytes)
                    .map_err(|e| format!("write object: {e}"))?;
            }
        }
    }
    for ((cname, mname), pm) in &model.plain_methods {
        if let Some(comp) = model.components.get(cname) {
            if comp.is_generic {
                continue;
            }
        }
        if std::env::var_os("RATCHET_FRONTEND_TB_TRACE").is_some() {
            eprintln!("tb compile: {cname}::{mname}");
        }
        let compiled = compile_one_plain_method(
            &isa,
            model,
            layouts,
            pm,
            &mut fctx,
            next_assert,
            next_oob,
        );
        let (bytes, part) = match compiled {
            Ok(v) => v,
            Err(e) => {
                if std::env::var_os("RATCHET_FRONTEND_TB_WARN").is_some() {
                    eprintln!("tb fallback: {cname}::{mname}: {e}");
                }
                global.fallback_plain_methods.insert(format!("{cname}::{mname}"));
                fctx = FunctionBuilderContext::new();
                continue;
            }
        };
        bump_counters(&mut next_assert, &mut next_oob, &part.faults);
        merge_output(&mut global, part);
        let fname = format!("model_method_{}_{}.o", safe_name(cname), safe_name(mname));
        expected_objects.insert(fname.clone());
        let out_path = out_dir.join(fname);
        let unchanged = std::fs::read(&out_path).map(|old| old == bytes).unwrap_or(false);
        if !unchanged {
            std::fs::write(&out_path, &bytes)
                .map_err(|e| format!("write object: {e}"))?;
        }
    }

    let skip_helpers = std::env::var_os("RATCHET_FRONTEND_SKIP_HELPERS").is_some();
    let mut all_helpers: Vec<&HelperDef> = Vec::new();
    for v in model.helper_overloads.values() {
        for h in v {
            all_helpers.push(h);
        }
    }
    if all_helpers.is_empty() {
        for h in model.helper_fns.values() {
            all_helpers.push(h);
        }
    }
    for h in all_helpers {
        if skip_helpers {
            break;
        }
        if !h.is_pure || h.is_generic || h.body.is_none() {
            continue;
        }
        if h.args.iter().any(|(_, t)| matches!(t, Ty::Str | Ty::Unknown))
            || matches!(h.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Str | Ty::Unknown)
        {
            continue;
        }
        let wrapper = helper_wrapper_name(h);
        if let Ok(filter) = std::env::var("RATCHET_FRONTEND_HELPER_FILTER") {
            if !filter.is_empty() && !filter.split(',').any(|f| wrapper.contains(f)) {
                continue;
            }
        }
        if global.compiled_helpers.contains_key(&wrapper) {
            continue;
        }
        let fname = pure_fn_name(&wrapper);
        let key = helper_cache_key(ctx, h, &h.args, &h.ret, &[], &[]);
        let obj_cache = cache_dir.join(format!("{key}.o"));
        let meta_cache = cache_dir.join(format!("{key}.json"));
        let (bytes, part) = if obj_cache.exists() && meta_cache.exists() {
            let bytes = std::fs::read(&obj_cache)
                .map_err(|e| format!("read cache {}: {e}", obj_cache.display()))?;
            let meta = std::fs::read_to_string(&meta_cache)
                .map_err(|e| format!("read cache meta {}: {e}", meta_cache.display()))?;
            let part: CodegenOutput = serde_json::from_str(&meta)
                .map_err(|e| format!("parse cache meta {}: {e}", meta_cache.display()))?;
            (bytes, part)
        } else {
            let (bytes, part) = match compile_one_helper(
                &isa,
                model,
                layouts,
                h,
                &fname,
                &h.args,
                &h.ret,
                HashMap::new(),
                HashMap::new(),
                HashMap::new(),
                next_assert,
                next_oob,
            ) {
                Ok(v) => v,
                Err(e) => {
                    if std::env::var_os("RATCHET_FRONTEND_DEBUG").is_some() {
                        eprintln!("helper fallback: {e}");
                    }
                    fctx = FunctionBuilderContext::new();
                    continue;
                }
            };
            std::fs::write(&obj_cache, &bytes)
                .map_err(|e| format!("write cache {}: {e}", obj_cache.display()))?;
            let meta = serde_json::to_string(&part)
                .map_err(|e| format!("serialize cache meta: {e}"))?;
            std::fs::write(&meta_cache, meta)
                .map_err(|e| format!("write cache meta {}: {e}", meta_cache.display()))?;
            (bytes, part)
        };
        bump_counters(&mut next_assert, &mut next_oob, &part.faults);
        merge_output(&mut global, part);
        global.compiled_helpers.insert(wrapper.clone(), h.args.len());
        let obj_name = format!("model_helper_{}.o", safe_name(&wrapper));
        expected_objects.insert(obj_name.clone());
        let out_path = out_dir.join(obj_name);
        let unchanged = std::fs::read(&out_path).map(|old| old == bytes).unwrap_or(false);
        if !unchanged {
            std::fs::write(&out_path, &bytes).map_err(|e| format!("write object: {e}"))?;
        }
    }
    let mut inst_idx = 0usize;
    while !skip_helpers && inst_idx < global.helper_instances.len() {
        let inst = global.helper_instances[inst_idx].clone();
        inst_idx += 1;
        if let Ok(filter) = std::env::var("RATCHET_FRONTEND_HELPER_FILTER") {
            if !filter.is_empty() && !filter.split(',').any(|f| inst.wrapper_name.contains(f)) {
                continue;
            }
        }
        if global.compiled_helpers.contains_key(&inst.wrapper_name) {
            continue;
        }
        let Some(h) = find_helper_def(model, &inst) else {
            continue;
        };
        if !h.is_pure || h.body.is_none() {
            continue;
        }
        if inst.args.iter().any(|(_, t)| matches!(t, Ty::Str | Ty::Unknown))
            || matches!(inst.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Str | Ty::Unknown)
        {
            continue;
        }
        let fname = pure_fn_name(&inst.wrapper_name);
        let type_subst: HashMap<String, Ty> = inst.type_args.iter().cloned().collect();
        let const_values: HashMap<String, i128> =
            inst.const_args.iter().map(|(n, _, v)| (n.clone(), *v)).collect();
        let const_types: HashMap<String, Ty> = inst
            .const_args
            .iter()
            .map(|(n, t, _)| (n.clone(), t.clone()))
            .collect();
        let key = helper_cache_key(ctx, h, &inst.args, &inst.ret, &inst.type_args, &inst.const_args);
        let obj_cache = cache_dir.join(format!("{key}.o"));
        let meta_cache = cache_dir.join(format!("{key}.json"));
        let (bytes, part) = if obj_cache.exists() && meta_cache.exists() {
            let bytes = std::fs::read(&obj_cache)
                .map_err(|e| format!("read cache {}: {e}", obj_cache.display()))?;
            let meta = std::fs::read_to_string(&meta_cache)
                .map_err(|e| format!("read cache meta {}: {e}", meta_cache.display()))?;
            let part: CodegenOutput = serde_json::from_str(&meta)
                .map_err(|e| format!("parse cache meta {}: {e}", meta_cache.display()))?;
            (bytes, part)
        } else {
            let (bytes, part) = match compile_one_helper(
                &isa,
                model,
                layouts,
                h,
                &fname,
                &inst.args,
                &inst.ret,
                type_subst,
                const_values,
                const_types,
                next_assert,
                next_oob,
            ) {
                Ok(v) => v,
                Err(e) => {
                    if std::env::var_os("RATCHET_FRONTEND_DEBUG").is_some() {
                        eprintln!("helper instance fallback: {e}");
                    }
                    fctx = FunctionBuilderContext::new();
                    continue;
                }
            };
            std::fs::write(&obj_cache, &bytes)
                .map_err(|e| format!("write cache {}: {e}", obj_cache.display()))?;
            let meta = serde_json::to_string(&part)
                .map_err(|e| format!("serialize cache meta: {e}"))?;
            std::fs::write(&meta_cache, meta)
                .map_err(|e| format!("write cache meta {}: {e}", meta_cache.display()))?;
            (bytes, part)
        };
        bump_counters(&mut next_assert, &mut next_oob, &part.faults);
        merge_output(&mut global, part);
        global
            .compiled_helpers
            .insert(inst.wrapper_name.clone(), inst.args.len());
        let obj_name = format!("model_helper_{}.o", safe_name(&inst.wrapper_name));
        expected_objects.insert(obj_name.clone());
        let out_path = out_dir.join(obj_name);
        let unchanged = std::fs::read(&out_path).map(|old| old == bytes).unwrap_or(false);
        if !unchanged {
            std::fs::write(&out_path, &bytes).map_err(|e| format!("write object: {e}"))?;
        }
    }
    if let Ok(rd) = std::fs::read_dir(out_dir) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.starts_with("model_") && name.ends_with(".o") && !expected_objects.contains(&name) {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    Ok(global)
}

fn compile_action(
    module: &mut ObjectModule,
    shared: &mut Shared,
    comp: &ComponentDef,
    action: &ActionDef,
    fctx: &mut FunctionBuilderContext,
) -> Result<(), String> {
    let fname = format!("__cl_{}_{}", comp.name, action.name);
    compile_action_named(module, shared, comp, action, fctx, &fname, false)
}

fn compile_action_named(
    module: &mut ObjectModule,
    shared: &mut Shared,
    comp: &ComponentDef,
    action: &ActionDef,
    fctx: &mut FunctionBuilderContext,
    fname: &str,
    plain_abi: bool,
) -> Result<(), String> {
    let fname = fname.to_string();
    let has_out = !plain_abi || !action.ret.is_unit();
    let mut params: Vec<Type> = Vec::new();
    params.push(types::I64); // self_ptr
    for _ in &action.args {
        params.push(types::I64); // arg pointers
    }
    if has_out {
        params.push(types::I64); // out_ptr
    }
    params.push(types::I64); // desc
    let sig = sysv_sig(&params, &[types::I32]);
    let fid = module
        .declare_function(&fname, Linkage::Export, &sig)
        .map_err(|e| format!("declare {fname}: {e}"))?;

    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut builder = FunctionBuilder::new(&mut ctx.func, fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let entry_params = builder.block_params(entry).to_vec();
    let self_ptr = entry_params[0];
    let mut arg_ptrs = Vec::new();
    for i in 0..action.args.len() {
        arg_ptrs.push(entry_params[1 + i]);
    }
    let mut next_param = 1 + action.args.len();
    let out_ptr = if has_out {
        let v = entry_params[next_param];
        next_param += 1;
        v
    } else {
        builder.ins().iconst(types::I64, 0)
    };
    let desc = entry_params[next_param];
    let stack_slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        STACK_SIZE as u32,
        4,
    ));
    let max_locals = STACK_SIZE / LOCAL_STRIDE;
    let mut local_addrs = Vec::with_capacity(max_locals);
    for i in 0..max_locals {
        local_addrs.push(
            builder
                .ins()
                .stack_addr(types::I64, stack_slot, (i * LOCAL_STRIDE) as i32),
        );
    }
    let mut const_values: HashMap<String, i128> = HashMap::new();
    let mut const_types: HashMap<String, Ty> = HashMap::new();
    for (name, ty, value) in &comp.const_args {
        const_values.insert(name.clone(), *value);
        const_types.insert(name.clone(), ty.clone());
    }
    let mut state = State {
        comp_name: comp.name.clone(),
        module_path: comp.module_path.clone(),
        action_name: action.name.clone(),
        self_ptr,
        out_ptr,
        desc,
        ret_ty: action.ret.clone(),
        local_addrs,
        next_local_idx: 0,
        scopes: vec![HashMap::new()],
        blocks: vec![entry],
        terminated: false,
        const_values,
        const_types,
        type_subst: comp.type_args.iter().cloned().collect(),
        impl_type: None,
        drain_iters: vec![HashMap::new()],
        loops: Vec::new(),
        temp_guards: Vec::new(),
        scope_guards: vec![Vec::new()],
    };
    if let Some(m) = shared.model.module_maps.get(&state.module_path) {
        crate::types::set_name_map(m.clone());
    } else {
        crate::types::set_name_map(HashMap::new());
    }
    state.bind(
        "self".to_string(),
        Local {
            ty: Ty::Struct(comp.name.clone()),
            addr: self_ptr,
        },
    );
    for ((aname, aty), aptr) in action.args.iter().zip(arg_ptrs.iter()) {
        state.bind(
            aname.clone(),
            Local {
                ty: aty.clone(),
                addr: *aptr,
            },
        );
    }

    let body_val = lower_block(
        &mut builder,
        module,
        shared,
        &mut state,
        &action.body,
        Some(&action.ret),
    )?;
    if !state.terminated {
        if !action.ret.is_unit() {
            store_value_state(
                &mut builder,
                module,
                shared,
                &mut state,
                &body_val,
                out_ptr,
            )?;
        }
        let zero = builder.ins().iconst(types::I32, 0);
        builder.ins().return_(&[zero]);
        state.terminated = true;
    }
    if std::env::var_os("RATCHET_FRONTEND_TB_TRACE").is_some() {
        let body = &action.body;
        eprintln!("pre-finalize {fname}: blocks={} terminated={} body={}", state.blocks.len(), state.terminated, quote::quote!(#body));
    }
    for b in &state.blocks {
        builder.seal_block(*b);
    }
    builder.finalize(module.target_config());
    if std::env::var_os("RATCHET_FRONTEND_TB_TRACE").is_some() {
        eprintln!("finalized {fname}: entry={:?} blocks={} insts={}", ctx.func.layout.entry_block(), ctx.func.layout.blocks().count(), ctx.func.dfg.num_insts());
    }
    if let Err(e) = module.define_function(fid, &mut ctx) {
        return Err(format!("define {fname}: {e:?}\n--- IR ---\n{}", ctx.func));
    }
    Ok(())
}
