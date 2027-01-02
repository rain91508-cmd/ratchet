//! C ABI facade for frontend-compiled Ratchet code.
//!
//! The runtime stays rustc-compiled. Frontend-emitted objects call these
//! `extern "C"` entry points instead of depending on Rust generic glue.
//! The first slice covers `Sim` lifecycle, type-erased component
//! registration, `CompHandle` borrows, raw `Caller` binding/calls,
//! `PendingBatch` storage, and `Bits<512>` operations.

#![allow(clippy::missing_safety_doc)]

use ratchet::{
    ActionKind, CallForm, CallSite, Caller, ClActions, ClComponent, CompHandle, Elem, FieldClass,
    FieldInfo, FieldTrace, Registrar, Shape, Sim, SlotRef, Summary, SynthClass, Target, Vis,
};
use std::cell::{Ref, RefCell, RefMut};
use std::ffi::c_void;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;
use std::ptr;
use std::rc::Rc;
use std::slice;
use std::str;

pub const RATCHET_ABI_VERSION: u32 = 1;

#[allow(dead_code)]
const FIELD_STATE: u32 = 0;
const FIELD_PENDING: u32 = 1;
const FIELD_NEXT: u32 = 2;
const FIELD_CALLER: u32 = 3;
const FIELD_PLAIN: u32 = 4;
const FIELD_PROBE: u32 = 5;
const FIELD_LATENCY: u32 = 6;
const FIELD_GHOST: u32 = 7;

#[allow(dead_code)]
const VIS_NONE: u32 = 0;
const VIS_BYPASS: u32 = 1;
const VIS_PIPE: u32 = 2;

#[allow(dead_code)]
const SHAPE_SINGLE: u32 = 0;
const SHAPE_ARRAY: u32 = 1;
const SHAPE_VEC: u32 = 2;

#[allow(dead_code)]
const SYNTH_NONE: u32 = 0;
const SYNTH_SYNTH: u32 = 1;
const SYNTH_BLACKBOX: u32 = 2;

#[allow(dead_code)]
const ACTION_ONCE: u32 = 0;
const ACTION_COMMIT: u32 = 1;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetStrDesc {
    pub ptr: *const u8,
    pub len: usize,
}

unsafe impl Sync for RatchetStrDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetTraceFieldDesc {
    pub name: *const u8,
    pub name_len: usize,
    pub class: u32,
}

unsafe impl Sync for RatchetTraceFieldDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetSlotRefDesc {
    pub field: *const u8,
    pub field_len: usize,
    pub elem_kind: u32,
    pub elem_index: usize,
}

unsafe impl Sync for RatchetSlotRefDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetCallSiteDesc {
    pub caller_field: *const u8,
    pub caller_field_len: usize,
    pub elem_kind: u32,
    pub elem_index: usize,
    pub form: u32,
}

unsafe impl Sync for RatchetCallSiteDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetSummaryDesc {
    pub valid_tests: *const RatchetSlotRefDesc,
    pub valid_tests_len: usize,
    pub peeks: *const RatchetSlotRefDesc,
    pub peeks_len: usize,
    pub consumed_tests: *const RatchetSlotRefDesc,
    pub consumed_tests_len: usize,
    pub control_tests: *const RatchetSlotRefDesc,
    pub control_tests_len: usize,
    pub batch_pushes: *const RatchetSlotRefDesc,
    pub batch_pushes_len: usize,
    pub set_writes: *const RatchetSlotRefDesc,
    pub set_writes_len: usize,
    pub consume_writes: *const RatchetSlotRefDesc,
    pub consume_writes_len: usize,
    pub payload_writes: *const RatchetSlotRefDesc,
    pub payload_writes_len: usize,
    pub takes: *const RatchetSlotRefDesc,
    pub takes_len: usize,
    pub gets: *const RatchetSlotRefDesc,
    pub gets_len: usize,
    pub field_reads: *const RatchetStrDesc,
    pub field_reads_len: usize,
    pub const_reads: *const RatchetStrDesc,
    pub const_reads_len: usize,
    pub field_writes: *const RatchetStrDesc,
    pub field_writes_len: usize,
    pub helper_mut: *const RatchetStrDesc,
    pub helper_mut_len: usize,
    pub helper_mut_fields: *const RatchetSlotRefDesc,
    pub helper_mut_fields_len: usize,
    pub helper_writes: *const RatchetSlotRefDesc,
    pub helper_writes_len: usize,
    pub helper_ref: *const RatchetStrDesc,
    pub helper_ref_len: usize,
    pub calls: *const RatchetCallSiteDesc,
    pub calls_len: usize,
    pub consume_before_set: *const RatchetSlotRefDesc,
    pub consume_before_set_len: usize,
}

unsafe impl Sync for RatchetSummaryDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetFieldDesc {
    pub name: *const u8,
    pub name_len: usize,
    pub class: u32,
    pub vis: u32,
    pub shape_kind: u32,
    pub shape_len: usize,
    pub batch: u8,
    pub handle: u8,
}

unsafe impl Sync for RatchetFieldDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetMethodDesc {
    pub name: *const u8,
    pub name_len: usize,
    pub has_index: u8,
    pub index: usize,
    pub vis: u32,
    pub summary: *const RatchetSummaryDesc,
    pub guard: *const RatchetSummaryDesc,
    pub family: u8,
    pub rdy_fn: Option<extern "C" fn(*mut u8) -> bool>,
    pub call_fn: Option<extern "C" fn(*mut u8, *const u8, *mut u8)>,
}

unsafe impl Sync for RatchetMethodDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetActionDesc {
    pub name: *const u8,
    pub name_len: usize,
    pub kind: u32,
    pub summary: *const RatchetSummaryDesc,
    pub exec: Option<extern "C" fn(*mut u8)>,
}

unsafe impl Sync for RatchetActionDesc {}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RatchetComponentDesc {
    pub name: *const u8,
    pub name_len: usize,
    pub size: usize,
    pub align: usize,
    pub synth: u32,
    pub fields: *const RatchetFieldDesc,
    pub field_count: usize,
    pub trace_fields: *const RatchetTraceFieldDesc,
    pub trace_field_count: usize,
    pub methods: *const RatchetMethodDesc,
    pub method_count: usize,
    pub actions: *const RatchetActionDesc,
    pub action_count: usize,
    pub reset: Option<extern "C" fn(*mut u8)>,
    pub auto_commit: Option<extern "C" fn(*mut u8)>,
    pub clear: Option<extern "C" fn(*mut u8)>,
    pub drop: Option<extern "C" fn(*mut u8)>,
}

// Descriptors are immutable static metadata emitted by the frontend.
unsafe impl Sync for RatchetComponentDesc {}

unsafe fn str_from_raw(ptr: *const u8, len: usize) -> &'static str {
    if ptr.is_null() || len == 0 {
        ""
    } else {
        str::from_utf8_unchecked(slice::from_raw_parts(ptr, len))
    }
}

fn field_class(v: u32) -> FieldClass {
    match v {
        FIELD_STATE => FieldClass::State,
        FIELD_PENDING => FieldClass::Pending,
        FIELD_NEXT => FieldClass::Next,
        FIELD_CALLER => FieldClass::Caller,
        FIELD_PLAIN => FieldClass::Plain,
        FIELD_PROBE => FieldClass::Probe,
        FIELD_LATENCY => FieldClass::Latency,
        FIELD_GHOST => FieldClass::Ghost,
        _ => FieldClass::Plain,
    }
}

fn vis(v: u32) -> Option<Vis> {
    match v {
        VIS_BYPASS => Some(Vis::Bypass),
        VIS_PIPE => Some(Vis::Pipe),
        _ => None,
    }
}

fn shape(kind: u32, len: usize) -> Shape {
    match kind {
        SHAPE_ARRAY => Shape::Array(len),
        SHAPE_VEC => Shape::Vec(len),
        _ => Shape::Single,
    }
}

fn synth(v: u32) -> SynthClass {
    match v {
        SYNTH_SYNTH => SynthClass::Synth,
        SYNTH_BLACKBOX => SynthClass::Blackbox,
        _ => SynthClass::None,
    }
}

fn action_kind(v: u32) -> ActionKind {
    match v {
        ACTION_COMMIT => ActionKind::Commit,
        _ => ActionKind::Once,
    }
}

fn elem(kind: u32, index: usize) -> Elem {
    match kind {
        1 => Elem::Index(index),
        2 => Elem::Family,
        _ => Elem::Whole,
    }
}

fn call_form(v: u32) -> CallForm {
    match v {
        1 => CallForm::TryCall,
        2 => CallForm::Rdy,
        3 => CallForm::RespValid,
        4 => CallForm::Resp,
        _ => CallForm::Call,
    }
}

unsafe fn slot_refs(ptr: *const RatchetSlotRefDesc, len: usize) -> Vec<SlotRef> {
    if ptr.is_null() || len == 0 {
        return Vec::new();
    }
    slice::from_raw_parts(ptr, len)
        .iter()
        .map(|r| SlotRef::new(str_from_raw(r.field, r.field_len), elem(r.elem_kind, r.elem_index)))
        .collect()
}

unsafe fn strings(ptr: *const RatchetStrDesc, len: usize) -> Vec<String> {
    if ptr.is_null() || len == 0 {
        return Vec::new();
    }
    slice::from_raw_parts(ptr, len)
        .iter()
        .map(|s| str_from_raw(s.ptr, s.len).to_string())
        .collect()
}

unsafe fn summary_from_desc(ptr: *const RatchetSummaryDesc) -> Summary {
    let Some(d) = ptr.as_ref() else { return Summary::new() };
    let calls = if d.calls.is_null() || d.calls_len == 0 {
        Vec::new()
    } else {
        slice::from_raw_parts(d.calls, d.calls_len)
            .iter()
            .map(|c| CallSite {
                caller_field: str_from_raw(c.caller_field, c.caller_field_len).to_string(),
                elem: elem(c.elem_kind, c.elem_index),
                form: call_form(c.form),
            })
            .collect()
    };
    Summary {
        valid_tests: slot_refs(d.valid_tests, d.valid_tests_len),
        peeks: slot_refs(d.peeks, d.peeks_len),
        consumed_tests: slot_refs(d.consumed_tests, d.consumed_tests_len),
        control_tests: slot_refs(d.control_tests, d.control_tests_len),
        batch_pushes: slot_refs(d.batch_pushes, d.batch_pushes_len),
        set_writes: slot_refs(d.set_writes, d.set_writes_len),
        consume_writes: slot_refs(d.consume_writes, d.consume_writes_len),
        payload_writes: slot_refs(d.payload_writes, d.payload_writes_len),
        takes: slot_refs(d.takes, d.takes_len),
        gets: slot_refs(d.gets, d.gets_len),
        field_reads: strings(d.field_reads, d.field_reads_len),
        const_reads: strings(d.const_reads, d.const_reads_len),
        field_writes: strings(d.field_writes, d.field_writes_len),
        helper_mut: strings(d.helper_mut, d.helper_mut_len),
        helper_mut_fields: slot_refs(d.helper_mut_fields, d.helper_mut_fields_len),
        helper_writes: slot_refs(d.helper_writes, d.helper_writes_len),
        helper_ref: strings(d.helper_ref, d.helper_ref_len),
        calls,
        consume_before_set: slot_refs(d.consume_before_set, d.consume_before_set_len),
    }
}

/// Runtime-owned, type-erased component instance. The descriptor owns the
/// instance pointer and its optional drop hook; the frontend only passes
/// the descriptor and the instance address.
pub struct DynComponent {
    desc: RatchetComponentDesc,
    instance: *mut u8,
    owned: bool,
}

impl DynComponent {
    pub fn new(desc: RatchetComponentDesc, instance: *mut u8, owned: bool) -> Self {
        DynComponent { desc, instance, owned }
    }

    pub fn instance_ptr(&self) -> *mut u8 {
        self.instance
    }
}

impl Drop for DynComponent {
    fn drop(&mut self) {
        if self.owned {
            if let Some(drop) = self.desc.drop {
                drop(self.instance);
            }
        }
    }
}

fn hook_closure(
    rc: &Rc<RefCell<DynComponent>>,
    hook: Option<extern "C" fn(*mut u8)>,
) -> Rc<dyn Fn()> {
    let rc = rc.clone();
    Rc::new(move || {
        if let Some(hook) = hook {
            let comp = rc.borrow();
            hook(comp.instance_ptr());
        }
    })
}

impl ClComponent for DynComponent {
    fn cl_register(rc: Rc<RefCell<Self>>, reg: &mut Registrar) -> usize {
        let desc = rc.borrow().desc;
        let mut fields = Vec::with_capacity(desc.field_count);
        if !desc.fields.is_null() {
            let raw = unsafe { slice::from_raw_parts(desc.fields, desc.field_count) };
            for f in raw {
                fields.push(FieldInfo {
                    name: unsafe { str_from_raw(f.name, f.name_len) }.to_string(),
                    class: field_class(f.class),
                    vis: vis(f.vis),
                    shape: shape(f.shape_kind, f.shape_len),
                    paired_state: None,
                    batch: f.batch != 0,
                    embedded: Vec::new(),
                    handle: f.handle != 0,
                    layout: None,
                    probe_layer: None,
                    probe_target: None,
                    probe_state: false,
                    loc: None,
                });
            }
        }
        let mut trace_fields = Vec::with_capacity(desc.trace_field_count);
        if !desc.trace_fields.is_null() {
            let raw = unsafe { slice::from_raw_parts(desc.trace_fields, desc.trace_field_count) };
            for t in raw {
                trace_fields.push(FieldTrace {
                    name: unsafe { str_from_raw(t.name, t.name_len) }.to_string(),
                    class: field_class(t.class),
                    describe: Rc::new(|_, _| {}),
                    sample: Rc::new(|_| {}),
                });
            }
        }
        let reset = hook_closure(&rc, desc.reset);
        let auto_commit = hook_closure(&rc, desc.auto_commit);
        let clear = hook_closure(&rc, desc.clear);
        reg.comp(
            unsafe { str_from_raw(desc.name, desc.name_len) },
            None,
            synth(desc.synth),
            fields,
            trace_fields,
            reset,
            auto_commit,
            clear,
        )
    }
}

impl ClActions for DynComponent {
    fn cl_register_actions(rc: Rc<RefCell<Self>>, reg: &mut Registrar, comp: usize) {
        let desc = rc.borrow().desc;
        if !desc.methods.is_null() {
            let raw = unsafe { slice::from_raw_parts(desc.methods, desc.method_count) };
            for m in raw {
                reg.method(
                    comp,
                    unsafe { str_from_raw(m.name, m.name_len) },
                    None,
                    unsafe { summary_from_desc(m.summary) },
                    unsafe { summary_from_desc(m.guard) },
                    vis(m.vis),
                    m.family != 0,
                    Vec::new(),
                    Vec::new(),
                );
            }
        }
        if !desc.actions.is_null() {
            let raw = unsafe { slice::from_raw_parts(desc.actions, desc.action_count) };
            for a in raw {
                let rc2 = rc.clone();
                let exec = a.exec;
                reg.action(
                    comp,
                    unsafe { str_from_raw(a.name, a.name_len) },
                    None,
                    action_kind(a.kind),
                    unsafe { summary_from_desc(a.summary) },
                    Vec::new(),
                    Vec::new(),
                    Rc::new(move || {
                        if let Some(exec) = exec {
                            let comp = rc2.borrow();
                            exec(comp.instance_ptr());
                        }
                    }),
                );
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn ratchet_abi_version() -> u32 {
    RATCHET_ABI_VERSION
}

#[no_mangle]
pub extern "C" fn ratchet_abi_sizeof_comp_handle() -> usize {
    std::mem::size_of::<CompHandle<DynComponent>>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_alignof_comp_handle() -> usize {
    std::mem::align_of::<CompHandle<DynComponent>>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_sizeof_caller() -> usize {
    std::mem::size_of::<Caller<(), ()>>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_alignof_caller() -> usize {
    std::mem::align_of::<Caller<(), ()>>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_sizeof_bits512() -> usize {
    std::mem::size_of::<ratchet::Bits<512>>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_alignof_bits512() -> usize {
    std::mem::align_of::<ratchet::Bits<512>>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_sizeof_sim() -> usize {
    std::mem::size_of::<Sim>()
}

#[no_mangle]
pub extern "C" fn ratchet_abi_alignof_sim() -> usize {
    std::mem::align_of::<Sim>()
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_new() -> *mut Sim {
    Box::into_raw(Box::new(Sim::new()))
}

/// Write an unbound caller handle (16/8 `{inner, epoch}`,
/// batch 6 transitional form) into `out`. Every
/// `Caller<A, R>` / `LatencyCaller<A, R>` /
/// `ContractCaller<M>` has this layout and `CallerInner`
/// size is independent of `A`/`R` (all fields are
/// `Rc`/`Option`/`Vec`), so one type-erased constructor
/// serves every caller type until the arena binding
/// table replaces `CallerInner` (batch 5c/6).
#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_unbound_into(out: *mut u8) {
    if !out.is_null() {
        ptr::write(out as *mut Caller<(), ()>, Caller::unbound());
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_new_into(out: *mut u8) {
    if !out.is_null() {
        ptr::write(out as *mut Sim, Sim::new());
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_free(sim: *mut Sim) {
    if !sim.is_null() {
        drop(Box::from_raw(sim));
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_set_sched_seed(sim: *mut Sim, seed: u64) {
    if let Some(sim) = sim.as_mut() {
        sim.set_sched_seed(seed);
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_add_named(
    sim: *mut Sim,
    name: *const u8,
    name_len: usize,
    desc: *const RatchetComponentDesc,
    instance: *mut u8,
) -> *mut CompHandle<DynComponent> {
    let Some(sim) = sim.as_mut() else { return ptr::null_mut() };
    let Some(desc) = desc.as_ref() else { return ptr::null_mut() };
    let name = str_from_raw(name, name_len);
    let comp = DynComponent::new(*desc, instance, true);
    Box::into_raw(Box::new(sim.add_named(name, comp)))
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_add_named_into(
    sim: *mut Sim,
    name: *const u8,
    name_len: usize,
    desc: *const RatchetComponentDesc,
    instance: *mut u8,
    out_handle: *mut u8,
) -> i32 {
    if sim.is_null() || desc.is_null() || out_handle.is_null() {
        return -1;
    }
    let sim = &mut *sim;
    let desc = *desc;
    let name = str_from_raw(name, name_len);
    let comp = DynComponent::new(desc, instance, true);
    let handle = sim.add_named(name, comp);
    ptr::write(out_handle as *mut CompHandle<DynComponent>, handle);
    0
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_elaborate(
    sim: *mut Sim,
    err_ptr: *mut *mut u8,
    err_len: *mut usize,
) -> i32 {
    let Some(sim) = sim.as_mut() else { return -1 };
    match sim.elaborate() {
        Ok(()) => 0,
        Err(e) => {
            let bytes = e.to_string().into_bytes();
            let len = bytes.len();
            let boxed = bytes.into_boxed_slice();
            if !err_len.is_null() {
                *err_len = len;
            }
            if !err_ptr.is_null() {
                *err_ptr = Box::into_raw(boxed) as *mut u8;
            }
            1
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_free_bytes(ptr: *mut u8, len: usize) {
    if !ptr.is_null() {
        drop(Box::from_raw(ptr::slice_from_raw_parts_mut(ptr, len)));
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_tick_with(
    sim: *mut Sim,
    ctx: *mut c_void,
    cb: Option<extern "C" fn(*mut c_void)>,
) -> i32 {
    let Some(sim) = sim.as_mut() else { return -1 };
    match catch_unwind(AssertUnwindSafe(|| {
        sim.tick_with(|| {
            if let Some(cb) = cb {
                cb(ctx);
            }
        });
    })) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_tick_with_ctx(
    sim: *mut Sim,
    ctx: *mut u8,
    cb: Option<extern "C" fn(*mut u8, *mut u8) -> i32>,
) -> i32 {
    let Some(sim) = sim.as_mut() else { return -1 };
    match catch_unwind(AssertUnwindSafe(|| {
        sim.tick_with(|| {
            if let Some(cb) = cb {
                let mut dummy = 0u8;
                let _ = cb(ctx, &mut dummy);
            }
        });
    })) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_tick_reset(sim: *mut Sim) {
    if let Some(sim) = sim.as_mut() {
        sim.tick_reset();
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_trace_fst(
    sim: *mut Sim,
    path: *const u8,
    path_len: usize,
    err_ptr: *mut *mut u8,
    err_len: *mut usize,
) -> i32 {
    let Some(sim) = sim.as_mut() else { return -1 };
    let path = str_from_raw(path, path_len);
    match sim.trace_fst(Path::new(path)) {
        Ok(()) => 0,
        Err(e) => {
            let bytes = e.to_string().into_bytes();
            let len = bytes.len();
            let boxed = bytes.into_boxed_slice();
            if !err_len.is_null() {
                *err_len = len;
            }
            if !err_ptr.is_null() {
                *err_ptr = Box::into_raw(boxed) as *mut u8;
            }
            1
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_trace_finish(
    sim: *mut Sim,
    err_ptr: *mut *mut u8,
    err_len: *mut usize,
) -> i32 {
    let Some(sim) = sim.as_mut() else { return -1 };
    match sim.trace_finish() {
        Ok(()) => 0,
        Err(e) => {
            let bytes = e.to_string().into_bytes();
            let len = bytes.len();
            let boxed = bytes.into_boxed_slice();
            if !err_len.is_null() {
                *err_len = len;
            }
            if !err_ptr.is_null() {
                *err_ptr = Box::into_raw(boxed) as *mut u8;
            }
            1
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_handle_clone_into(
    src: *const CompHandle<DynComponent>,
    dst: *mut u8,
) {
    if src.is_null() || dst.is_null() {
        return;
    }
    let handle = (&*src).clone();
    ptr::write(dst as *mut CompHandle<DynComponent>, handle);
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_handle_drop_in_place(ptr: *mut u8) {
    if !ptr.is_null() {
        ptr::drop_in_place(ptr as *mut CompHandle<DynComponent>);
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_handle_free(handle: *mut CompHandle<DynComponent>) {
    if !handle.is_null() {
        drop(Box::from_raw(handle));
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_handle_id(handle: *const CompHandle<DynComponent>) -> usize {
    if handle.is_null() {
        usize::MAX
    } else {
        (&*handle).id()
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_handle_sim(handle: *const CompHandle<DynComponent>) -> u64 {
    if handle.is_null() {
        0
    } else {
        (&*handle).__cl_sim_token()
    }
}

enum Guard {
    Shared(Ref<'static, DynComponent>),
    Mut(RefMut<'static, DynComponent>),
    Raw(*mut u8),
}

pub struct RatchetGuard {
    inner: Guard,
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_borrow(
    handle: *const CompHandle<DynComponent>,
) -> *mut RatchetGuard {
    if handle.is_null() {
        return ptr::null_mut();
    }
    let r = (&*handle).borrow();
    let r: Ref<'static, DynComponent> = std::mem::transmute(r);
    Box::into_raw(Box::new(RatchetGuard { inner: Guard::Shared(r) }))
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_borrow_mut(
    handle: *const CompHandle<DynComponent>,
) -> *mut RatchetGuard {
    if handle.is_null() {
        return ptr::null_mut();
    }
    let r = (&*handle).borrow_mut();
    let r: RefMut<'static, DynComponent> = std::mem::transmute(r);
    Box::into_raw(Box::new(RatchetGuard { inner: Guard::Mut(r) }))
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_borrow_typed(handle: *const u8) -> *mut RatchetGuard {
    ratchet_comp_borrow_typed_aligned(handle, 8)
}

/// Typed borrow for a component whose alignment is `align`.
///
/// `CompHandle<T>` is 16/8 `{entry, epoch}` (batch 9d);
/// the arena entry value sits at entry_alloc+16
/// (RcInner counters; no RefCell wrapper) and its
/// first raw word is the instance pointer, so the
/// borrow target is `load(load(handle) + 16)`,
/// independent of `align` (kept for ABI compatibility).
#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_borrow_typed_aligned(
    handle: *const u8,
    align: usize,
) -> *mut RatchetGuard {
    let _ = align;
    if handle.is_null() {
        return ptr::null_mut();
    }
    let entry_alloc = *(handle as *const *const u8);
    if entry_alloc.is_null() {
        return ptr::null_mut();
    }
    let data = *(entry_alloc.add(16) as *const *mut u8);
    if data.is_null() {
        return ptr::null_mut();
    }
    Box::into_raw(Box::new(RatchetGuard { inner: Guard::Raw(data) }))
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_borrow_mut_typed(handle: *const u8) -> *mut RatchetGuard {
    ratchet_comp_borrow_typed(handle)
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_comp_borrow_mut_typed_aligned(
    handle: *const u8,
    align: usize,
) -> *mut RatchetGuard {
    ratchet_comp_borrow_typed_aligned(handle, align)
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_guard_ptr(guard: *const RatchetGuard) -> *mut u8 {
    if guard.is_null() {
        return ptr::null_mut();
    }
    match &(*guard).inner {
        Guard::Shared(r) => r.instance_ptr(),
        Guard::Mut(r) => r.instance_ptr(),
        Guard::Raw(p) => *p,
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_guard_free(guard: *mut RatchetGuard) {
    if !guard.is_null() {
        drop(Box::from_raw(guard));
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_unbound(out: *mut u8) {
    if !out.is_null() {
        ptr::write(out as *mut Caller<(), ()>, Caller::<(), ()>::unbound());
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_clone(src: *const u8, dst: *mut u8) {
    if src.is_null() || dst.is_null() {
        return;
    }
    let caller = (&*(src as *const Caller<(), ()>)).clone();
    ptr::write(dst as *mut Caller<(), ()>, caller);
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_drop(ptr: *mut u8) {
    if !ptr.is_null() {
        ptr::drop_in_place(ptr as *mut Caller<(), ()>);
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_rdy(ptr: *const u8) -> bool {
    if ptr.is_null() {
        return false;
    }
    catch_unwind(AssertUnwindSafe(|| {
        (&*(ptr as *const Caller<(), ()>)).rdy()
    }))
    .unwrap_or(false)
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_is_bound(ptr: *const u8) -> bool {
    if ptr.is_null() {
        return false;
    }
    (&*(ptr as *const Caller<(), ()>)).is_bound()
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_call(
    ptr: *const u8,
    args: *const u8,
    ret: *mut u8,
) -> i32 {
    if ptr.is_null() {
        return -1;
    }
    match catch_unwind(AssertUnwindSafe(|| {
        (&*(ptr as *const Caller<(), ()>)).call_raw(args, ret);
    })) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_caller_bind(
    caller: *mut u8,
    handle: *const CompHandle<DynComponent>,
    method: *const RatchetMethodDesc,
) -> i32 {
    if caller.is_null() || handle.is_null() || method.is_null() {
        return -1;
    }
    let method = *method;
    let Some(call_fn) = method.call_fn else { return -2 };
    let Some(rdy_fn) = method.rdy_fn else { return -3 };
    let caller = &mut *(caller as *mut Caller<(), ()>);
    let handle = &*handle;
    let rc = handle.rc();
    let rc_rdy = rc.clone();
    let rc_call = rc;
    let target = Target {
        sim: handle.__cl_sim_token(),
        comp: handle.id(),
        method: str_from_raw(method.name, method.name_len).to_string(),
        index: if method.has_index != 0 { Some(method.index) } else { None },
    };
    let mut inner = caller.inner.borrow_mut();
    if !inner.taps.is_empty() {
        return -4;
    }
    inner.__cl_raw_bind(target.sim, target.comp, target.index);
    inner.raw.instance = handle.__cl_raw_ptr() as u64;
    inner.target = Some(target);
    inner.rdy_fn = Some(Rc::new(move || {
        let comp = rc_rdy.borrow();
        rdy_fn(comp.instance_ptr())
    }));
    inner.raw_call_fn = Some(Rc::new(move |args, ret| {
        let comp = rc_call.borrow();
        call_fn(comp.instance_ptr(), args, ret);
    }));
    inner.call_fn = None;
    inner.declared = None;
    inner.contract = None;
    inner.trace_meta = None;
    inner.trace_orig_call_fn = None;
    0
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_sim_declare_external(
    sim: *mut Sim,
    caller: *const u8,
) -> i32 {
    if sim.is_null() || caller.is_null() {
        return -1;
    }
    let sim = &mut *sim;
    let caller = &*(caller as *const Caller<(), ()>);
    sim.declare_external(caller);
    0
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_pending_batch_len(
    ptr: *const u8,
    len_off: usize,
) -> usize {
    if ptr.is_null() {
        return 0;
    }
    *(ptr.add(len_off) as *const usize)
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_pending_batch_is_empty(
    ptr: *const u8,
    len_off: usize,
) -> bool {
    ratchet_pending_batch_len(ptr, len_off) == 0
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_pending_batch_clear(ptr: *mut u8, len_off: usize) {
    if !ptr.is_null() {
        *(ptr.add(len_off) as *mut usize) = 0;
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_pending_batch_push(
    ptr: *mut u8,
    entries_off: usize,
    len_off: usize,
    written_off: usize,
    elem: *const u8,
    elem_size: usize,
    cap: usize,
) -> i32 {
    if ptr.is_null() || elem.is_null() {
        return -1;
    }
    let len = *(ptr.add(len_off) as *const usize);
    if len >= cap {
        return -2;
    }
    ptr::copy_nonoverlapping(elem, ptr.add(entries_off + len * elem_size), elem_size);
    let new_len = len + 1;
    *(ptr.add(len_off) as *mut usize) = new_len;
    let written = *(ptr.add(written_off) as *const usize);
    if new_len > written {
        *(ptr.add(written_off) as *mut usize) = new_len;
    }
    0
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_pending_batch_drain_begin(
    ptr: *mut u8,
    len_off: usize,
) -> usize {
    if ptr.is_null() {
        return 0;
    }
    let len = *(ptr.add(len_off) as *const usize);
    *(ptr.add(len_off) as *mut usize) = 0;
    len
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_pending_batch_drain_get(
    ptr: *const u8,
    entries_off: usize,
    index: usize,
    elem_size: usize,
    out: *mut u8,
) {
    if ptr.is_null() || out.is_null() {
        return;
    }
    ptr::copy_nonoverlapping(ptr.add(entries_off + index * elem_size), out, elem_size);
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_bits_zero(out: *mut u8) {
    if !out.is_null() {
        ptr::write(out as *mut ratchet::Bits<512>, ratchet::Bits::<512>::ZERO);
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_bits_from_u64(out: *mut u8, v: u64) {
    if !out.is_null() {
        ptr::write(out as *mut ratchet::Bits<512>, ratchet::Bits::<512>::from_u64(v));
    }
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_bits_shl(out: *mut u8, a: *const u8, shift: u32) {
    if out.is_null() || a.is_null() {
        return;
    }
    let a = &*(a as *const ratchet::Bits<512>);
    ptr::write(out as *mut ratchet::Bits<512>, *a << (shift as usize));
}

#[no_mangle]
pub unsafe extern "C" fn ratchet_bits_or(out: *mut u8, a: *const u8, b: *const u8) {
    if out.is_null() || a.is_null() || b.is_null() {
        return;
    }
    let a = &*(a as *const ratchet::Bits<512>);
    let b = &*(b as *const ratchet::Bits<512>);
    ptr::write(out as *mut ratchet::Bits<512>, *a | *b);
}

#[cfg(test)]
mod tests {
    use super::*;
    use ratchet::{PendingBatch, Bits};

    #[repr(C)]
    struct Tiny {
        value: u64,
    }

    #[test]
    fn typed_borrow_aligned_points_at_value() {
        #[repr(align(16))]
        struct Aligned {
            value: u64,
            caller: u64,
        }
        assert_eq!(std::mem::align_of::<Aligned>(), 16);
        let rc = std::rc::Rc::new(std::cell::RefCell::new(Aligned { value: 41, caller: 7 }));
        // Fabricate a CompHandle<T> byte layout (batch
        // 9d): {entry_alloc, epoch}; entry value at
        // alloc+16, instance pointer its first word.
        let mut entry_alloc = [0usize; 8];
        entry_alloc[2] = (*rc).as_ptr() as usize;
        let handle: [usize; 2] = [entry_alloc.as_ptr() as usize, 0];
        unsafe {
            let guard = ratchet_comp_borrow_typed_aligned(handle.as_ptr() as *const u8, 16);
            let p = ratchet_guard_ptr(guard) as *const Aligned;
            assert_eq!(p, (*rc).as_ptr());
            assert_eq!((*p).value, 41);
            assert_eq!((*p).caller, 7);
            ratchet_guard_free(guard);
        }
    }

    extern "C" fn tiny_reset(inst: *mut u8) {
        unsafe { (*(inst as *mut Tiny)).value = 0 };
    }

    extern "C" fn tiny_bump(inst: *mut u8) {
        unsafe { (*(inst as *mut Tiny)).value += 1 };
    }

    extern "C" fn tiny_rdy(_inst: *mut u8) -> bool {
        true
    }

    extern "C" fn tiny_get(inst: *mut u8, _args: *const u8, ret: *mut u8) {
        unsafe { *(ret as *mut u64) = (*(inst as *mut Tiny)).value };
    }

    static FIELDS: [RatchetFieldDesc; 1] = [RatchetFieldDesc {
        name: b"value".as_ptr(),
        name_len: 5,
        class: FIELD_STATE,
        vis: VIS_NONE,
        shape_kind: SHAPE_SINGLE,
        shape_len: 1,
        batch: 0,
        handle: 0,
    }];

    static METHODS: [RatchetMethodDesc; 1] = [RatchetMethodDesc {
        name: b"get".as_ptr(),
        name_len: 3,
        has_index: 0,
        index: 0,
        vis: VIS_NONE,
        summary: ptr::null(),
        guard: ptr::null(),
        family: 0,
        rdy_fn: Some(tiny_rdy),
        call_fn: Some(tiny_get),
    }];

    static ACTIONS: [RatchetActionDesc; 1] = [RatchetActionDesc {
        name: b"bump".as_ptr(),
        name_len: 4,
        kind: ACTION_ONCE,
        summary: ptr::null(),
        exec: Some(tiny_bump),
    }];

    static DESC: RatchetComponentDesc = RatchetComponentDesc {
        name: b"Tiny".as_ptr(),
        name_len: 4,
        size: std::mem::size_of::<Tiny>(),
        align: std::mem::align_of::<Tiny>(),
        synth: SYNTH_NONE,
        fields: FIELDS.as_ptr(),
        field_count: FIELDS.len(),
        trace_fields: ptr::null(),
        trace_field_count: 0,
        methods: METHODS.as_ptr(),
        method_count: METHODS.len(),
        actions: ACTIONS.as_ptr(),
        action_count: ACTIONS.len(),
        reset: Some(tiny_reset),
        auto_commit: None,
        clear: None,
        drop: Some(tiny_drop),
    };

    extern "C" fn tiny_drop(inst: *mut u8) {
        unsafe { drop(Box::from_raw(inst as *mut Tiny)) };
    }

    #[test]
    fn sim_component_handle_and_action() {
        unsafe {
            let sim = ratchet_sim_new();
            ratchet_sim_set_sched_seed(sim, 7);
            let inst = Box::into_raw(Box::new(Tiny { value: 41 })) as *mut u8;
            let handle = ratchet_sim_add_named(
                sim,
                b"tiny".as_ptr(),
                4,
                &DESC,
                inst,
            );
            assert!(!handle.is_null());
            assert_eq!(ratchet_comp_handle_id(handle), 0);

            let mut caller_storage = std::mem::MaybeUninit::<Caller<(), ()>>::uninit();
            let caller = caller_storage.as_mut_ptr() as *mut u8;
            ratchet_caller_unbound(caller);
            assert_eq!(ratchet_caller_bind(caller, handle, &METHODS[0]), 0);
            assert_eq!(ratchet_sim_declare_external(sim, caller), 0);

            let mut err_ptr: *mut u8 = ptr::null_mut();
            let mut err_len = 0usize;
            assert_eq!(ratchet_sim_elaborate(sim, &mut err_ptr, &mut err_len), 0);

            let guard = ratchet_comp_borrow(handle);
            assert!(!guard.is_null());
            let p = ratchet_guard_ptr(guard) as *mut Tiny;
            assert_eq!((*p).value, 41);
            ratchet_guard_free(guard);

            ratchet_sim_tick_with(sim, ptr::null_mut(), None);
            let guard = ratchet_comp_borrow(handle);
            let p = ratchet_guard_ptr(guard) as *mut Tiny;
            assert_eq!((*p).value, 42);
            ratchet_guard_free(guard);

            ratchet_sim_tick_reset(sim);
            let guard = ratchet_comp_borrow(handle);
            let p = ratchet_guard_ptr(guard) as *mut Tiny;
            assert_eq!((*p).value, 0);
            ratchet_guard_free(guard);

            ratchet_caller_drop(caller);
            ratchet_comp_handle_free(handle);
            ratchet_sim_free(sim);
        }
    }

    #[test]
    fn raw_caller_bind_and_call() {
        unsafe {
            let sim = ratchet_sim_new();
            let inst = Box::into_raw(Box::new(Tiny { value: 9 })) as *mut u8;
            let handle = ratchet_sim_add_named(sim, b"tiny".as_ptr(), 4, &DESC, inst);

            let mut caller_storage = std::mem::MaybeUninit::<Caller<(), ()>>::uninit();
            let caller = caller_storage.as_mut_ptr() as *mut u8;
            ratchet_caller_unbound(caller);
            assert!(!ratchet_caller_is_bound(caller));
            assert_eq!(ratchet_caller_bind(caller, handle, &METHODS[0]), 0);
            assert!(ratchet_caller_is_bound(caller));
            assert!(ratchet_caller_rdy(caller));

            let mut ret = 0u64;
            ratchet_caller_call(caller, ptr::null(), &mut ret as *mut u64 as *mut u8);
            assert_eq!(ret, 9);

            assert_eq!(ratchet_sim_declare_external(sim, caller), 0);
            let mut err_ptr: *mut u8 = ptr::null_mut();
            let mut err_len = 0usize;
            assert_eq!(ratchet_sim_elaborate(sim, &mut err_ptr, &mut err_len), 0);

            ratchet_caller_drop(caller);
            ratchet_comp_handle_free(handle);
            ratchet_sim_free(sim);
        }
    }

    #[test]
    fn pending_batch_raw_ops() {
        let mut batch: PendingBatch<u64, 4> = PendingBatch::new();
        let (entries, len, written) = PendingBatch::<u64, 4>::__cl_raw_layout();
        let p = &mut batch as *mut _ as *mut u8;
        unsafe {
            for v in [10u64, 20, 30] {
                assert_eq!(
                    ratchet_pending_batch_push(
                        p,
                        entries,
                        len,
                        written,
                        &v as *const u64 as *const u8,
                        8,
                        4,
                    ),
                    0
                );
            }
            assert_eq!(ratchet_pending_batch_len(p, len), 3);
            let n = ratchet_pending_batch_drain_begin(p, len);
            assert_eq!(n, 3);
            assert_eq!(ratchet_pending_batch_len(p, len), 0);
            let mut out = [0u64; 3];
            for i in 0..3 {
                ratchet_pending_batch_drain_get(
                    p,
                    entries,
                    i,
                    8,
                    &mut out[i] as *mut u64 as *mut u8,
                );
            }
            assert_eq!(out, [10, 20, 30]);
        }
    }

    #[repr(C)]
    struct SlotComp {
        req: ratchet::Pending<u64>,
        applied: u64,
    }

    extern "C" fn slot_rdy(inst: *mut u8) -> bool {
        unsafe { !(*(inst as *mut SlotComp)).req.valid() }
    }

    extern "C" fn slot_send(inst: *mut u8, args: *const u8, _ret: *mut u8) {
        unsafe {
            let v = *(args as *const u64);
            (*(inst as *mut SlotComp)).req.set(v);
        }
    }

    extern "C" fn slot_apply(inst: *mut u8) {
        unsafe {
            let c = &mut *(inst as *mut SlotComp);
            if c.req.valid() {
                c.applied += c.req.consume();
            }
        }
    }

    extern "C" fn slot_clear(inst: *mut u8) {
        unsafe { (*(inst as *mut SlotComp)).req.__cl_clear_consumed() };
    }

    extern "C" fn slot_drop(inst: *mut u8) {
        unsafe { drop(Box::from_raw(inst as *mut SlotComp)) };
    }

    static SLOT_FIELDS: [RatchetFieldDesc; 2] = [
        RatchetFieldDesc {
            name: b"req".as_ptr(),
            name_len: 3,
            class: FIELD_PENDING,
            vis: VIS_NONE,
            shape_kind: SHAPE_SINGLE,
            shape_len: 1,
            batch: 0,
            handle: 0,
        },
        RatchetFieldDesc {
            name: b"applied".as_ptr(),
            name_len: 7,
            class: FIELD_STATE,
            vis: VIS_NONE,
            shape_kind: SHAPE_SINGLE,
            shape_len: 1,
            batch: 0,
            handle: 0,
        },
    ];

    static REQ_SLOT: RatchetSlotRefDesc = RatchetSlotRefDesc {
        field: b"req".as_ptr(),
        field_len: 3,
        elem_kind: 0,
        elem_index: 0,
    };

    const EMPTY_SUMMARY: RatchetSummaryDesc = RatchetSummaryDesc {
        valid_tests: ptr::null(),
        valid_tests_len: 0,
        peeks: ptr::null(),
        peeks_len: 0,
        consumed_tests: ptr::null(),
        consumed_tests_len: 0,
        control_tests: ptr::null(),
        control_tests_len: 0,
        batch_pushes: ptr::null(),
        batch_pushes_len: 0,
        set_writes: ptr::null(),
        set_writes_len: 0,
        consume_writes: ptr::null(),
        consume_writes_len: 0,
        payload_writes: ptr::null(),
        payload_writes_len: 0,
        takes: ptr::null(),
        takes_len: 0,
        gets: ptr::null(),
        gets_len: 0,
        field_reads: ptr::null(),
        field_reads_len: 0,
        const_reads: ptr::null(),
        const_reads_len: 0,
        field_writes: ptr::null(),
        field_writes_len: 0,
        helper_mut: ptr::null(),
        helper_mut_len: 0,
        helper_mut_fields: ptr::null(),
        helper_mut_fields_len: 0,
        helper_writes: ptr::null(),
        helper_writes_len: 0,
        helper_ref: ptr::null(),
        helper_ref_len: 0,
        calls: ptr::null(),
        calls_len: 0,
        consume_before_set: ptr::null(),
        consume_before_set_len: 0,
    };

    static SEND_SUMMARY: RatchetSummaryDesc = RatchetSummaryDesc {
        set_writes: &REQ_SLOT,
        set_writes_len: 1,
        ..EMPTY_SUMMARY
    };

    static APPLY_SUMMARY: RatchetSummaryDesc = RatchetSummaryDesc {
        valid_tests: &REQ_SLOT,
        valid_tests_len: 1,
        consume_writes: &REQ_SLOT,
        consume_writes_len: 1,
        ..EMPTY_SUMMARY
    };

    static SLOT_METHODS: [RatchetMethodDesc; 1] = [RatchetMethodDesc {
        name: b"send".as_ptr(),
        name_len: 4,
        has_index: 0,
        index: 0,
        vis: VIS_NONE,
        summary: &SEND_SUMMARY,
        guard: ptr::null(),
        family: 0,
        rdy_fn: Some(slot_rdy),
        call_fn: Some(slot_send),
    }];

    static SLOT_ACTIONS: [RatchetActionDesc; 1] = [RatchetActionDesc {
        name: b"apply".as_ptr(),
        name_len: 5,
        kind: ACTION_COMMIT,
        summary: &APPLY_SUMMARY,
        exec: Some(slot_apply),
    }];

    static SLOT_TRACE_FIELDS: [RatchetTraceFieldDesc; 2] = [
        RatchetTraceFieldDesc {
            name: b"req".as_ptr(),
            name_len: 3,
            class: FIELD_PENDING,
        },
        RatchetTraceFieldDesc {
            name: b"applied".as_ptr(),
            name_len: 7,
            class: FIELD_STATE,
        },
    ];

    static SLOT_DESC: RatchetComponentDesc = RatchetComponentDesc {
        name: b"SlotComp".as_ptr(),
        name_len: 8,
        size: std::mem::size_of::<SlotComp>(),
        align: std::mem::align_of::<SlotComp>(),
        synth: SYNTH_NONE,
        fields: SLOT_FIELDS.as_ptr(),
        field_count: SLOT_FIELDS.len(),
        trace_fields: SLOT_TRACE_FIELDS.as_ptr(),
        trace_field_count: SLOT_TRACE_FIELDS.len(),
        methods: SLOT_METHODS.as_ptr(),
        method_count: SLOT_METHODS.len(),
        actions: SLOT_ACTIONS.as_ptr(),
        action_count: SLOT_ACTIONS.len(),
        reset: None,
        auto_commit: None,
        clear: Some(slot_clear),
        drop: Some(slot_drop),
    };

    struct TickCtx {
        caller: *mut u8,
        arg: u64,
    }

    extern "C" fn slot_tick(ctx: *mut c_void) {
        unsafe {
            let c = &*(ctx as *const TickCtx);
            let _ = ratchet_caller_call(c.caller, &c.arg as *const u64 as *const u8, ptr::null_mut());
        }
    }

    #[test]
    fn summary_descriptor_schedules_pending_slot() {
        unsafe {
            let sim = ratchet_sim_new();
            let inst = Box::into_raw(Box::new(SlotComp {
                req: ratchet::Pending::new(),
                applied: 0,
            })) as *mut u8;
            let handle = ratchet_sim_add_named(sim, b"slot".as_ptr(), 4, &SLOT_DESC, inst);

            let mut caller_storage = std::mem::MaybeUninit::<Caller<(), ()>>::uninit();
            let caller = caller_storage.as_mut_ptr() as *mut u8;
            ratchet_caller_unbound(caller);
            assert_eq!(ratchet_caller_bind(caller, handle, &SLOT_METHODS[0]), 0);
            assert_eq!(ratchet_sim_declare_external(sim, caller), 0);

            let mut err_ptr: *mut u8 = ptr::null_mut();
            let mut err_len = 0usize;
            let rc = ratchet_sim_elaborate(sim, &mut err_ptr, &mut err_len);
            if rc != 0 {
                let msg = if err_ptr.is_null() {
                    String::from("<no error>")
                } else {
                    String::from_utf8_lossy(slice::from_raw_parts(err_ptr, err_len)).into_owned()
                };
                ratchet_free_bytes(err_ptr, err_len);
                panic!("elaborate failed: {msg}");
            }

            assert!(ratchet_caller_rdy(caller));
            let mut ctx = TickCtx { caller, arg: 7 };
            assert_eq!(
                ratchet_sim_tick_with(sim, &mut ctx as *mut TickCtx as *mut c_void, Some(slot_tick)),
                0
            );
            let guard = ratchet_comp_borrow(handle);
            let p = ratchet_guard_ptr(guard) as *mut SlotComp;
            assert!((*p).req.valid());
            assert_eq!((*p).applied, 0);
            ratchet_guard_free(guard);
            assert!(!ratchet_caller_rdy(caller));

            assert_eq!(ratchet_sim_tick_with(sim, ptr::null_mut(), None), 0);
            let guard = ratchet_comp_borrow(handle);
            let p = ratchet_guard_ptr(guard) as *mut SlotComp;
            assert_eq!((*p).applied, 7);
            assert!(!(*p).req.valid());
            ratchet_guard_free(guard);
            assert!(ratchet_caller_rdy(caller));

            ratchet_caller_drop(caller);
            ratchet_comp_handle_free(handle);
            ratchet_sim_free(sim);
        }
    }

    #[test]
    fn trace_fst_with_descriptor_fields() {
        unsafe {
            let sim = ratchet_sim_new();
            let inst = Box::into_raw(Box::new(SlotComp {
                req: ratchet::Pending::new(),
                applied: 0,
            })) as *mut u8;
            let handle = ratchet_sim_add_named(sim, b"slot".as_ptr(), 4, &SLOT_DESC, inst);
            let mut caller_storage = std::mem::MaybeUninit::<Caller<(), ()>>::uninit();
            let caller = caller_storage.as_mut_ptr() as *mut u8;
            ratchet_caller_unbound(caller);
            assert_eq!(ratchet_caller_bind(caller, handle, &SLOT_METHODS[0]), 0);
            assert_eq!(ratchet_sim_declare_external(sim, caller), 0);
            let mut err_ptr: *mut u8 = ptr::null_mut();
            let mut err_len = 0usize;
            assert_eq!(ratchet_sim_elaborate(sim, &mut err_ptr, &mut err_len), 0);
            let path = std::env::temp_dir().join(format!(
                "ratchet_abi_trace_{}.fst",
                std::process::id()
            ));
            let path_str = path.to_string_lossy().into_owned();
            let rc = ratchet_sim_trace_fst(
                sim,
                path_str.as_ptr(),
                path_str.len(),
                &mut err_ptr,
                &mut err_len,
            );
            if rc != 0 {
                let msg = if err_ptr.is_null() {
                    String::from("<no error>")
                } else {
                    String::from_utf8_lossy(slice::from_raw_parts(err_ptr, err_len)).into_owned()
                };
                ratchet_free_bytes(err_ptr, err_len);
                panic!("trace_fst failed: {msg}");
            }
            assert_eq!(ratchet_sim_tick_with(sim, ptr::null_mut(), None), 0);
            assert_eq!(ratchet_sim_trace_finish(sim, &mut err_ptr, &mut err_len), 0);
            assert!(path.exists());
            let _ = std::fs::remove_file(&path);
            ratchet_caller_drop(caller);
            ratchet_comp_handle_free(handle);
            ratchet_sim_free(sim);
        }
    }

    #[test]
    fn bits_ops() {
        unsafe {
            let mut a = Bits::<512>::ZERO;
            let mut b = Bits::<512>::ZERO;
            let mut c = Bits::<512>::ZERO;
            ratchet_bits_from_u64(&mut a as *mut _ as *mut u8, 0x12);
            ratchet_bits_shl(&mut b as *mut _ as *mut u8, &a as *const _ as *const u8, 8);
            ratchet_bits_or(&mut c as *mut _ as *mut u8, &a as *const _ as *const u8, &b as *const _ as *const u8);
            assert_eq!(c.to_u64(), 0x1212);
        }
    }
}
