//! CL (cycle-level) hardware modeling in plain Rust.
//!
//! Implements the Ratchet CL spec (docs/SPEC.md v0.10, §12 Rust base):
//! phase discipline checked at elaboration, `Pending<T>` two-bit slots,
//! `Next<T>` valid-bit fields with auto-commit, derived callee `rdy`,
//! unique call site, derived schedule (RAW + `vis`-generated + witness
//! edges) with ambiguity rejection, and a tick simulator
//! (COMMIT then ONCE).
//!
//! Surface syntax: `#[cl_component]` on the struct, `#[cl_impl]` on the
//! impl block containing `#[callee]` / `#[once]` / `#[commit]` methods.
//! Summaries are derived syntactically by the macros (§2 call restriction
//! makes every effect a syntactic field path or an interface call).

pub use ratchet_macros::{cl_component, cl_impl, cl_pure, ClTrace};

mod bits;
mod sim;
mod summary;
pub mod trace;

pub use bits::{Bits, MAX_BITS};
pub use sim::{
    bind, bind_declared, CompHandle, DeclaredSummary, ElabError, ExternalId, MethodRef, Sim,
};
pub use summary::{
    ActionKind, CallForm, CallSite, CallerState, Elem, EmbeddedRef, FieldClass, FieldInfo,
    HelperOp, Registrar, Shape, SlotRef, Summary, Vis,
};
#[doc(hidden)]
pub use summary::{EmbeddedDispatch, EmbeddedProbe};
pub use trace::{
    leaf_bool, leaf_x, FieldTrace, MethodTraceMeta, TraceKind, TraceLeaf, TraceSignalDef,
    TraceValue,
};
#[doc(hidden)]
pub use trace::{TraceDescribeDispatch, TraceSampleDispatch};

use std::cell::{Ref, RefCell, RefMut};
use std::rc::Rc;

/// A pending slot (§1): two independent bits, *valid* and *consumed*.
/// Consume is a claim, not a clear; invalidation happens at end of COMMIT.
/// The payload of the last set is retained after invalidation (stale)
/// so waveform tracing can show it alongside the valid bit (§9.1);
/// only reset drops it.
pub struct Pending<T: Copy> {
    payload: Option<T>,
    valid: bool,
    consumed: bool,
}

impl<T: Copy> Pending<T> {
    pub fn new() -> Self {
        Pending { payload: None, valid: false, consumed: false }
    }

    /// Requires `!valid() || consumed()`. Set on a valid unconsumed slot
    /// is a hard error (the R20 lost-request class).
    pub fn set(&mut self, v: T) {
        if self.valid && !self.consumed {
            panic!(
                "CL hard error: set() on a valid unconsumed Pending slot \
                 (request would be silently overwritten)"
            );
        }
        self.payload = Some(v);
        self.valid = true;
        self.consumed = false;
    }

    pub fn valid(&self) -> bool {
        self.valid
    }

    pub fn consumed(&self) -> bool {
        self.consumed
    }

    /// Read the value. Any number of readers, before or after consume.
    /// Peek on an invalid slot is a hard error.
    pub fn peek(&self) -> T {
        if self.valid {
            self.payload.unwrap()
        } else {
            panic!("CL hard error: peek() on an invalid Pending slot")
        }
    }

    /// Payload update: requires valid and not consumed; preserves both bits.
    pub fn peek_mut(&mut self) -> &mut T {
        if !self.valid {
            panic!("CL hard error: peek_mut() on an invalid Pending slot");
        }
        if self.consumed {
            panic!("CL hard error: peek_mut() on a consumed Pending slot");
        }
        self.payload.as_mut().unwrap()
    }

    /// Claim the value; sets consumed, does NOT clear valid.
    /// A second consume of the same lifecycle, or consume on invalid,
    /// is a hard error.
    pub fn consume(&mut self) -> T {
        if !self.valid {
            panic!("CL hard error: consume() on an invalid Pending slot");
        }
        if self.consumed {
            panic!(
                "CL hard error: second consume() of the same Pending \
                 lifecycle (exactly one consume per set)"
            );
        }
        self.consumed = true;
        self.payload.unwrap()
    }

    /// Consume iff valid; on an invalid slot, no-op returning `None`.
    /// After it, the slot is invalid-or-consumed on every path (§3).
    pub fn try_consume(&mut self) -> Option<T> {
        if !self.valid {
            None
        } else if self.consumed {
            panic!(
                "CL hard error: try_consume() on an already-consumed \
                 Pending slot (second consume of one lifecycle)"
            );
        } else {
            self.consumed = true;
            self.payload
        }
    }

    /// End-of-COMMIT clearing: a consumed slot is invalidated. The
    /// payload is retained stale for tracing (§9.1).
    #[doc(hidden)]
    pub fn __cl_clear_consumed(&mut self) {
        if self.consumed {
            self.valid = false;
            self.consumed = false;
        }
    }

    /// Generated-reset invalidation (§1): payload dropped, so the
    /// reset cycle traces payload as x. Model code never calls this.
    #[doc(hidden)]
    pub fn __cl_invalidate(&mut self) {
        self.payload = None;
        self.valid = false;
        self.consumed = false;
    }

    /// Raw payload for tracing: the last set value, stale when
    /// invalid; `None` only before the first set / after reset.
    #[doc(hidden)]
    pub fn __cl_trace_payload(&self) -> Option<&T> {
        self.payload.as_ref()
    }
}

impl<T: Copy> Default for Pending<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A `#[next]` field (§1): value plus valid bit. Auto-commits into the
/// paired `#[state]` field at the edge iff valid. The last written
/// value is retained after the valid bit clears (stale, for tracing
/// §9.1); only reset drops it.
pub struct Next<T: Copy> {
    payload: Option<T>,
    valid: bool,
}

impl<T: Copy> Next<T> {
    pub fn new() -> Self {
        Next { payload: None, valid: false }
    }

    /// Write: sets the value and the valid bit. (Spec sugar `x_next = v`
    /// is not expressible in Rust; `set` is the encoding.)
    pub fn set(&mut self, v: T) {
        self.payload = Some(v);
        self.valid = true;
    }

    pub fn valid(&self) -> bool {
        self.valid
    }

    pub fn peek(&self) -> T {
        if self.valid {
            self.payload.unwrap()
        } else {
            panic!("CL hard error: peek() on an invalid Next field")
        }
    }

    /// The value, and clear the valid bit (suppresses auto-commit).
    /// On an invalid field it is a hard error, as peek() is.
    pub fn take(&mut self) -> T {
        if self.valid {
            self.valid = false;
            self.payload.unwrap()
        } else {
            panic!("CL hard error: take() on an invalid Next field")
        }
    }

    /// End-of-COMMIT valid-bit clearing; value retained stale.
    #[doc(hidden)]
    pub fn __cl_clear(&mut self) {
        self.valid = false;
    }

    /// Generated-reset clearing: value dropped (traces as x).
    #[doc(hidden)]
    pub fn __cl_invalidate(&mut self) {
        self.payload = None;
        self.valid = false;
    }

    /// Raw value for tracing: last written, stale when invalid.
    #[doc(hidden)]
    pub fn __cl_trace_payload(&self) -> Option<&T> {
        self.payload.as_ref()
    }
}

impl<T: Copy> Default for Next<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// Poison cell for `#[state] .. = uninit` storage (§1): reading before a
/// write is a simulation error. The value domain stays two-valued
/// (ruled: poison, not X-propagation).
pub struct Poison<T: Copy> {
    payload: Option<T>,
    init: bool,
}

impl<T: Copy> Poison<T> {
    pub fn uninit() -> Self {
        Poison { payload: None, init: false }
    }

    pub fn set(&mut self, v: T) {
        self.payload = Some(v);
        self.init = true;
    }

    pub fn get(&self) -> T {
        if self.init {
            self.payload.unwrap()
        } else {
            panic!("CL hard error: read of uninit state before any write (poison)")
        }
    }

    pub fn is_init(&self) -> bool {
        self.init
    }

    #[doc(hidden)]
    pub fn __cl_clear(&mut self) {
        self.payload = None;
        self.init = false;
    }

    /// Raw value for tracing: `None` while uninit (traces as x with
    /// the init bit alongside, §9.1).
    #[doc(hidden)]
    pub fn __cl_trace_payload(&self) -> Option<&T> {
        if self.init {
            self.payload.as_ref()
        } else {
            None
        }
    }
}

/// Helper trait used by macro-generated derived-`rdy` code: is every slot
/// in this field invalid-or-consumed? Implemented for single slots,
/// arrays and vecs of slots; trivially true for non-slot fields (phase
/// violations on those are caught at elaboration).
#[doc(hidden)]
pub trait SlotCheck {
    fn __cl_all_free(&self) -> bool;
}

impl<T: Copy> SlotCheck for Pending<T> {
    fn __cl_all_free(&self) -> bool {
        !self.valid() || self.consumed()
    }
}

impl<T: Copy, const N: usize> SlotCheck for [Pending<T>; N] {
    fn __cl_all_free(&self) -> bool {
        self.iter().all(|s| s.__cl_all_free())
    }
}

impl<T: Copy> SlotCheck for Vec<Pending<T>> {
    fn __cl_all_free(&self) -> bool {
        self.iter().all(|s| s.__cl_all_free())
    }
}

impl<T: Copy> SlotCheck for Next<T> {
    fn __cl_all_free(&self) -> bool {
        true
    }
}

impl<T: Copy> SlotCheck for Poison<T> {
    fn __cl_all_free(&self) -> bool {
        true
    }
}

impl SlotCheck for bool {
    fn __cl_all_free(&self) -> bool {
        true
    }
}

impl SlotCheck for u32 {
    fn __cl_all_free(&self) -> bool {
        true
    }
}

impl SlotCheck for u64 {
    fn __cl_all_free(&self) -> bool {
        true
    }
}

impl SlotCheck for usize {
    fn __cl_all_free(&self) -> bool {
        true
    }
}

/// Identity of a bound callee method instance.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Target {
    /// Identity token of the `Sim` that registered the target
    /// component. Elaboration rejects a binding whose target was
    /// registered in a different `Sim` (or never registered in
    /// this one): such a component is absent from this tick,
    /// silently.
    pub sim: u64,
    pub comp: usize,
    pub method: String,
    pub index: Option<usize>,
}

#[doc(hidden)]
pub struct CallerInner<A, R> {
    pub target: Option<Target>,
    pub rdy_fn: Option<Rc<dyn Fn() -> bool>>,
    pub call_fn: Option<Rc<dyn Fn(A) -> R>>,
    pub declared: Option<DeclaredSummary>,
    /// Argument/return trace metadata from the bound `MethodRef`
    /// (§9.1); `None` until bound.
    pub trace_meta: Option<MethodTraceMeta<A, R>>,
    /// Original `call_fn` while a trace wrapper is installed;
    /// restored by `trace_finish`, so the untraced call path is
    /// literally the pre-tracing one.
    pub trace_orig_call_fn: Option<Rc<dyn Fn(A) -> R>>,
}

/// A caller interface field (§3): holds the callee interface of another
/// component, connected with `bind`. Cloneable: a clone is the same
/// interface (forwarding / testbench exposure); clones share binding
/// state. `A` is the argument type (`()` for none), `R` the return type.
pub struct Caller<A, R> {
    #[doc(hidden)]
    pub inner: Rc<RefCell<CallerInner<A, R>>>,
}

impl<A, R> Clone for Caller<A, R> {
    fn clone(&self) -> Self {
        Caller { inner: self.inner.clone() }
    }
}

impl<A, R> Caller<A, R> {
    pub fn unbound() -> Self {
        Caller {
            inner: Rc::new(RefCell::new(CallerInner {
                target: None,
                rdy_fn: None,
                call_fn: None,
                declared: None,
                trace_meta: None,
                trace_orig_call_fn: None,
            })),
        }
    }

    pub fn is_bound(&self) -> bool {
        self.inner.borrow().target.is_some()
    }

    /// Pure query: would a call now be accepted? No side effects.
    pub fn rdy(&self) -> bool {
        let inner = self.inner.borrow();
        match &inner.rdy_fn {
            Some(f) => f(),
            None => panic!("CL hard error: rdy() on an unbound Caller interface"),
        }
    }

    /// The transfer. Requires `rdy()` true at the call point; faults in
    /// simulation if it is false (§3).
    pub fn call(&self, args: A) -> R {
        if !self.rdy() {
            let name = self
                .inner
                .borrow()
                .target
                .as_ref()
                .map(|t| t.method.clone())
                .unwrap_or_else(|| "<unbound>".to_string());
            panic!(
                "CL hard error: call() to `{name}` with rdy() == false \
                 (guard violation; use try_call or establish readiness)"
            );
        }
        let f = self
            .inner
            .borrow()
            .call_fn
            .clone()
            .expect("bound caller has a call_fn");
        f(args)
    }

    /// Atomic test-and-transfer: if `rdy()`, execute and return
    /// `Some(retval)`; otherwise no side effects and `None`.
    /// (Spec: `bool` for unit methods, `Option<Ret>` otherwise;
    /// this encoding returns `Option<R>` uniformly.)
    pub fn try_call(&self, args: A) -> Option<R> {
        if self.rdy() {
            let f = self
                .inner
                .borrow()
                .call_fn
                .clone()
                .expect("bound caller has a call_fn");
            Some(f(args))
        } else {
            None
        }
    }
}

/// Trait implemented by `#[cl_component]` structs: registration of the
/// field table, caller fields, and generated hooks (reset / auto-commit /
/// clearing).
pub trait ClComponent: Sized {
    fn cl_register(rc: Rc<RefCell<Self>>, reg: &mut Registrar) -> usize;
}

/// Trait implemented by `#[cl_impl]` impl blocks: registration of
/// `#[once]` / `#[commit]` actions and `#[callee]` methods with their
/// derived summaries.
pub trait ClActions {
    fn cl_register_actions(rc: Rc<RefCell<Self>>, reg: &mut Registrar, comp: usize)
    where
        Self: Sized;
}

/// Convenience alias for borrowing a component handle.
pub type CompRef<'a, T> = Ref<'a, T>;
pub type CompRefMut<'a, T> = RefMut<'a, T>;
