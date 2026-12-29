//! Probe layers (spec §1, ruled 2026-12-22 Q6–Q9; force/release
//! Q7 follow-up): declared, typed observation points, plus
//! testbench force/release on `rw` probes.
//!
//! A read probe is a separate component field
//! `#[probe(layer = "debug", expr = <expr>)] name: Probe<T>` whose
//! computed expression is evaluated end-of-tick (after COMMIT +
//! ONCE settle, like waveform sampling) when its layer is enabled.
//! `Probe<T>` is deliberately not `T`: no arithmetic, no `Deref`,
//! no extraction in checked code — reading a probe field inside
//! an action/callee/guard/pure body is a named error at the macro,
//! elaboration, and driver layers, so observation can never feed
//! design logic. Testbench code reads the last sampled value
//! through a typed [`ProbeHandle`] from `Sim::probe` (or
//! `Probe::sample` on a borrowed component).
//!
//! An `rw` probe names one storage field instead of a computed
//! expression: `#[probe(rw, layer = "debug", target = self.pc)]
//! pc_force: Probe<u64>`. A computed expression is not invertible,
//! so force is only defined on a direct storage target
//! (`#[state]` / `#[pending]` slot / `#[next]`, or a literal-index
//! element of an array of those). `ProbeHandle::force(v)` is a
//! serial testbench action between ticks: it writes the target
//! immediately and the force is *held* — reapplied at every tick
//! boundary while held (state/pending targets after COMMIT,
//! before ONCE; `#[next]` targets at end of ONCE, overriding the
//! design's next write) — until `release()`, which stops
//! reapplying and leaves the target at its last forced value
//! (no restore). A reset tick clears every held force. Forcing a
//! read-only probe, forcing while the probe's layer is disabled,
//! and forcing during a tick are named errors.
//!
//! Layers are flat strings (Q9) collected in a design-level
//! registry; `Sim::set_layer` toggles sampling per layer and
//! refuses to disable a layer with a held force.
//!
//! A stateful probe is an accumulator field
//! `#[probe(state, layer = "debug", default = 0)] name:
//! ProbeState<T>`: design code writes it only through
//! `probe!(self.name += <expr>)` (also `=`/`-=`/`*=`, mirroring
//! `ghost!`), never reads it — the read ban is the computed
//! probe's ban, at the macro, elaboration, and driver layers.
//! The update executes at its textual program point when the
//! layer is enabled and is skipped whole (right-hand side not
//! evaluated) when the layer is disabled. The value starts at
//! `default`, resets to it on a reset tick, and is read from
//! testbench code through the same typed [`ProbeHandle`]
//! (`sample()` is always `Some`) or `borrow().name.get()`.
//! Stateful probes are excluded from SV emission (always
//! stripped, whatever the layer policy), the formal encoding,
//! FST signals, and KDB signals, like computed probes; unlike
//! a computed probe there is no expression to port/bind or to
//! derive a formal leaf from, and force/release refuse by
//! name (the accumulator is design-written observation state,
//! not a storage target).

use std::cell::{Cell, UnsafeCell};
use std::mem::MaybeUninit;
use std::rc::Rc;

/// One raw probe value cell (batch 10b): payload at
/// offset 0, valid byte at `size_of::<T>()` (1 =
/// present, 0 = none) — the canonical slot flag
/// convention, so frontend-synthesized sample/apply
/// trampolines write it through the `Rc` allocation
/// (data at +16) without typed code. Replaces
/// `Cell<Option<T>>`, whose layout is unspecified.
#[repr(C)]
pub struct ProbeCell<T: Copy> {
    payload: UnsafeCell<MaybeUninit<T>>,
    valid: Cell<u8>,
}

impl<T: Copy> ProbeCell<T> {
    pub fn new() -> Self {
        ProbeCell {
            payload: UnsafeCell::new(MaybeUninit::uninit()),
            valid: Cell::new(0),
        }
    }
    pub fn get(&self) -> Option<T> {
        if self.valid.get() == 1 {
            // SAFETY: valid == 1 means set() wrote the payload.
            Some(unsafe { (*self.payload.get()).assume_init_read() })
        } else {
            None
        }
    }
    pub fn set(&self, v: Option<T>) {
        match v {
            Some(v) => {
                // SAFETY: single-threaded cell; no live
                // reference to the payload exists (get
                // copies out).
                unsafe { (*self.payload.get()).write(v) };
                self.valid.set(1);
            }
            None => self.valid.set(0),
        }
    }
}

impl<T: Copy> Default for ProbeCell<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A declared probe field's storage: the last end-of-tick sampled
/// value plus the held force value (`rw` probes), shared with
/// every [`ProbeHandle`] for this probe. Constructed by `cl_new`;
/// never a `cl_new` parameter.
/// Layout is the frontend canonical ABI layout: the two
/// shared cells at offsets 0 and 8 (16 bytes total).
#[repr(C)]
pub struct Probe<T: Copy> {
    cell: Rc<ProbeCell<T>>,
    forced: Rc<ProbeCell<T>>,
}

impl<T: Copy> Probe<T> {
    #[doc(hidden)]
    pub fn __cl_new() -> Self {
        Probe {
            cell: Rc::new(ProbeCell::new()),
            forced: Rc::new(ProbeCell::new()),
        }
    }

    /// Last sampled value; `None` before the first tick (or reset
    /// tick) with this probe's layer enabled, and for an `rw`
    /// probe whose target was invalid/uninit at the last sample.
    /// Testbench/monitor context only — checked bodies may not
    /// touch probe fields.
    pub fn sample(&self) -> Option<T> {
        self.cell.get()
    }

    /// Held force value for an `rw` probe (`None` when released
    /// or read-only). Testbench context only; force/release go
    /// through [`ProbeHandle`], which also applies the write.
    pub fn forced(&self) -> Option<T> {
        self.forced.get()
    }

    #[doc(hidden)]
    pub fn __cl_cell(&self) -> Rc<ProbeCell<T>> {
        self.cell.clone()
    }

    #[doc(hidden)]
    pub fn __cl_forced_cell(&self) -> Rc<ProbeCell<T>> {
        self.forced.clone()
    }

    #[doc(hidden)]
    pub fn __cl_store(&self, v: T) {
        self.cell.set(Some(v));
    }

    #[doc(hidden)]
    pub fn __cl_store_opt(&self, v: Option<T>) {
        self.cell.set(v);
    }
}

/// A stateful probe field's storage: the accumulated value
/// plus the layer toggle, both shared cells — the value cell
/// with every [`ProbeHandle`] for this probe, the layer cell
/// with the `Sim` layer registry (`Sim::set_layer` drives it,
/// so a disabled layer skips `probe!(..)` updates in design
/// code). Constructed by `cl_new` from the declared default;
/// never a `cl_new` parameter. Layout mirrors [`Probe`]: the
/// two shared cells at offsets 0 and 8 (16 bytes total).
#[repr(C)]
pub struct ProbeState<T: Copy> {
    cell: Rc<Cell<Option<T>>>,
    layer_on: Rc<Cell<bool>>,
}

impl<T: Copy> ProbeState<T> {
    #[doc(hidden)]
    pub fn __cl_new(default: T) -> Self {
        ProbeState {
            cell: Rc::new(Cell::new(Some(default))),
            layer_on: Rc::new(Cell::new(true)),
        }
    }

    /// Current accumulated value. Testbench/monitor context
    /// only (via `borrow()`): checked bodies may not read a
    /// stateful probe field — design code writes it only
    /// through `probe!(self.<field> += ..)`.
    pub fn get(&self) -> T {
        self.cell
            .get()
            .expect("stateful probe value is always initialized from its default")
    }

    /// Current accumulated value as `Some(..)` — the
    /// [`Probe::sample`] shape, for code that handles both
    /// probe forms uniformly. Testbench context only.
    pub fn sample(&self) -> Option<T> {
        self.cell.get()
    }

    #[doc(hidden)]
    pub fn __cl_cell(&self) -> Rc<Cell<Option<T>>> {
        self.cell.clone()
    }

    #[doc(hidden)]
    pub fn __cl_layer_cell(&self) -> Rc<Cell<bool>> {
        self.layer_on.clone()
    }

    /// Layer gate read by the `probe!` expansion: a disabled
    /// layer skips the update without evaluating its RHS.
    #[doc(hidden)]
    pub fn __cl_probe_layer_on(&self) -> bool {
        self.layer_on.get()
    }

    /// Current value, read by the `probe!` expansion when the
    /// RHS spells the target field itself
    /// (`probe!(self.peak = self.peak.max(v))`): the one
    /// design-code read of a stateful probe, inside its own
    /// update. Direct calls in checked code reject at the
    /// macro/elaboration/driver layers like any probe read.
    #[doc(hidden)]
    pub fn __cl_probe_current(&self) -> T {
        self.get()
    }

    #[doc(hidden)]
    pub fn __cl_probe_set(&self, v: T) {
        if self.layer_on.get() {
            self.cell.set(Some(v));
        }
    }

    #[doc(hidden)]
    pub fn __cl_probe_add(&self, v: T)
    where
        T: std::ops::AddAssign,
    {
        if self.layer_on.get() {
            let mut cur = self.get();
            cur += v;
            self.cell.set(Some(cur));
        }
    }

    #[doc(hidden)]
    pub fn __cl_probe_sub(&self, v: T)
    where
        T: std::ops::SubAssign,
    {
        if self.layer_on.get() {
            let mut cur = self.get();
            cur -= v;
            self.cell.set(Some(cur));
        }
    }

    #[doc(hidden)]
    pub fn __cl_probe_mul(&self, v: T)
    where
        T: std::ops::MulAssign,
    {
        if self.layer_on.get() {
            let mut cur = self.get();
            cur *= v;
            self.cell.set(Some(cur));
        }
    }

    /// Reset hook: back to the declared default,
    /// unconditionally — reinitialization restarts the
    /// accumulator even while its layer is disabled (updates
    /// stay skipped until the layer is re-enabled).
    #[doc(hidden)]
    pub fn __cl_reset_to(&self, default: T) {
        self.cell.set(Some(default));
    }
}

/// Typed testbench handle to one declared probe, from
/// `Sim::probe::<T>("scope.name")`. Cloneable; sampling is a cell
/// read, so a handle never disturbs scheduling. `rw` handles
/// additionally force/release the probe's storage target
/// (between ticks only; see module docs).
#[derive(Clone)]
pub struct ProbeHandle<T: Copy> {
    path: String,
    layer: String,
    cell: Rc<ProbeCell<T>>,
    forced: Rc<ProbeCell<T>>,
    /// `Some(target path)` iff this is an `rw` probe.
    target: Option<String>,
    /// True iff this is a stateful (`#[probe(state, ..)]`)
    /// accumulator probe: `sample()` is always `Some`, and
    /// force/release refuse by name.
    state: bool,
    /// Immediate-apply closure for `rw` probes: writes the held
    /// force value into the target storage field.
    apply: Option<Rc<dyn Fn()>>,
    layer_on: Rc<Cell<bool>>,
    ticking: Rc<Cell<bool>>,
}

impl<T: Copy> ProbeHandle<T> {
    #[doc(hidden)]
    #[allow(clippy::too_many_arguments)]
    pub fn __cl_new(
        path: String,
        layer: String,
        cell: Rc<ProbeCell<T>>,
        forced: Rc<ProbeCell<T>>,
        target: Option<String>,
        apply: Option<Rc<dyn Fn()>>,
        layer_on: Rc<Cell<bool>>,
        ticking: Rc<Cell<bool>>,
        state: bool,
    ) -> Self {
        ProbeHandle {
            path,
            layer,
            cell,
            forced,
            target,
            state,
            apply,
            layer_on,
            ticking,
        }
    }

    /// Last end-of-tick sampled value; `None` until the first tick
    /// with the layer enabled (for `rw`, also while the target is
    /// invalid/uninit). While the layer is disabled the value is
    /// stale (not re-sampled), never cleared. A held force shows
    /// immediately: `force(v)` updates the sampled value to `v`.
    pub fn sample(&self) -> Option<T> {
        self.cell.get()
    }

    /// Full dotted path: `<component scope>.<probe field>`.
    pub fn path(&self) -> &str {
        &self.path
    }

    /// The probe's layer name.
    pub fn layer(&self) -> &str {
        &self.layer
    }

    /// Whether this probe was declared `rw` (forceable).
    pub fn is_rw(&self) -> bool {
        self.target.is_some()
    }

    /// Whether this probe was declared `state` (a
    /// `ProbeState<T>` accumulator written by design code
    /// through `probe!(..)`): `sample()` is always `Some`
    /// (the default before any update), and force/release
    /// refuse by name.
    pub fn is_state(&self) -> bool {
        self.state
    }

    /// Full dotted path of the storage field an `rw` probe
    /// forces (`<scope>.<field>` / `<scope>.<field>[i]`); `None`
    /// for a computed or stateful probe.
    pub fn target(&self) -> Option<&str> {
        self.target.as_deref()
    }

    /// Held force value, if any.
    pub fn forced(&self) -> Option<T> {
        self.forced.get()
    }

    /// Force the `rw` target to `v` (error injection, spec §1
    /// Q7): writes the target storage immediately and holds the
    /// force — reapplied at every tick boundary (state/pending
    /// after COMMIT before ONCE; `#[next]` at end of ONCE) —
    /// until [`ProbeHandle::release`]. Re-forcing replaces the
    /// held value. Named errors: read-only probe, layer
    /// disabled, or called during a tick (force is a serial
    /// testbench action between ticks, never inside an action or
    /// a tick closure).
    pub fn force(&self, v: T) {
        assert!(
            !self.state,
            "CL hard error: force on stateful probe `{}` (layer {}): \
             a #[probe(state, ...)] accumulator is written by design \
             code through probe!(..) and has no storage target to \
             force; declare #[probe(rw, layer = \"{}\", target = \
             self.<field>)] on a storage field to force it (stateful \
             probe, spec §1)",
            self.path, self.layer, self.layer
        );
        let Some(target) = &self.target else {
            panic!(
                "CL hard error: force on read-only probe `{}` (layer {}): \
                 a computed probe expression is not invertible; declare \
                 #[probe(rw, layer = \"{}\", target = self.<field>)] on a \
                 storage field to force it (probe force/release, spec §1 Q7)",
                self.path, self.layer, self.layer
            );
        };
        assert!(
            !self.ticking.get(),
            "CL hard error: force on probe `{}` (target `{target}`) during a tick: \
             force/release are serial testbench actions between ticks, never \
             inside an action or tick closure (probe force/release, spec §1 Q7)",
            self.path
        );
        assert!(
            self.layer_on.get(),
            "CL hard error: force on probe `{}` (target `{target}`) while layer \
             \"{}\" is disabled: enable it with Sim::set_layer(\"{}\", true) first \
             (probe force/release, spec §1 Q7)",
            self.path, self.layer, self.layer
        );
        self.forced.set(Some(v));
        self.cell.set(Some(v));
        if let Some(apply) = &self.apply {
            apply();
        }
    }

    /// Release a held force: the target keeps its last forced
    /// value (no restore) and design writes proceed from the
    /// next tick. Releasing an unforced `rw` probe is a no-op.
    /// Named errors: read-only probe, or called during a tick.
    pub fn release(&self) {
        assert!(
            !self.state,
            "CL hard error: release on stateful probe `{}` (layer {}): \
             only #[probe(rw, ...)] probes can be forced/released \
             (stateful probe, spec §1)",
            self.path, self.layer
        );
        let Some(target) = &self.target else {
            panic!(
                "CL hard error: release on read-only probe `{}` (layer {}): \
                 only #[probe(rw, ...)] probes can be forced/released \
                 (probe force/release, spec §1 Q7)",
                self.path, self.layer
            );
        };
        assert!(
            !self.ticking.get(),
            "CL hard error: release on probe `{}` (target `{target}`) during a tick: \
             force/release are serial testbench actions between ticks, never \
             inside an action or tick closure (probe force/release, spec §1 Q7)",
            self.path
        );
        self.forced.set(None);
    }
}
