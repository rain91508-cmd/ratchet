//! Probe layers (spec \u00a71, ruled 2026-12-22 Q6\u2013Q9): declared,
//! typed, read-only observation points.
//!
//! A probe is a separate component field
//! `#[probe(layer = "debug", expr = <expr>)] name: Probe<T>` whose
//! computed expression is evaluated end-of-tick (after COMMIT +
//! ONCE settle, like waveform sampling) when its layer is enabled.
//! `Probe<T>` is deliberately not `T`: no arithmetic, no `Deref`,
//! no extraction in checked code \u2014 reading a probe field inside
//! an action/callee/guard/pure body is a named error at the macro,
//! elaboration, and driver layers, so observation can never feed
//! design logic. Testbench code reads the last sampled value
//! through a typed [`ProbeHandle`] from `Sim::probe` (or
//! `Probe::sample` on a borrowed component).
//!
//! Layers are flat strings (Q9) collected in a design-level
//! registry; `Sim::set_layer` toggles sampling per layer. Force /
//! release (RWProbe) is a follow-up (Q7); v1 probes are read-only.

use std::cell::Cell;
use std::rc::Rc;

/// A declared probe field's storage: the last end-of-tick sampled
/// value, shared with every [`ProbeHandle`] for this probe.
/// Constructed by `cl_new`; never a `cl_new` parameter.
pub struct Probe<T: Copy> {
    cell: Rc<Cell<Option<T>>>,
}

impl<T: Copy> Probe<T> {
    #[doc(hidden)]
    pub fn __cl_new() -> Self {
        Probe { cell: Rc::new(Cell::new(None)) }
    }

    /// Last sampled value; `None` before the first tick (or reset
    /// tick) with this probe's layer enabled. Testbench/monitor
    /// context only \u2014 checked bodies may not touch probe fields.
    pub fn sample(&self) -> Option<T> {
        self.cell.get()
    }

    #[doc(hidden)]
    pub fn __cl_cell(&self) -> Rc<Cell<Option<T>>> {
        self.cell.clone()
    }

    #[doc(hidden)]
    pub fn __cl_store(&self, v: T) {
        self.cell.set(Some(v));
    }
}

/// Typed testbench handle to one declared probe, from
/// `Sim::probe::<T>("scope.name")`. Cloneable; sampling is a cell
/// read, so a handle never disturbs scheduling.
#[derive(Clone)]
pub struct ProbeHandle<T: Copy> {
    path: String,
    layer: String,
    cell: Rc<Cell<Option<T>>>,
}

impl<T: Copy> ProbeHandle<T> {
    #[doc(hidden)]
    pub fn __cl_new(path: String, layer: String, cell: Rc<Cell<Option<T>>>) -> Self {
        ProbeHandle { path, layer, cell }
    }

    /// Last end-of-tick sampled value; `None` until the first tick
    /// with the layer enabled. While the layer is disabled the
    /// value is stale (not re-sampled), never cleared.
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
}
