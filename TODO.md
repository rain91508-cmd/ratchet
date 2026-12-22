# Ratchet TODO

Open items, in the order they were logged. Each item states the goal,
the boundary, and what is known about its size. Nothing here is
scheduled; items are taken up on the maintainer's word.

## 1. Interface-only access to subcomponents

Remove direct access to subcomponent member variables. A component
reaches its subcomponents only through interfaces (callee/caller
methods and `bind`); testbench code may still access component
internals directly for checking and observability.

Why: a parent reading a child's field inside an action is an
undeclared cross-component dependency the derived schedule cannot see.
Interface calls carry derived summaries, so every dependency is in
the schedule DAG.

Known size (census against a66fefb): zero existing model rewrites.
Only the top-level compositions hold child handles, both with empty
`#[cl_impl]`; no action body reads a child field today, and every
direct `borrow()` read is testbench. `self.child.borrow()` inside a
CL body is already a compile error via the purity whitelist. What
remains to close:

- Plain-field reads that conflate construct-time config with child
  handles (a handle stored in a plain field, read in an action).
- Embedded plain-struct children whose fields are reached by path.
- A construct-wiring exemption: binding and registration code may
  touch child handles; action bodies may not.

Landing shape: macro-layer check (field-path grammar already
distinguishes own fields) with the rustc driver as backstop, plus
negative tests for each remaining channel. Spec and skill updates:
state the rule where hierarchy is described.

## 2. SystemVerilog generation from CL code

Generate SystemVerilog directly from Ratchet CL code. First step is
an exploration: what restrictions does CL code need so that it lowers
to synthesizable SystemVerilog — i.e. define the synthesizable
subset, and how each restriction is enforced (macro layer, driver,
or elaboration error).

Note: spec §11 records CL→RTL bridging as parked until an RTL spec
exists. This item amends that ruling: the restriction exploration
comes first, and its result decides what the RTL level is.

Questions the exploration must answer:

- Types: `Bits<N>` lowers directly; rules needed for floats, enums
  with payloads, `usize`/plain integers (width truth), `Option<T>`,
  arrays of structs, `Poison<T>`/`uninit`.
- Control flow in `#[once]`/`#[commit]`: loops statically bounded
  and unrollable; early return across interface calls; `match`
  exhaustiveness; division/modulo and other expensive operators.
- Pending slots: valid/consumed bits plus payload register
  (skid-buffer shape); `vis = bypass` as combinational path,
  `vis = pipe` as registered path; refill bubble behavior in RTL.
- Interfaces: derived `rdy` and `try_call` as ready/valid
  handshakes; method return values as output data; unique call site
  as single-driver; arbitration components as explicit arbiters.
- `#[next]` auto-commit as register next-state logic; single writer
  as single procedural assignment; commit blocks as clocked process.
- `#[cl_pure]` helpers as inlined combinational functions; the
  `&mut` single-field form.
- Multi-cycle units, counters, and state machines expressed with
  pending/next/state — what patterns lower, what needs new idioms.
- Reset: generated reset from state defaults as synchronous reset;
  `uninit` fields have no reset value.
- Hierarchy: subcomponents as module instances; interface-only
  access (item 1) is a precondition for clean module boundaries.
- Verification of the generator: equivalence between CL simulation
  and generated SystemVerilog simulation on the stdlib and pipeline
  models, cycle by cycle.

Properties already in Ratchet's favor: elaboration-time fixed-size
storage, no dynamic allocation, derived schedule with ambiguity
rejected, purity enforced, single clock with synchronous reset.
