# Compiler integration (reserved)

This directory is reserved for a future rustc-based front end. Nothing
here is built today; the workspace builds on stable Rust with proc
macros. The layout is arranged so that work can land without
restructuring:

- `crates/ratchet-derive` — summary derivation, body analysis, purity
  checks, and code generation as pure `syn` syntax-tree work, with no
  proc-macro dependency. A compiler driver depends on this crate
  directly.
- `crates/ratchet-macros` — the thin proc-macro shell
  (`#[cl_component]` / `#[cl_impl]` / `#[cl_pure]`) that feeds token
  streams into `ratchet-derive`. A driver replaces this shell, not the
  analysis.
- `crates/ratchet` — runtime, elaborator, and tick simulator. It
  consumes summaries and registration data and makes no
  compiler-internal assumptions, so it should not need changes if
  derivation moves into a driver.

## What a driver would replace

1. **Syntactic derivation → typed derivation.** Today summaries are
   derived from syntax under the §2 call restriction (every effect a
   syntactic field path or interface call); anything unclassifiable is
   rejected. With typed bodies (HIR/MIR), derivation could resolve
   trait methods, generics, and helper calls by type, relaxing the
   canonical-spelling requirement.
2. **Elaboration-time errors → compile-time errors.** Bind checks,
   unique call site, schedule construction, and ambiguity rejection
   currently run when the design is constructed, before the first
   tick. A driver with whole-crate visibility could report them at
   compile time.
3. **Syntactic purity → MIR-level purity.** `#[cl_pure]` checks are
   syntactic (no statics, no interior-mutability types, path-shape
   call targets). A driver could check purity transitively over MIR:
   no writes to statics, no `&mut` escapes, across the whole crate —
   closing the deliberate-circumvention hole (an unannotated
   `mod pure`) that the syntactic version names as its `unsafe`
   boundary (spec §2).

## Options, when the time comes

- **`rustc_private` driver on a pinned nightly** (the Clippy / Prusti
  / Creusot shape): a binary linking rustc internals, no fork to
  maintain, but pinned to one nightly and fragile across upgrades.
  Sufficient for typed derivation and MIR purity.
- **Fork of rustc**: full control (new attributes as language items,
  phase-typed `self` as real types, CL semantics in the compiler),
  at the cost of maintaining patches against upstream. Only worth it
  if the formal direction (spec §12) is taken up in earnest.

Decision deferred until the syntactic version shows where it actually
bites on real models.
