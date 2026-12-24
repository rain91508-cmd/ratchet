# Formal Tier 3 step 4 — spec surface integration

Landed 2026-12-24. A `#[requires]` / `#[ensures]` predicate can
reference a named Lean spec definition:

```rust
#[ensures(ok && lean_spec(
    "RatchetFormalLean.BypassQueue.QueueInvariant", 4, post_state))]
```

## Surface and census validation

- Lowering (`contract.rs::lower_lean_spec_call`): first argument
  is the qualified name as a string literal; remaining arguments
  lower as contract expressions, plus the reserved
  state-snapshot leaves `pre_state` / `post_state`, bound by the
  VC-generation leaf binding table to the semantics snapshot
  terms (they have no SMT leaf form). Predicate position only —
  a value Lean spec is spelled through its Tier 2 `#[spec]`
  equivalent. The reference becomes an `Expr::App` named
  `lean_spec__<qualified name, `.` spelled `__`>` and records
  `lean:<qualified name>` in `specs_used`.
- Census (`leanspec.rs::LeanSpecRegistry`): scans the actual
  `formal-lean` sources for top-level definitions —
  namespace-qualified name, explicit binder names/types, return
  type, body — and hashes signature + body (FNV-1a, mirroring
  the Tier 2 spec mangling). A reference validates only if the
  name exists and the binding table's parameter/return type
  classes match the scanned signature; unknown name, arity, and
  type mismatches refuse by name. A definition whose signature
  shape is outside the scanner's fragment is absent from the
  registry, so references to it refuse by name rather than
  binding to a guessed signature.
- Spec identity in verdicts is `<qualified name>@<hash>`
  (e.g. `RatchetFormalLean.BypassQueue.QueueInvariant@04ae93ce204ad281`).
  `check_identity` re-derives the hash from current sources: a
  mutated definition changes the hash and invalidates a verdict
  recorded under the old identity, naming both hashes
  (mutation control in the test).
- `sva!` properties: the property surface has no application
  node and no Lean discharge for temporal properties yet, so
  `lean_spec(..)` there refuses by name. This is the shape
  boundary, stated rather than silently dropped.

## Discharge paths

- **Lean**: VC generation (`vcgen::VcConfig::lean_spec`) emits
  the reference by qualified name; the generated VC records the
  spec identities it references (`GeneratedVc::lean_specs_used`).
  A reference without a census-validated binding refuses by name.
- **SMT**: where the Lean body is in fragment (leaf parameters
  `Nat`/`Int`/`Bool`; arithmetic, comparisons, boolean
  connectives, literals), `leanspec::lean_spec_smt_form`
  generates the Tier 2 `define-fun` form from the same Lean
  definition — the same object the step-5 translator emits for
  such a spec — registered via
  `Contract::with_lean_spec_smt_form`. Surface literal arguments
  (BV64) coerce to the form's parameter sorts at discharge; a
  non-literal argument that cannot match refuses by name.
  Where no SMT form exists, SMT discharge refuses by name
  naming the spec; nothing is silently abstracted. A Tier 2
  `#[spec]` equivalent can be registered as the form instead,
  under the reference's application name.

## Acceptance gates (measured 2026-12-24)

`crates/ratchet-formal/tests/tier3_specsurface.rs`, solvers
pair-required:

1. **QueueInvariant end-to-end**: ensures referencing
   `RatchetFormalLean.BypassQueue.QueueInvariant` lowered from
   surface text, census-validated (signature
   `(n : Nat) (s : State) : Prop`, identity above), generated
   VC theorem `GeneratedSpecSurface.BypassQueue.enq_queue_invariant_vc`
   committed and byte-compared against regeneration, discharged
   by Lean proof from `enq_vc`, axiom gate extended:
   `[propext, Classical.choice, Quot.sound]`. `lake build`
   green.
2. **SMT form from the same definition**: `queueHasRoom`
   (`count < cap`) generates its `define-fun` form; an enq
   contract whose ensures references the Lean spec discharges
   pair-required proven + non-vacuous (ensures UNSAT/UNSAT).
3. **No SMT form, named refusal**: `QueueInvariant` SMT-form
   generation refuses naming the `State` parameter; SMT
   discharge of the QueueInvariant contract refuses by name
   while the Lean path discharges (gate 1).
4. **Hash-mutation control**: mutated `QueueInvariant` body
   invalidates the recorded identity, naming old and new hash.
5. **Census refusals**: unknown name, arity mismatch, argument
   type mismatch, return mismatch, unbound VC generation,
   `sva!` surface — each refuses naming the construct.

## Verdict record (lean discharge class)

```text
BypassQueueCL.enq (lean-spec ensures): lean-proven (generated VC)
  spec: RatchetFormalLean.BypassQueue.QueueInvariant@04ae93ce204ad281
        (referenced from #[ensures] surface by qualified name)
  vc: generated (GeneratedSpecSurface.BypassQueue.enq_queue_invariant_vc)
  axioms: [propext, Classical.choice, Quot.sound]
  differential: spike trace gate (9,626 cycles); SMT path
        refuses by name (no SMT form for QueueInvariant)
  smt: not discharged for this ensures form (named refusal);
        the corpus enq contract's own smt verdict is unchanged
```

No corpus verdict changes: this is a `lean`-class addition
alongside existing `smt` verdicts, never counted as SMT-proven.

## Trusted base and remaining work

Trusted: the source scanner (signature/body extraction), the
reviewed leaf binding table, the VC generator, and the Lean
kernel. The scanner is deliberately shallow — it does not
elaborate Lean; a definition it misreads fails validation or
VC compilation, never silently binds. Remaining, separable:
value-position Lean specs, `sva!` Lean discharge for temporal
properties, binding tables for further corpus contracts
(corpus instantiation stream), step 7 proof coverage.
