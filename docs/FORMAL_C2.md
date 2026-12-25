# Formal layer C2 — interface contracts, composition, hierarchy

C2 builds on C1 (`docs/FORMAL_C1.md`, ledger
`docs/FORMAL_C1_LEDGER.md`): callee contracts
(`#[requires]`/`#[ensures]`), assume/guarantee composition at
caller sites, hierarchy encoding for the three wiring tops
C1 refused by name, and retirement (or precise re-naming)
of the C1 seams: caller-field environment inputs,
subcomponent handles, and the StorageManager count
projection. Shape ledger updates land in
`docs/FORMAL_C1_LEDGER.md`; this file is the verdict report,
extended gate by gate.

Standing discipline unchanged: SMT-LIB subprocesses,
two-solver agreement on final verdicts (definite
disagreement is a hard failure), SVA-style surface primary,
zero new external dependencies, Int-sorted count-like state,
unsupported forms refuse by name, differential gate before
proof at every layer, negative controls per discharge
class, solver-absent = explicit skip-with-lines
(`RATCHET_FORMAL_REQUIRE_SOLVERS=1` makes absence failure).

## Gate S — solver-selection configuration

Public API in `ratchet-formal::solver` (re-exported at the
crate root): `SolverConfig { engines, timeout, policy }`,
`EngineKind::{Z3, Cvc5, Bitwuzla}`, `EngineConfig`,
`AgreementPolicy::{PairRequired, SingleEngine}`,
`QueryNeeds`, `EngineCapabilities`.

- Default is exactly the C1 discipline: z3 + cvc5,
  pair-required, 120 s per-query timeout. No verdict-policy
  change unless the user configures it.
- Selection: `RATCHET_FORMAL_SOLVERS=z3,cvc5` (comma list)
  or the programmatic builder. Program paths:
  `RATCHET_FORMAL_Z3` / `RATCHET_FORMAL_CVC5` /
  `RATCHET_FORMAL_BITWUZLA` remain path overrides; setting a
  path alone never changes selection (existing invocations,
  including ones that set `RATCHET_FORMAL_BITWUZLA`, keep
  the pair). Timeout: `RATCHET_FORMAL_SOLVER_TIMEOUT_SECS`.
  Agreement: `RATCHET_FORMAL_AGREEMENT=pair|single`.
  Malformed selection (unknown engine, duplicate, empty,
  one engine without explicit `single`, `single` with two
  engines, non-numeric timeout) refuses by name — never a
  silent fallback or silent weakening to single-engine.
- Capability gate: each configured engine is probed at
  startup (`SolverConfig::validate`) and before discharge
  (`SolverConfig::check`) on representative SAT + UNSAT
  queries per needed logic (QF_BV, QF_LIA, mixed
  QF_AUFBVLIA), emitted through the same SMT-LIB path as
  real queries. A present-but-incapable engine is a named
  error before discharge, never an `Unknown` mid-proof.
  Probe results are cached per engine program per process.
  Absent engines keep the skip discipline (`Unknown`
  result + SKIP lines; required-solvers mode fails).
- Bitwuzla (0.9.1, `--produce-models`): **supported for
  BV-only query sets**. Representative verdict set passes
  (BV SAT + UNSAT, agreeing with z3 in a bitwuzla+z3 pair).
  It refuses QF_LIA and the mixed logic
  (`unsupported logic 'QF_LIA'`), so it is
  **named-unsupported for Int-sorted discharge**: pairing
  it for a query with Int-sorted count state is a named
  configuration error from the capability gate. Usable
  configurations: single-engine BV, or BV pair with
  z3/cvc5. Int-sorted discharge stays z3/cvc5.
- Legacy entry points (`check_both`, `solver_gate`,
  `solvers_available`) are the env-read config; under an
  explicitly configured single engine, `check_both`'s
  second result is `Unknown` naming the single-engine
  policy, so a single-engine verdict cannot be mistaken
  for a pair verdict.
- Tests: `crates/ratchet-formal/tests/solver_config.rs`
  (6 tests: default pair, path-override compatibility,
  selection/policy parsing, malformed-config refusals,
  pair + single verdicts, bitwuzla BV verdicts + QF_LIA
  capability refusal by name).

## G1 — contract surface + assume/guarantee composition

Surface: `#[requires(pred)]` / `#[ensures(pred)]` on
`#[callee]` methods inside `#[cl_impl]`. Existing-crate
changes, named: `ratchet-macros` gains the two attribute
proc-macros; `ratchet-derive` census-validates and strips
them in `expand_impl` (leaf roots must be method arguments,
`ret`/`result`, `ok` in ensures only, `self`, `old(..)` /
`post(..)`, or const parameters; contract on a non-callee
is a compile error); `ratchet` re-exports them. The formal
crate reads them from source text and re-validates against
the encoded leaf census. Combinator form:
`ratchet_formal::contract::Contract` over abstract leaves
(`arg:<name>`, `ret`, `ok`, `pre:<leaf>`, `post:<leaf>`;
bare `self.` leaf is `pre:`). No `sva!` contract spelling:
contracts are method predicates, not temporal properties,
so the attribute + combinator forms are the natural
surface (judgment call).

Fragment: literals, arg/ret/ok leaves, `self.` state
leaves incl. pending `valid()`/`consumed()`/payload, batch
`len()` (Int-sorted occupancy), family `self.f[idx].valid()`
(per-index), casts to integer types, `!`/`-`, `&&`/`||`,
comparisons (sign-aware), `+`/`-`/`*`. Division, other
calls, dynamic indices, unknown leaves, `ok` in requires,
and contracts on non-callee methods refuse by name.

Composition theorem (exact form). Callee `M`, contract
`(R, E)`, invariant `I`:

- Callee side proves over one tick with `M` called once
  and no other external callee called:
  `I ∧ auto-invariant ∧ called ∧ R(pre,arg) ⇒
  E(pre,post,arg,ret,ok)`, where `pre`/`post` are
  call-point snapshots at `M`'s schedule point and `ok`
  is the derived readiness formula there (legality
  `called ⇒ ok` is a tick constraint).
- Caller side at a site attempting under condition `C`
  with argument `a`: the arg-only part of `R` is
  discharged at the site (`C ⇒ R_arg(a)` is an obligation
  in the caller discharge); state-mentioning conjuncts of
  `R` are a named residue the caller cannot discharge
  from its own encoding. When `R` is discharged (residue
  empty or separately established), the caller may assume
  the caller-visible projection of `E` — conjuncts over
  `arg`/`ret`/`ok` only, conditioned on the attempt.
  State conjuncts of `E` are dropped from the projection
  and named. A wrong contract at a site (arg/ret shape
  mismatch) refuses by name.
- Trusted base: the encoder (tick semantics, call-point
  snapshots, derived readiness), summary derivation
  behind the schedule, and solver-pair agreement. The
  differential gate is the encoder evidence; contracts do
  not verify the encoder.

Non-vacuity per contract: cover (`R` reachable with `M`
called within a 4-tick unroll from init) and ensures
non-trivial (`R ∧ I ∧ ¬E` satisfiable with
pre/post/ret/ok abstracted) are the vacuity legs;
requires-violable (`I ∧ ¬R` satisfiable) distinguishes a
restrictive precondition from an invariant-implied one
(`requires(true)` is not vacuous when ensures is
non-trivial and reachable).

Corpus contracts discharged (both solvers, all proven +
non-vacuous; ensures legs 0.02–0.07 s per solver):
BypassQueueCL enq/deq, PipeValidCL enq/deq, PipeReadyCL
enq/deq, CcFifoCL enq (PendingBatch occupancy contract:
`push_batch.len() < 1 ⇒ post len = pre len + 1`,
Int-sorted), ArbiterCL recv (family contract, 4 per-index
legs), IncrStage recv_req (`ok` characterization).
Assume/guarantee: synthetic Producer→Consumer pair —
caller assert obligation SAT under caller-environment,
proven under the contract with requires discharged at the
site; corpus IncrStage.send → BypassQueueCL.enq site —
requires residue `count < N` named (caller cannot
discharge callee state), post-state ensures conjunct
dropped from the projection, IncrStage overflow remains
genuinely reachable. Negative controls: broken contract
`ensures(!ok)` SAT both solvers + witness simulator
re-drive (cycle 0 enq accepted, ensures violated);
vacuous `requires(false)` caught by cover, vacuous
`ensures(true)` caught by non-triviality; wrong contract
at a site refused by name.

## G2 — hierarchy encoding (bind-graph flattening)

Choice, recorded: exact flattening, not contract
abstraction in the encoding. A top with `CompHandle`
subcomponent fields merges subcomponent fields/methods
under `instance.` names (per-instance generic
substitution from the handle type, e.g. queue depth 2 in
the pipeline vs 4 in the standalone corpus), parses the
`bind()` graph from `construct()`, and resolves each
internal caller site exactly to the bound callee body
under its derived readiness at the call point (`try_call`
executes under attempt ∧ ok and returns `Some(ret)` iff
ok; `call` constrains attempt ⇒ ok; `rdy()` is the
legality formula). Summary touches expand through bound
calls, so vis edges order caller actions against callee
readers over the union schedule. A top caller field used
by a top method is an internal bound site; one no top
method touches is the forwarded external interface.
Contracts compose at the proof level (G1/G3); the
encoding itself loses nothing. One hierarchy level:
nested hierarchy, formal attributes on a subcomponent
struct, dynamic-index family bound sites, and forwarded
family interfaces refuse by name. A broken bind
(nonexistent callee, arg/ret shape mismatch, family
mismatch, double bind) refuses by name.

Differential gate before proof, encoded tick vs simulator
in schedule order: TopCL 1600 cycles (random send
attempts), BufferValidReadyCL 1600 cycles (random
enq/deq/peek), TopPipelineCL 40 cycles at the demo
program (retires 14, final r3 = 9; schedule
execute → fetch → decode → status). The differential
caught and fixed a pre-existing encoder defect:
unit-variant enum equality compared placeholder scalars
(every variant equal), so fetch halted on the first
instruction; composite equality now compares all leaves
including `.tag`.

Census: 55/56 corpus components encode; only
FpDivSqrtCL refuses (data-dependent loop). Discharge at
the corpus specialization, BMC-6 over all obligation
classes, both solvers: TopCL clean (z3 0.17 s, cvc5
0.61 s), BufferValidReadyCL clean (0.07/0.08 s),
TopPipelineCL clean (0.18/4.58 s, Halt imem). State /
step sizes: TopCL 30/52, BufferValidReadyCL 6/15,
TopPipelineCL 283/556. Caller-environment inputs are
gone inside the tops: the only inputs are the forwarded
interfaces (`send_called`; `enq/deq/peek`; `status_called`).

## G3 — seams retired / re-named

Caller-environment seam. Contracts now annotate SinkCL.recv
and RetireSinkCL.recv (`requires(count < 64) ensures(ok)`),
FetchCL.redirect (`requires(true) ensures(ok)`, under the
inductive redir-coherence invariant
`redir.valid ⇒ redir.consumed`, base+step proven), and the
generic readiness contracts NormalQueueCL.enq/deq and
PipeQueueCL.deq (`ok` characterizations). All discharge
proven + non-vacuous, both solvers, ensures legs
0.02–0.09 s per solver. (Cover depth is adaptive
1/2/4 ticks: log-array sinks timed out on the 4-tick
cover under load while the 1-tick cover is immediate.)

Packet provenance (the Execute oob chain): the generic
queue cannot state payload-field predicates in the
attribute surface, so the DecPkt specialization carries
combinator contracts — enq `requires` register fields
< 8 ∧ latency ≥ 1, deq `ensures(!ok ∨ ret in range)` —
discharged under a provenance invariant (count/head/tail
bounds, ring relation, occupied entries initialized and
in range, push/pop/bypass slot coherence) whose base and
step (conditional on the enq site requires) both prove
UNSAT/UNSAT. ExecuteCL re-discharged per obligation class
under the deq/retire/redirect site contracts plus its
cur-slot provenance invariant:

| class | caller-env | under contracts |
|---|---|---|
| assert | SAT | **proven** |
| oob | SAT | **proven** |
| slot-lifecycle | — | **proven** |
| div-zero | SAT | SAT (genuine: no contract bounds register values) |
| overflow | SAT | SAT (genuine, same reason) |

Named residues: retire site `pre:count < 64` (sink log
capacity, below); the enq packet-range requires is
Decode's site obligation, whose own provenance chain
(Fetch imem → fd_queue → Decode) is not yet formalized as
contracts — the flattened TopPipeline encoding (G2,
BMC-6 clean + demo differential) is the exact-composition
evidence covering it concretely. Div-zero/overflow are
program-level properties, not interface properties.

Sink log capacity, precisely: BMC-6 clean both solvers;
`count ≤ 64` base+step prove but safety is SAT (the 65th
receive writes `log[64]`), so the seam is exactly the
recv `requires(count < 64)` caller obligation. In the
flattened pipeline the program retires ≤ 16, but no
inductive count bound is claimed.

StorageManager: loop-bound tightening landed — counter
loops whose limit is a cap-bounded drain count
(`0 ≤ count ≤ batch cap`, from SSA bounds analysis over
ite/add structure + batch occupancy caps; limit mutated
in body falls back to the unproven cap) unroll to real
trip counts instead of the generic 64. Full step
126,936 → 2,679 assignments; the `loop-bound` obligation
class is retired; remaining classes
assert/batch-full/guard-overflow/oob/option-unwrap/overflow. Simulation
relation to the count projection: `free = free_count`,
`cnt = count[0]`, pending batch occupancies =
pa/pp/ppop/prel/pclear/preset; projection invariant
counterpart `free_count + count[0] = 4 ∧ both ≤ 4` has
proven base, but its step and BMC-3 over all obligations
are **Unknown on both solvers at 30 s timeout** under
load — tabled with measured evidence, not green. The
seam is re-named, not retired: discharge over the full
encoding is now query-feasible in size (2,679-step) but
not yet solver-feasible at these timeouts; the projection
proofs stand as projection proofs. This reprices the SM
seam (invariant strengthening / longer timeouts / Int
count abstraction inside the full encoding), it does not
kill C2.

## G4 — verdict

C2 is complete at its gates: solver-selection config
(Gate S), contract surface + assume/guarantee composition
(G1), hierarchy encoding (G2), seam retirement/re-naming
(G3). Coverage summary:

| Surface | Verdict |
|---|---|
| Corpus census | 55/56 encode; FpDivSqrtCL refused by name (data-dependent loop) |
| Solver config | pair-required default; single-engine explicit; bitwuzla BV-only, named-unsupported for Int; capability gate at startup |
| Contracts discharged | BypassQueue/PipeValid/PipeReady enq+deq, CcFifo batch enq, Arbiter family recv (4 legs), IncrStage recv_req, Sink/RetireSink recv, Fetch redirect, NormalQueue/PipeQueue readiness, DecPkt packet provenance enq/deq — all proven + non-vacuous, both solvers |
| Composition | Producer→Consumer assume/guarantee proven; Execute assert/oob/slot-lifecycle proven under site contracts; residues named exactly |
| Hierarchy | TopCL/BufferValidReadyCL/TopPipelineCL exact flattening, differentials 1600/1600/40 cycles, BMC-6 clean both solvers |
| Negative controls | broken contract SAT + simulator re-drive; vacuous requires/ensures caught; wrong contract at site refused; broken bind refused (nonexistent + shape mismatch) |

Solver numbers (per solver, this machine under load):
contract ensures legs 0.02–0.15 s; hierarchy BMC-6
TopCL 0.17/0.61 s, BufferValidReady 0.07/0.08 s,
TopPipeline 0.18/4.58 s (z3/cvc5). Unknowns tabled, never
green: StorageManager full-encoding invariant step and
BMC-3 (both solvers, 30 s timeout).

Kill-criteria assessment: none triggered. Composition
needed no summary/grammar changes breaking derivation
(contract leaves ride the existing census; call-point
snapshots are encoder records). Hierarchy composition
did not explode (largest top step 556, BMC-6 ≤ 4.6 s).
The SM step was intractable at 126,936 assignments and
is 2,679 after loop-bound tightening, but discharge
still times out — that thread stops at the measured
seam, as priced.

Judgment calls, consolidated: exact flattening over
contract abstraction in the hierarchy encoding (contracts
compose at proof level); caller projection drops
state-mentioning ensures conjuncts and names
state-mentioning requires conjuncts as residue rather
than assuming them; non-vacuity = cover + ensures
non-trivial (requires(true) is not vacuous); one
hierarchy level, dynamic family bound sites and
forwarded family interfaces refused; no `sva!` contract
spelling (method predicates, not temporal properties);
specialization contracts via combinator form where the
generic surface cannot state payload fields; adaptive
cover depth 1/2/4; existing-crate changes named
(ratchet-macros proc-macros, ratchet-derive census
validation + strip, ratchet re-export).

Repricing: C3 (SV refinement/emission) now has exact
hierarchy encodings and interface contracts to refine
against; the main new cost driver is the forwarded
interface + bound-site schedule correspondence, not
composition. C4 (schedule theorem) is unchanged in
scope; the derived-schedule trusted base is now
explicitly named in the composition theorem. The SM
seam reprices separately: invariant strengthening for
the linked-list state, longer solver timeouts, or an
Int count abstraction inside the full encoding — each
cheaper than the pre-tightening 127k-step problem.

Open items: Decode provenance chain as contracts
(Fetch imem → fd_queue → Decode enq requires); sink log
capacity inductive bound in the flattened pipeline;
SM full-encoding discharge; FpDivSqrtCL data-dependent
loop; nested hierarchy.

## Re-verification addendum (2026-12-22, encoder macro-scan fix)

Re-run under the fixed encoder (see the census in the
`docs/FORMAL_C1.md` addendum: only `TopPipelineCL`'s
schedule DAG changed; every transition system, contract,
caller site, and method summary is byte-identical, so
every C2 discharge query is the same query). Results
reproduce verdict-for-verdict: all corpus contracts
proven + non-vacuous on both solvers (ensures, cover,
violable, non-trivial legs); assume/guarantee composition
and the `IncrStage.send` site residue unchanged; broken
and vacuous contract negative controls unchanged,
including witness simulator re-drive. Hierarchy:
differentials reproduce; BMC-6 clean on both solvers --
`TopCL` 0.10/0.41 s, `BufferValidReadyCL` 0.02/0.04 s,
`TopPipelineCL` 0.16/2.66 s (z3/cvc5). ExecuteCL under
site contracts: assert/oob/slot-lifecycle proven,
div-zero/overflow genuine SAT, exactly as tabled above.
StorageManager seam unchanged: invariant base proven,
step Unknown on both solvers at 30 s, BMC-3 Unknown on
both solvers. No verdict changed; the macro-scan
asterisk on the C2 verdicts is retired.

## Tier 1 spec reuse addendum (2026-12-23)

`#[spec]` pure predicate helpers (bool return only,
scalar/bool parameters, single predicate-expression body)
are callable from `#[requires]`/`#[ensures]`, invariant,
and property predicates, expanded at census time into the
existing contract fragment. Semantics is substitution:
parameters bind to call-site argument expressions (lowered
in the call-site census, phase, and `ok` permission,
sort-checked against declared parameter types); free
`self.`/`ok`/`ret`/`old(..)`/`post(..)` leaves in the body
bind at the call site. A body capturing a method argument
by name refuses by name (pass it as a parameter).
Recursion (direct/mutual) and expansion depth over the
named cap (16) refuse by name; after expansion the
existing fragment validation runs unchanged, so an
out-of-fragment body (division, non-spec calls, dynamic
index) refuses at the use site naming the spec. Wrong
arity/type and unknown spec names refuse by name.
Value-returning specs are Tier 2 and refuse by name at
definition. The combinator form gains
`spec::SpecPredicate::call(..)`, the same substitution
over abstract leaves. In `sva!`, specs are declared
in-block (`spec name(params) = <prop>;`) because the macro
cannot see `#[spec]` functions elsewhere in the crate;
expansion semantics (substitution, cycle/depth refusal,
census validation of substituted leaves) are the same.

Corpus contracts rewritten via specs: BypassQueueCL
enq/deq (`queue_has_room`, `queue_nonempty`), CcFifoCL enq
(`fifo_has_room`, `batch_has_room`, `batch_grew`), ArbiterCL
recv (`index_in_range`, `slot_free`). Differential gate:
spec-expanded contracts and transition steps byte-identical
to the hand-inlined source text for all three
(`spec_corpus_differential_byte_identical`). Negative
controls, hygiene (old/post/ok call-site binding, nested
specs, parameter shadowing), invariant and `sva!` expansion,
and combinator substitution are pinned in
`crates/ratchet-formal/tests/spec_tier1.rs` (6 tests).
No verdict changes: expansion is encoding-identical by
construction and by differential.

## Tier 2 spec definitions + bounded quantification addendum (2026-12-23)

Components 1-2 of the Tier 2 plan (ghost state, value
specs, division, totality, axioms remain separate rulings).

**Named spec definitions.** A closed `#[spec]` — body roots
only its parameters, other specs, and const parameters —
is now a formal object: the body lowers once over
parameter variables and registers as a `FunDef`, emitted
as SMT-LIB `define-fun` on every discharge query that
references it; call sites are `Expr::App` over the
argument expressions, so substitution, renaming, and
caller-projection classification see call-site leaves
through the argument list. Definition names are mangled
`spec__<source>__<body-hash>` (FNV-1a over params+body),
so same-named specs with different bodies (different
specializations, Int- vs BV-bound batch parameters) never
collide in one query. A spec whose body captures
call-site leaves (`self.`/`ok`/`ret`/`old(..)`/`post(..)`,
or an enclosing bound variable) keeps the Tier 1
expansion form, byte-identical to hand-inlined. Spec
identity is named in verdicts: `Contract.specs_used`,
`ContractProof.specs_used`, and the proof summary
(`specs [queue_has_room]`). The combinator form mirrors
this: `SpecPredicate::call` is a named application,
`fun_def()` the definition, `expand()` the Tier 1 form.
Invariant/property/`sva!` predicates keep expansion (the
Prop AST has no application node).

Differential re-gate (encoding form changed, verdicts
must not move): define-fun form vs expansion form agree
under both solvers (xor UNSAT) for every corpus contract
predicate; expanded-back contracts byte-identical to
hand-inlined (Tier 1 differential, re-gated). Solver
measurement: discharge legs 0.02-0.06 s per solver, same
band as the Tier 1 expansion form — define-fun sharing
introduces no Unknowns, so no expansion+CSE fallback.
Encoding diff over the 56-entry corpus: define-fun form
appears exactly on BypassQueueCL/CcFifoCL/ArbiterCL
contracts (plus TopCL/TopPipelineCL through hierarchy
flattening); every other contract is application-free
and unchanged. Census unchanged 55/56.

**Bounded quantification.** `forall(i, lo..hi, pred)` /
`exists(i, lo..hi, pred)` (also `lo..=hi`) in
requires/ensures, invariant/property predicates, and
`sva!`. Contract ranges are const (literals, const
parameters, casts, `+`/`-`/`*` of consts); property/`sva!`
ranges are integer literals only (no census consts
there). Unrolling at census/parse time keeps encoding in
the QF logics. The bound variable is an unsigned literal
per element; it may index family leaves
(`self.req[i].valid()`, `req[i].valid`) and appear in
comparisons (constant-folded in property surfaces).
Hygiene: shadowing a spec parameter, enclosing bound
variable, method argument, family index, const
parameter, spec name, or contract leaf root refuses by
name; dynamic range bounds and range size over the
named cap (1024) refuse by name. Empty range: forall
true, exists false. Composition: quantified conjuncts
classify per unrolled instance — arg/ret/ok-only
instances project to the caller; state-mentioning
instances are named residue (requires) / dropped-and-
named (ensures), one per element. Non-vacuity legs are
unchanged per use site.

ArbiterCL recv is rewritten with a quantified frame
ensures: every other request slot's valid/consumed is
unchanged, `forall(i, 0..N, ...)`. Verdict identical to
the pre-quantification contract (4 per-index legs,
proven + non-vacuous, both solvers); planted frame
mutation SATs on all legs. Negative controls also pin:
planted spec-definition mutation (`batch_grew` +2) SAT,
planted quantified invariant broken at one index SAT
(BMC + concrete evaluator), dynamic/shadowed/cap/unbound
refusals by name in contract and invariant surfaces,
quantified projection/residue naming at a caller site.
Gates: `crates/ratchet-formal/tests/spec_tier2.rs`
(9 tests). No verdict moves: corpus contract discharge
reproduces proven + non-vacuous on both solvers.

## Tier 2 ghost state + value specs / guarded division addendum (2026-12-23)

**Ghost state.** `#[ghost(default = <expr>)] pub hist: i64`
declares a history field; `ghost!(self.hist = <expr>);`
(also `+=`/`-=`/`*=`, whole-field target only) updates it
at a named schedule point in a `#[callee]`/`#[once]`/
`#[commit]` body. Binding is by textual program point: the
update executes under its enclosing control-flow condition
and the action's called/attempt condition, the RHS reads
the SSA values current at that point (pre-update ghost,
state/pending as of that schedule position, locals,
arguments), and the write is visible to later ghost
updates in the same tick and to the post-call snapshot. A
bare ghost leaf in a contract ensures is the call-point
value, `post(self.hist)` the after-body value; in an
invariant/property it is the tick-boundary value. The RHS
is pure (interface calls and slot mutations inside
`ghost!` refuse by name) and charges no schedule touches:
ghost is a sink, like a probe expression.

Ghost is a real Rust field, so the simulator tracks it
concretely and the test harness can read it; reset
restores the default. Model code reading or writing ghost
outside `ghost!` is an error by name at every layer
(derive field-class touch assertion, elaboration summary
backstop, formal encoder, SV emitter). Ghost is excluded
from SV emission (byte-identical with/without, asserted),
FST, and KDB signal sets; the design snapshot names it
with class `#[ghost]` and no trace definitions. The
formal encoder carries it as an extra boundary state leaf
with init = declared default and update constraints from
each `ghost!` point. Composition is callee-private: a
ghost ensures conjunct is dropped-and-named
(`ghost-private ensures: ...`) at a caller site, a ghost
requires conjunct is named residue
(`ghost-private requires: ...`); the caller can neither
assume nor discharge ghost facts. Monitor/refinement
binding of a ghost leaf refuses by name (no SV
counterpart).

Corpus demonstration: `BypassQueueCL` gains
`#[ghost(default = 0)] hist: i64`, incremented on accepted
enqueue, decremented on accepted dequeue; enq/deq ensures
gain `post(self.hist) == self.hist +/- 1`. The history
invariant `hist == count + (accepted uncommitted enq) -
(accepted uncommitted deq)` (a bypassed pair nets zero)
is proven inductive (base + step UNSAT, both solvers)
and by BMC to depth 8; enq/deq contracts discharge
proven + non-vacuous with the ghost conjuncts. Simulator
differential: 1,280 cycles of concrete ghost replay agree
with the encoding; planted ghost-update divergence
(`+= 2`) is caught by the invariant step (SAT) and a
planted ensures divergence does not discharge. Encoding
diff over the 56 corpus entries: exactly BypassQueueCL
and its hierarchy tops TopCL/TopPipelineCL change (one
added state leaf each: 18->19, 30->31, 283->284); every
other entry is hash-identical. Census unchanged 55/56,
FpDivSqrtCL the only refusal.

**Value specs.** `#[spec]` helpers may return an integer
type in addition to `bool`. A closed value spec is a
named `define-fun` with BV/Int return sort (`Expr::App`
carries its return sort); a captured-leaf value spec
expands. Callable in contract, invariant, and `sva!`
arithmetic: property predicates gain arithmetic
comparisons (`hist == count`, `room(count, cap) >= 1`)
with a typed context carrying the spec's declared
signedness/width. Sort misuse refuses by name (value spec
as bare predicate, predicate spec as value, bool/int
equality). Define-fun vs expansion agreement is xor-UNSAT
on both solvers. The corpus demonstration adds
`queue_room(count, cap) -> u32` to the BypassQueueCL enq
ensures (`queue_room(self.count, N as u32) >= 1`).

**Guarded division.** `/` and `%` are admitted in
contract/spec predicates only (model-body rules
unchanged), with Rust truncation semantics: quotient
truncates toward zero, remainder takes the dividend's
sign. Admission: a const nonzero divisor; a denominator
guarded nonzero by the enclosing predicate (a nonzero
test as a `&&` conjunct, or a zero test as a `||`
disjunct — the totalized value at zero is masked by the
guard, sound under negation); otherwise a named guard
obligation `!(denom == 0)` returned with the predicate.
Requires obligations project to the caller when they
mention only arg/ret/ok and are named residue
(`division guard: ...`) otherwise; ensures obligations
are never assumed — discharge proves each as a leg.
Spec-body obligations bubble to the use site after
parameter substitution (a syntactic guard at the use site
discharges them); quantified bodies collect per unrolled
instance. Signed `INT_MIN / -1` raises a second named
obligation; the const form refuses by name. Const zero
divisors refuse by name. In property/invariant/`sva!`
predicates, which have no obligation channel, a dynamic
denominator must be syntactically guarded in the same
predicate or refuses by name; signed `INT_MIN / -1` there
wraps in BV (named totalization).

Encoding: BV uses `bvsdiv`/`bvsrem` (signed) or
`bvudiv`/`bvurem` (unsigned), which already truncate.
SMT-LIB Int `div`/`mod` are Euclidean, so Int truncation
is encoded explicitly over absolute values
(`q = sign * (|a| div |b|)`, `r = a - q*b`); queries
carrying Int division/remainder or variable-variable
multiplication upgrade to the nonlinear logics
(`QF_NIA`/`QF_AUFBVNIA`). Negative Int literals are
spelled `(- n)`. Directed differential vs Rust concrete
evaluation covers negative operands in BV and Int sorts;
the guard obligation excludes the division-by-zero
totalization from every proof.

Gates: `crates/ratchet-formal/tests/spec_tier2_ghost_value.rs`
(12 tests, solvers-required), simulator ghost test,
derive ghost error test, driver fixtures `clean-ghost`
(accept) / `ghost-wiring` (reject). Totality and axioms
remain later Tier 2 components.


## Tier 2 totality class + axiom surface addendum (2026-12-23)

Totality: `#[never_panics]` on callee/once/commit
actions is a contract verdict leg over per-action fault
attribution (every obligation class the action raises,
inlined helpers and bound callees included, guard
evaluation charged conservatively to the containing
action). The action's own call legality is excluded from
its query, so call readiness is proved; a callee called
while not ready does not run and the fault charges to
the caller as `call-fault`. `#[total]` adds the
bounded-loop census (const for-range, fixed iterator
cap, proven counter bound, concrete unroll/break;
census listed in the verdict). This is not a general
termination prover: unbounded/data-dependent/dynamic/
unproven-counter loops in a total body refuse by name,
including through bound-callee inlining; the
FpDivSqrtCL normalization-loop shape is the exemplar
refusal. Composition: caller assumes callee
never_panics only conditional on requires (argument part
discharged at site, state part named residue), listed in
the verdict; never_panics alone does not prove readiness.
Internal bound-callee markers in hierarchy tops discharge
at their own component encoding (in-top discharge
refuses by name; faults charge to the containing action).

Axioms: `#[axiom]` / `#[axiom(name = "...")]` callee
contracts assume ensures without discharge, opt-in only,
default off. Every dependent verdict lists the axiom
(unconditional `axioms [...]` in contract and caller
summaries; verdict `assumed (axiom [...]; ensures not
discharged)`, never proven); ensures and its division
guards are named not-run; cover/requires-violable/
ensures-nontrivial still run. Axiom + never_panics on one
method, and axiom + a second proven contract on one
method, both list both parts with the proven part
discharged. Corpus use: none — demonstration is a
blackbox/FFI-shaped fixture only, scan-asserted that no
corpus contract carries an axiom.

Corpus demonstration verdicts old -> new: BypassQueueCL
enq/deq, PipeValidCL enq/deq, CcFifoCL enq ensures-proven
-> total proven (never-panics UNSAT both solvers,
bounded-loop census listed); PipeReadyCL enq/deq
ensures-proven -> proven incl. never-panics. Hierarchy
tops (TopCL, BufferValidReadyCL, TopPipelineCL) carry
the markers through flattening. IncrStage is deliberately
unmarked: its overflow shape, marked in a fixture, FAILS
never_panics SAT both solvers with witness
`req.payload = u64::MAX`, re-driven through the encoding
(overflow violation) and the simulator (genuine overflow
panic). Planted assert/div-zero FAILs under weak requires
and discharges under the guarding requires.

Encoder defect found by the totality probe and fixed:
the signed add/sub/mul overflow obligation's lower bound
was `-2^width` instead of `MIN`, so signed underflow
below `MIN` never fired (e.g. `i64::MIN - 1` discharged
clean). The bound is now `MIN` sign-extended; regression
fixture FAILs never_panics with witness `x = i64::MIN`.
Encoding diff over the 56-entry corpus is exactly 9
lines: shape changes only on the 7 demonstration
components/tops; contract-predicate changes only on
TopCL/TopPipelineCL (hierarchy rename of ghost/div-guard
leaves, consistency fix); transition-system obligation
changes only where the signed-overflow bound occurs
(BypassQueueCL, TopCL, TopPipelineCL, ExecuteCL,
SerDivCL). Sites, method summaries, state and step
counts unchanged on all 56; census unchanged 55/56
encode, FpDivSqrtCL the only refusal.

Gates: `crates/ratchet-formal/tests/spec_tier2_totality_axiom.rs`
(9 tests, solvers-required, pair-required), derive marker
validation test, driver fixture `clean-totality-axiom`
(accept). Refusals by name: totality marker on pure
helper / with arguments / duplicated; axiom on non-callee
/ without ensures / bad listing name; total body with
unbounded loop; action-only marker assumed at a caller
site; internal bound-callee discharge inside a hierarchy
top.

## Termination variant addendum (2026-12-25)

`#[total(variant = <expr>)]` is the termination form of
`#[total]`: on a callee/once/commit action it is
never-panics plus, for each data-dependent or
unproven-counter loop in the body, a per-iteration
obligation that the variant expression -- evaluated in
the loop's local environment before and after the body,
on every path that takes the iteration and does not
break/return -- strictly decreases and stays bounded
below (signed variants stay >= 0; unsigned variants are
bounded below by construction). The obligation class is
`termination-variant`, attributed to the containing
action and discharged pair-required as its own verdict
leg alongside never-panics. The bounded-unroll
loop-bound obligation stands alongside it and must also
discharge: a variant whose loop can exceed the unroll
cap is not proven (differential fixture: decrease UNSAT,
loop-bound SAT), so a variant never licenses silent
truncation. The census records `variant: while ...`
entries in place of `unbounded:` for variant-covered
loops; bare `#[total]` refusal is unchanged.

The variant form is also allowed on a pure/free helper,
marking its data-dependent loops only (no contract, no
never-panics claim); the innermost marked context wins
when helpers inline into a total action. A variant must
be a scalar integer of stable type across the iteration,
must evaluate in each covered loop's environment, and a
declared variant that no data-dependent loop consumed
refuses at discharge by name. Variant arithmetic is
specification: its own faults are not charged.

Fixture: FpDivSqrtCL's normalization helper marked
`#[total(variant = if sig < 8 { 8 - sig } else { 0 })]`
(corpus specialization MAN=3) with the engine marked
`#[total]` encodes and its variant legs discharge
pair-required; the engine's full never-panics remains
the C1 safety surface and is not claimed by this
fixture (sliced safety form, 227 assignments, UNSAT
both engines). The counter shape `x - 1` under `x > 0`
discharges syntactically at encode time (assumption
simplification over the iteration condition); other
shapes carry the solver obligation. Mutations:
non-decreasing variant and signed
variant crossing below zero both SAT pair-required.
Gates: `totality_variant_decrease_bounded_and_mutations`
in `crates/ratchet-formal/tests/spec_tier2_totality_axiom.rs`,
derive marker validation (variant form accepted on
actions and pure helpers, malformed argument refused).

## StorageManager seam closed (2026-12-23)

The tabled Unknown above is retired. Diagnosis first:
the count invariant alone is not inductive over arbitrary
boundary state (concrete counterexamples: pending request
with foreign tid, incoherent clear/reset chain,
over-queued release+pop), and the full step query
(2,580 assignments after the encoder fix below) is
solver-hard even cone-of-influence sliced (1,237
assignments for next free/count) because BV64 dynamic-index
muxes and loop unrolls survive slicing. Single-pending-
batch ablations are Unknown at 10 s unsimplified and
instant with constant propagation, which priced the fix:
decomposition, not timeout.

Encoder defect found and fixed on the way: syn parses a
bare `None` pattern (and bare unit-variant names) as an
identifier binding, so `None => ..` match arms encoded
unconditional and every later arm dead; linked-list walks
of the StorageManager shape (`reachable`/`count_entries`)
encoded as no-ops, and squash commit was inert. Match
guard fallthrough had the same shape (remaining condition
excluded the pattern alone). Encoding diff over 56 corpus
+ StorageManager fixture: DecodeCL, ExecuteCL,
TopPipelineCL, SerDivCL, StorageManager change (steps
shrink); other 52 byte-identical. Regression fixture
`encoder_bare_none_pattern_and_guard_fallthrough`.

New discharge machinery: `Expr::simplify` (substitution +
constant folding) and `prove_step_sliced` /
`prove_safety_sliced` (cone-of-influence slice + constant
propagation over case constants, clause-group goals,
named environment assumptions), differentially gated
against full unrolled `prove_invariant` on FetchCL with a
planted-goal SAT control.

StorageManager verdict (DEPTH=4, one thread, FTQ mode,
unit caps; both solvers pair-required, 30 s timeout):
strengthened boundary invariant proven clause-group by
clause-group — count, pending protocol, exact thread/free
chain lengths with partition and tail coherence,
reservation order — base at init, boot tick establishes
the chain invariant, alloc/push occupancy case split
where symbolic occupancy is solver-hard (chain step:
z3 UNSAT ~59 s / cvc5 Unknown at 60 s symbolic, seconds
per case). Safety proven per obligation class
(assert/batch-full/guard-overflow/oob/option-unwrap/
overflow; oob/overflow occupancy-split). Non-vacuity by
reachable-state clause evaluation; negative controls:
dropping the destructive-availability environment
assumption and dropping the chain clauses are each SAT
with witness on both solvers.

Named caller protocol (every verdict modulo exactly
this): tid arguments name the single thread, index
arguments in range, and a newly queued release/pop has
an entry available at its commit point. Readiness does
not enforce these (per-cycle caps only), so they are
assumptions, not model guarantees. The count projection
is retired as the discharge vehicle; its invariant is
the count clause group. BMC-3 Unknown is superseded by
the inductive safety proof.

## Re-verification addendum (2026-12-24, bare-None + signed-overflow encoder fixes)

Census in the `docs/FORMAL_C1.md` addendum of the same
date: bare-None fix changes exactly DecodeCL, ExecuteCL,
TopPipelineCL, SerDivCL, StorageManager encodings;
signed-overflow fix changes obligations on exactly
BypassQueueCL, TopCL, ExecuteCL, TopPipelineCL, SerDivCL.
Contracts and invariants are byte-identical on all 57
encodings under both fixes.

Re-run under the fixed encoders (pair-required,
solvers/tools required, original timeouts):

- Hierarchy: differentials reproduce (TopCL 1600,
  BufferValidReadyCL 1600, TopPipelineCL 40 cycles);
  BMC-6 clean both solvers on all three tops
  (TopPipelineCL z3 0.14 s / cvc5 2.2 s, TopCL
  0.42/0.57 s). Old→new: clean→clean.
- ExecuteCL under site contracts, per obligation class,
  exactly the G3 table: assert proven (UNSAT/UNSAT),
  oob proven, slot-lifecycle proven, div-zero SAT
  genuine, overflow SAT genuine; caller-environment
  assert SAT/SAT reproduces. No verdict changed.
- DecodeCL carries no contract verdict (its enq
  packet-range requires remains the named site-obligation
  residue); the DecPkt provenance contracts reproduce in
  the suite. StorageManager verdicts were re-discharged
  in the seam work itself and reproduce in the suite.
- Totality/axiom verdicts (BypassQueue/PipeValid/CcFifo
  total proven, IncrStage overflow negative control,
  signed-underflow witness) reproduce in the suite under
  the folded literal-extension encoding.

No C2 verdict changed; the asterisks are retired.

## Corpus admission 4 addendum (2026-12-24)

Census is now **59/60 encode** (`FpDivSqrtCL` the only
refusal); the four admitted components and their
specializations are recorded in the `docs/FORMAL_C1.md`
addendum of the same date. Contracts: **none** — none of
DownConverterCL, UnpackCL, SeqPlruCL, SetAssocLruCL
carries `#[requires]`/`#[ensures]`/`#[total]` or a
combinator contract, so there is no C2 discharge leg for
the admitted set and no contract verdict changes. The
SeqPlruCL/SetAssocLruCL `set < SETS` caller precondition
remains an asserted precondition, not a contract; naming
it as a `requires` contract is separable future work, not
silently assumed here. Original tables and dated addenda
above stand unrewritten; their 55/56 counts are as of
their dates.

## MultiplierCL re-discharge addendum (2026-12-24, slice-offset encoder fix)

Census in the `docs/FORMAL_C1.md` addendum of the same
date: only MultiplierCL transition system changes;
contracts and caller sites are byte-identical on all 57
encodings. MultiplierCL carries no contract or
caller-site verdict (0 contracts, 0 sites in its
encoding), so no C2 verdict is touched. The asterisk
is retired.

## FpDivSqrt bounded-unroll addendum (2026-12-24)

Census is now **60/60 encode** (bounded-unroll
loop-bound obligation; `docs/FORMAL_C1.md` addendum of
the same date). FpDivSqrtCL carries no
`#[requires]`/`#[ensures]`/`#[total]` contract, so there
is no C2 discharge leg for it and no contract verdict
changes. The `#[total]` exemplar is unchanged in kind:
marking `up_engine` `#[total]` still refuses by name on
the data-dependent normalization loop.


## SM chain load-margin addendum (2026-12-24)

c2_g3_sm_chain_preservation post-boot legs now split on
thread count (0..=4, exhaustive under the count invariant
in the assume set) in addition to alloc/push occupancy:
20 whole-goal queries instead of 4. No verdict, goal,
assume, environment, or timeout change. Measured alone:
whole-goal per occupancy case z3 ~13 s / cvc5 ~8-12 s
(~2.3x margin to the 30 s cap, the recurring parallel-load
Unknown); per-clause decomposition does not shrink the
cone (519 assignments every clause, free-chain clauses
carry the hardness); count split worst leg 5.6 s (~5.3x
margin), wall 91 s to 126 s sequential. Four scoped
workers cut wall to 53 s but contention inflated the
worst leg to 10.6 s, so the legs stay sequential. Under
synthetic load (12 CPU hogs on 16 cores plus external
load, load average ~26) all 20 legs discharged pair-
required under the cap, worst leg 19.2 s.

## Unbounded quantification + recursive spec addendum (2026-12-25)

Contract surface gains unbounded quantification
`forall(i, u32, pred)` / `exists(i, u32, pred)` (typed
binder, no range) alongside the Tier 2 bounded form.
It lowers to a real SMT quantifier: query logic upgrades
from the QF family to `ALL`, and the solver capability
probe gains a quantified leg (an engine that cannot
discharge quantified queries refuses by name before
discharge, never as a mid-proof Unknown). Binder
discipline: shadowing refuses by name, substitution is
capture-avoiding (alpha-renaming), free-variable and
rename traversals are binder-aware, a division obligation
mentioning the bound variable refuses (guard inside the
predicate), and concrete evaluation / SV emission /
monitor property surface refuse unbounded quantifiers by
name (no finite form). VC generation emits Lean
`\u{2200}`/`\u{2203}` with typed binders.

`#[spec(recursive)]` closed specs lower to
`define-fun-rec` formal objects: the self-call is a named
application, definition identity hashes the
self-placeholder body and rewrites it to the mangled
name. Conditional bodies (`if cond { a } else { b }`)
lower in the contract fragment generally. Mutual
recursion, captured-leaf recursive specs, unknown
`#[spec(..)]` arguments, and expansion of a recursive
spec refuse by name. Generated Lean definitions refuse
recursive specs by name (hand-written Lean definition via
`lean_spec(..)` is the Lean route; SMT discharges via
define-fun-rec).

Gates (`tests/recspec.rs`): quantified vs bounded
differential xor-UNSAT pair-required, exists witness,
mutated quantifier body SAT, surface recursive
`sum_to(4) == 10` pair-required, quantified recursive
closed-form differential `forall n<=8, 2*sum_to(n) ==
n*(n+1)`, mutated recursive value caught, capture-
avoiding substitution, and the named refusals above.
No corpus contract uses the new forms; corpus verdicts
unchanged.
