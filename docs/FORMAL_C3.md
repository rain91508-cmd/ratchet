# Formal layer C3 — SV refinement + assertion emission

C3 builds on C1/C2 (`docs/FORMAL_C1.md`, `docs/FORMAL_C2.md`,
ledger `docs/FORMAL_C1_LEDGER.md`): assertion SV emission
from the same property AST the SMT monitor compiler uses,
and inductive CL↔SV refinement of the ratchet-sv emitted
module against the formal transition encoding. Tooling:
yosys + SymbiYosys (sby, `smtbmc` engines) are present in
the tool suite; the SMT-LIB subprocess discipline and
two-solver agreement on final verdicts are unchanged
(sby prove/BMC runs per engine, z3 and cvc5, both must
agree; a timeout is `Unknown`, tabled, never green).

Standing discipline unchanged: SVA-style surface primary,
zero new external dependencies (the formal crate gains a
workspace-internal dependency on `ratchet-sv`),
public-generic docs/code, Int-sorted count-like state in
SMT encodings, unsupported shapes refuse by name,
differential gate before proof, negative controls per
discharge class, tool-absent = explicit skip-with-lines
(`RATCHET_FORMAL_REQUIRE_TOOLS=1` makes absence failure,
mirroring `RATCHET_SV_REQUIRE_TOOLS`).

## G1 — assertion SV-emission backend

Leaf binding is the shared substrate. `ratchet-sv` now
returns a leaf-binding table with every emission
(`Emitted::signals`, `EmittedDesign::signals`):
boundary-state leaf (spelled as the formal census spells
it: `count`, `push_req.valid`, `data[0]`, `data.init[0]`,
`push_batch.len`, `req[0].payload`, `val_next.value`,
hierarchy leaves instance-prefixed `pipe_valid.out.valid`)
→ its schedule-versioned SV signals per phase:

- `q`: register during cycle N = boundary state after
  COMMIT of tick N. Absent for slot consumed (no register)
  and `#[next]` fields (no register).
- `v`: end-of-ONCE version of cycle N = boundary state of
  tick N+1. For state fields this is the `q` signal itself
  (ONCE does not write state).
- `c`: end-of-COMMIT version in cycle N's commit comb,
  before the slot-clearing equation
  `valid_d = valid_c & ~consumed_c`.
- `d`: next register value (= `q` of cycle N+1).

Each entry carries its leaf class (state / Poison-init /
slot-valid / slot-consumed / slot-payload / batch-len /
batch-entry / next-valid / next-value) and an `uninit`
flag (register not reset-loaded: uninit state, Poison /
slot / batch / next payloads). Packed-layout slicing
mirrors the lowering (struct/tuple/option/enum MSB-first,
enum payload right-aligned; array/slot/batch/next
elements LSB-first). With `EmitConfig::expose_versions`
/ `DesignConfig::expose_versions` (additive, default
off, schedule derivation and D10 shape untouched) every
phase signal is also an observation output port
`obs_<leaf>_<phase>` — hierarchical references are not
an alternative: yosys silently misbinds them to implicit
wires (checked), and it has no `bind`. Blackbox shells
return an empty table (state is external).

Property-leaf binding (`ratchet_formal::sv::bind_leaf`):

- Boundary-state leaf: *registered* binding. The leaf
  value during tick N is the boundary state at tick
  start, i.e. the `v` version of cycle N−1; the monitor
  samples `obs_<leaf>_v` at the edge ending each cycle
  and presents it during the next, presenting the encoder
  init constant at cycle 0. Binding to `q` instead would
  silently give the post-COMMIT value of the same tick.
- `<m>_called`: combinational fire `m_valid && m_ready`.
- `<m>_arg0` / `<m>_ret` (scalar): the port-group
  `m_arg` / `m_ret`.
- Caller-environment `<f>_site<k>_ok` / `_ret` (scalar):
  the caller port group's `ready` input / `ret` input.

Refused by name: composite (struct/enum/Option/array)
argument/return/caller-return leaves (packed-slice
binding not yet generated), leaves with no version signal
and no port (plain config, blackbox state), emission
without `expose_versions`, unknown leaves, and
caller-site leaves whose site has no SV port group —
concretely ArbiterCL: the encoder records 7 textual
`send` sites, the emitter expands 4 caller instances, so
`send_site4..6_ok` refuse by name (27/30 leaves bind).
That site-count correspondence gap is ledgered, not
papered over; it also bounds G2 for multi-site caller
shapes.

Monitor emission (`emit_monitor`): plain RTL — leaf
registers (registered bindings), a history shift register
over the decision window plus `$past` depth, a
combinational attempt evaluation mirroring
`Prop::eval` exactly (including the bounded
`until`/`delay_range`/`disable_if` forms as the evaluator
defines them), and `bad`/`hit`/`attempt_valid` outputs.
Attempt t is decided at cycle t+window; `bad` is high
during the deciding cycle iff attempt t violates.
Attempts needing `$past` history before cycle 0 are
undecided (`attempt_valid` low), never passes.
`always(p)` decides p per attempt (the evaluator's
`Always` verdict at an attempt is trace-global;
differential comparison unwraps one layer).
Assert/assume/cover statements are emitted under
`RATCHET_FORMAL_ASSERT` for yosys/SymbiYosys — portable
immediate assertions over the monitor RTL, not native
SVA sequences (the yosys SVA subset is weak). Native-SVA
emission for external tools is **deferred**: it is a
second semantics surface needing its own differential
gate (+0.5–1 pw priced in C2 repricing terms), and no
consumer currently requires it; the monitor RTL is the
portable form.

Differential gate (before any formal check): emitted
DUT+monitor simulated under Icarus vs the concrete
evaluator on the same legal stimulus traces, bad/hit/
attempt_valid agreement per cycle — BypassQueueCL
(count≤4, deq provenance P1-class, enq→next-valid,
`$past` variant, cover, planted count≤1 first violating
attempt 3), PipeValidCL/PipeReadyCL (next-valid,
eventually), NormalQueueCL (invariant + planted),
CcFifoCL (Int batch-len leaf, count invariant), and the
BufferValidReadyCL hierarchy top's forwarded-interface
property (enq→next occupied across the two child
instances): 17 property traces, 40–80 attempts each, all
agree. Yosys read/check passes on the exposed emissions
(Bypass/PipeValid/CcFifo/BufferValidReady/TopCL).
SymbiYosys BMC (smtbmc z3, edge-aligned reset assumed):
Bypass count≤4 clean at depth 12, planted count≤1 fails
at depth 10 (counterexample), BVR enq→next-occupied
clean at depth 10.

Judgment calls (G1): observation ports over hierarchical
references/`bind` (yosys misbinds/absent, checked);
registered state-leaf binding over `q` binding (leaf
semantics is boundary state, not post-COMMIT);
monitor-RTL + immediate assertions as the portable form,
native SVA deferred with price; `always(p)` per-attempt
monitor semantics named against the evaluator's
trace-global verdict.

## G2 — CL↔SV inductive refinement

Method (`ratchet_formal::refine::emit_miter`): a reference
module generated from the transition encoding (boundary
registers, combinational tick from the same `Expr` AST the
SMT discharge uses, next-state / post-COMMIT / output /
readiness / caller-attempt wires) beside the exposed DUT.
Discharge is SymbiYosys `prove` (k-induction, depth 4,
smtbmc engines; z3 and cvc5 runs must agree) plus a BMC
base check from reset (depth 6). A timeout is `Unknown`,
tabled, never green. Tool absence is skip-with-lines
(failure only under `RATCHET_FORMAL_REQUIRE_TOOLS=1`).

Correspondence proved, exactly:

- State: at each cycle start, DUT registers (`q` phase)
  equal the reference post-COMMIT boundary values, per
  leaf class: equality for state / Poison-init /
  slot-valid / batch-len leaves; slot payload only while
  valid, Poison payload only while init, batch entry `j`
  only while `j < len` (stale payload registers are not
  reset, D5). Slot-consumed and `#[next]` leaves have no
  register; their correspondence is the end-of-ONCE (`v`)
  phase against the reference next-boundary values,
  asserted every cycle for every leaf with the same
  payload conditionals. Plain uninit state leaves refuse
  by name (no init tracking to condition on).
- Inputs: callee `valid` is the TS `called` input, `arg`
  the TS argument input (scalar only; composite arguments
  refuse by name); caller `ready`/`ret` are the TS
  caller-environment ok/ret inputs per site. Unbound
  child callees exposed at a hierarchy top are tied
  valid=0, matching the encoder assumption (noted per
  component: `queue_peek` in TopCL, `pipe_valid_peek` in
  BufferValidReadyCL).
- Outputs: callee `ready` equals the encoder readiness
  formula at the schedule point; scalar `ret` equals the
  TS output under the fire condition and caller `arg`
  the argument expression under the attempt (ret/arg are
  0-driven when not firing/attempting); caller `valid`
  equals the TS attempt expression. A DUT caller group
  with no TS site refuses by name.
- Reset/init: BMC base from edge-aligned async reset
  (rst held one cycle) establishes the correspondence;
  the inductive step assumes it (plus auto-invariant and
  any supplied component invariant) at `$initstate`.
  Async-reset caveat (SV P1 D9(b)): equivalence is stated
  under edge-aligned reset; mid-cycle reset assertion is
  outside the correspondence.
- Environment: TS legality constraints and no CL fault
  obligation violated that tick.

Trusted: the encoder (tick semantics, post-COMMIT
snapshot, readiness formulas — C1/C2 differentially
gated), the emitter version-signal table (G1
differentially gated), yosys/sby translation, solver-pair
agreement. The equivalence harness is untouched and
remains the coverage for shapes refinement refuses.

Negative controls: planted SV divergence (slot valid
equation `valid_d = valid_c`, dropping consumed
clearing) fails BMC with a counterexample; planted
CL-side mutation (PipeReadyCL reference against
PipeValidCL DUT) fails BMC. Both in
`c3_g2_negative_controls`.

Core shapes (in `c3_g2_refinement_core`, both engines +
BMC base): PipeValidCL, PipeReadyCL, BypassQueueCL,
NormalQueueCL, CcFifoCL, IncrStage, BufferValidReadyCL,
TopCL — all prove. Queue/FIFO shapes need their
component invariant as induction strengthening
(count/head/tail relation, pending-slot coherence);
without it induction fails on unreachable index states,
which the counterexamples showed (correspondence itself
held). Prove times under load: pipe/register shapes
<1 s, queues 6–30 s, CcFifo 27–63 s, TopCL 10–41 s.

Corpus sweep (56 entries, 60 s/engine timeout; full
table in the ledger): 20 proven both engines + BMC
(19 in-sweep plus CcFifoCL, whose z3/BMC runs exceeded
60 s under load but prove in the core test at 180 s;
four more proven post-sweep with family invariants,
24 total),
5 induction-FAIL without a component invariant
(CcFifo variants, SyncFifo pair — BMC-clean where
checked; four since proven with the family invariant,
SyncFifoBufferedCL remains harness-only), 3 Unknown (GearboxCL, PseudoLruCL,
TrueLruCL), 18 refused by name at miter build
(17 packed-slice composite arg/ret/caller-arg, 1 caller
site-count), 10 refused by name at SV emission
(synth opt-in, emitter type-inference/turbofish limits,
plain-config specialization), 1 encode-refused
(FpDivSqrtCL, pre-existing). No systematic query
explosion: the Unknown set is three named shapes, not a
class-wide blowup.

## G3 — verdict

C3 is complete: assertion emission and CL↔SV refinement
both land on the G1 leaf-binding substrate, with the
equivalence harness untouched as coverage for refused
shapes. No kill criterion triggered:

- Leaf binding needed only the additive
  `expose_versions` option (default off); schedule
  derivation and the D10 shape are unchanged, existing
  SV verdicts unaffected.
- Refinement queries did not explode systematically:
  24 of 56 corpus components prove (both engines), the
  Unknown set is three named shapes (GearboxCL,
  PseudoLruCL, TrueLruCL) at a 60 s/engine timeout, and
  every other non-proof is a named refusal or a named
  invariant gap (SyncFifoBufferedCL), not solver blowup.
- yosys/SymbiYosys are present and dialect-compatible
  with the emitted monitor/miter RTL (two yosys limits
  found and routed around: hierarchical references
  misbind silently, part-select on compound operands is
  rejected — observation ports and mask-form truncation
  respectively).

Coverage summary (56 corpus entries; per-shape table in
`docs/FORMAL_C1_LEDGER.md` C3 section):

| class | count |
|---|---|
| refinement proven (z3+cvc5 prove, BMC base) | 24 |
| harness-only (induction invariant gap) | 1 |
| Unknown, tabled (60 s/engine) | 3 |
| refused by name at miter build (packed-slice / site-count) | 17 |
| refused by name at SV emission (emitter limits) | 10 |
| encode-refused (pre-existing) | 1 |

Numbers: monitor differential 17 property traces,
40–80 attempts each, per-cycle agreement; sby BMC true
properties clean / planted fails (G1). Refinement prove
times (loaded machine): pipe/register <1 s, queues
6–30 s, CcFifo family 25–66 s, TopCL 10–41 s per
engine; BMC base depth 6 comparable or faster except
queues (~24 s). Formal tests 67/67 both profiles;
ratchet-sv 97 passed with 2 pre-existing
verilator-version failures reproduced on the pristine
tree (`fst_leaf_diff_incr` FST hierarchy prefix,
`p4_drain_top_equivalence` UNOPTFLAT-as-error).

Judgment calls (accumulated): observation ports over
hierarchical references/`bind`; registered state-leaf
binding over `q` binding; monitor RTL + immediate
assertions as the portable form, native SVA deferred
(+0.5–1 pw, no consumer); `always(p)` per-attempt
monitor semantics named against the evaluator;
ret/arg equality under fire/attempt only (0-driven
otherwise); component invariants supplied per family as
induction strengthening rather than weakening the
correspondence; unbound child callees tied valid=0 with
a named note, matching the encoder assumption;
tool-absent = skip-with-lines everywhere (failure only
under `RATCHET_FORMAL_REQUIRE_TOOLS=1`).

Open items, separable: packed-slice binding for
composite arg/ret/caller-arg (16 shapes — the largest
single unlock); ArbiterCL caller site-count
correspondence (encoder textual sites vs emitter
expanded instances); SyncFifoBufferedCL invariant;
Gearbox/LRU Unknowns at longer timeout or with
invariants; emission-refused shapes are emitter-side
(synth opt-in, type inference, turbofish, plain-config
specialization incl. TopPipelineCL `imem`); native-SVA
emission if an external consumer appears. The
StorageManager seam was not absorbed (out of scope, as
briefed); SM refinement would first need packed-slice
binding and its invariant-step Unknown resolved.

C4 repricing (schedule invariance; fresh ruling
required, not started): per-design SMT check 2–4 pw
vs general elaborator theorem (AnTT/Lean) 10–25 pw, as
briefed. C3 evidence moves the per-design price down,
not up: the miter substrate (reference generation,
correspondence clauses, two-engine sby discharge,
invariant strengthening pattern) is exactly the
machinery a per-design schedule-invariance check would
reuse, and query costs on queue/FIFO/hierarchy shapes
are tens of seconds, not timeouts. The general theorem
price is unchanged by C3 — nothing here mechanizes the
elaborator. Recommendation if C4 is ruled in: per-design
check first (2–4 pw), theorem only if per-design
verdicts need to transfer across parameterizations.

## Re-verification addendum (2026-12-22, encoder macro-scan fix)

Re-run under the fixed encoder (see the census in the
`docs/FORMAL_C1.md` addendum: only `TopPipelineCL`'s
schedule DAG changed; every transition system is
byte-identical, so every miter reference and monitor
binding input is the same). G1 monitor differential,
yosys read/check, and sby BMC (true clean, planted
fails) reproduce. G2 core shapes prove on both engines
with BMC base; negative controls reproduce. The full
56-entry corpus sweep was re-run at the original
60 s/engine timeout and reproduces the coverage table
exactly: 24 proven, 1 harness-only
(`SyncFifoBufferedCL` induction FAIL, BMC-clean), 3
Unknown (`GearboxCL`, `PseudoLruCL`, `TrueLruCL`), 17
refused by name at miter build, 10 refused by name at
SV emission (including `TopPipelineCL`, plain-config
`imem`, unchanged), 1 encode-refused (`FpDivSqrtCL`).
No verdict changed; the macro-scan asterisk on the C3
verdicts is retired.
