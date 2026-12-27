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

## Packed-slice addendum (2026-12-22/23)

Packed-slice binding for composite argument / return /
caller-argument / caller-return ports is implemented,
closing the largest C3 open item (the 16 packed-slice
miter refusals). No kill criterion triggered: the only
emitter-side change is additive and default-off, named
below; no emission semantics changed.

Diagnosis confirmed, with one sharpening: the formal
side carries no type information for arguments/returns
beyond per-leaf suffixes and sorts, leaf order is not
declaration order, and census leaf widths can exceed the
packed field widths (FetchCL caller-argument leaves sum
to 361 bits against a 156-bit port). The packed layout
therefore cannot be reconstructed formal-side; it must
be exposed by the emitter, which already computes it.

Emitter change (ratchet-sv, additive, default-off):
`PortGroup` gains `arg_slices` / `ret_slices`
(`Vec<PortSlice>`: leaf suffix, inclusive bit range,
enum variant count on tag slices), populated only under
`expose_versions` from the same `ty_leaves` layout walk
that slices state leaves — one layout source, no second
layout implementation. Empty otherwise and for unit
ports; emitted SV text is unchanged with
`expose_versions` off (asserted in tests). Multi-argument
callee ports carry the argument index in slice suffixes;
a single-variant enum has no tag slice.

Formal side (`ratchet_formal::sv` packed-slice section,
`refine::emit_miter`):

- Pack (callee argument, caller return): census leaves
  are concatenated per slice table; a leaf wider than
  its slice truncates (enum tag 8→3 bits, FetchCL fields
  64→8/32), a leaf narrower than its slice refuses by
  name (extension sign unknown), as do a slice with no
  census leaf, a census leaf with no slice (except a
  single-variant tag leaf), and a nonzero port with no
  slice table. Overlapping slices (enum payload overlay,
  right-aligned under the tag) pack per-bit under tag
  conditions.
- Compare (callee return, caller argument): one clause
  per slice. Enum payload slices compare only under
  their tag and Option value slices only while the
  sibling `is_some` leaf is set — inactive/absent bits
  are stale, not CL-observable, mirroring the slot
  payload conditional. Padding bits above a shorter
  variant are unchecked for the same reason.
- Representability assumptions, recorded in miter notes:
  an environment-supplied enum tag leaf is assumed
  `< variants` (true by construction for CL values;
  without it the truncated tag bits would alias an
  out-of-range census tag), and a single-variant tag
  leaf is assumed 0.
- Property-leaf binding (`bind_leaf`) covers composite
  callee arg/ret and caller-ret leaves through the same
  slice table. Enum payload leaves still refuse by name
  (exact only under their tag); Option value leaves bind
  to their slice and are exact only while `is_some`.
  All census leaves of the 16 formerly refused
  components now bind.

Differential gate (before proof, layout gated
independently of the refinement proof): the emitter
slice table is checked against hand-written layouts
derived from the struct declarations (not the emitter)
for counter/arbiter/packet/fetch/decode ports; the DUT
is then driven and sampled under Icarus through the hand
layouts only and compared per cycle against
transition-system leaf values (CounterCL,
ChiselArbiterCL, PacketArbiterCL, FetchCL, DecodeCL;
48 cycles each, 2,186 slice values, 0 mismatches), plus
a simulator differential (ratchet `Sim` CounterCL state
vs DUT return, 40/40 cycles). A planted en/load bit swap
in the hand-packed drive is caught (10 mismatches), so a
wrong-but-consistent packing cannot pass silently.

Negative controls on a newly unlocked component
(CounterCL, in `c3_g2_negative_controls`): planted SV
divergence (en/load bits swapped at argument unpack) and
planted CL mutation (en/load conditions swapped in the
reference encoding) both fail BMC with counterexamples.

Corpus sweep re-run (56 entries, 60 s/engine, both
engines + BMC base, family invariants as before; the
sweep host was heavily loaded and the last two entries
were completed by 300 s retries after a scratch-space
exhaustion, tabled below as run). Newly proven (both
engines + BMC): DeltaCounterCL, CounterCL,
WrapCounterCL, FetchCL, DecodeCL in-sweep, and
ReorderQueueCamCL at retry timeouts (z3 prove 55 s,
cvc5 prove 26 s, BMC 64 s). ChiselArbiterCL and
PrimArbiterFixedCL prove on both engines at retry
timeouts (z3 232 s / 150 s, cvc5 27 s / 23 s) with BMC
base Unknown at 300 s under load — tabled as
prove-only, not counted proven. CrcProcessorCL: z3
prove and BMC pass, cvc5 prove Unknown at 300 s
(pair-required: not proven). The remaining packed-slice
shapes are solver-Unknown at 60 s/engine, not refused:
ChiselRrArbiterCL, ChiselLockingArbiterCL,
ChiselLockingRrArbiterCL,
ChiselLockUntilReleaseRrArbiterCL, CcStreamArbiterCL,
PacketArbiterCL, ExecuteCL. No packed-slice refusal
remains; ArbiterCL caller site-count still refuses by
name, unchanged.

Incidental movement since the C3 sweep (emitter
improvements landing in the interim, not packed-slice;
reported as observed): PrimLfsrCL now emits and proves
(both engines + BMC). PackCL, UpConverterCL,
PacketFifoCL, MultiplierCL, SerDivCL now emit.
UpConverterCL refuses at miter build (state leaf
`in_req.payload.param` has no version signal),
PacketFifoCL refuses at miter build (plain uninit state
leaf, no init tracking), MultiplierCL refuses at miter
build (sign-extend of a non-simple expression in the
reference), SerDivCL is Unknown on both engines and BMC
at 300 s, and PackCL FAILs BMC: same-cycle deq+peek,
the reference deq payload[0] is None while peek is Some
and the DUT returns identical beats — a correspondence
question in the deq/peek same-cycle semantics, not a
packed-layout error (first/last/param/value slices
align); tabled, correspondence not weakened.
SyncFifoCL's sweep cvc5 run FAILed pre-Option-guard and
PASSes at retry with the guard (11 s); it remains
proven. SyncFifoBufferedCL remains harness-only
(induction FAIL, BMC-clean), GearboxCL / PseudoLruCL /
TrueLruCL remain Unknown, FpDivSqrtCL remains
encode-refused, and emission refusal is down to
SinkCL, PacketDispatcherCL, RetireSinkCL,
TopPipelineCL.

Coverage summary (56 corpus entries; original table
above unrewritten):

| class | count |
|---|---|
| refinement proven (z3+cvc5 prove, BMC base) | 31 |
| prove both engines, BMC base Unknown (300 s, loaded) | 2 |
| z3 prove + BMC, cvc5 Unknown (pair-required) | 1 |
| harness-only (induction invariant gap) | 1 |
| BMC FAIL, tabled (PackCL deq/peek semantics) | 1 |
| Unknown, tabled (60 s/engine sweep; SerDivCL at 300 s) | 11 |
| refused by name at miter build | 4 |
| refused by name at SV emission (emitter limits) | 4 |
| encode-refused (pre-existing) | 1 |
| refused by name at miter build — packed-slice | 0 |

CounterCL and FetchCL join the refinement core shapes.
Open items, separable: arbiter-family and ExecuteCL
solver Unknowns (data-payload abstraction or longer
timeouts), CrcProcessorCL cvc5, ChiselArbiterCL /
PrimArbiterFixedCL BMC base, PackCL deq/peek
correspondence, ArbiterCL site-count,
SyncFifoBufferedCL invariant, Gearbox/LRU Unknowns,
enum-payload property-leaf binding.

## PackCL deq/peek addendum — 2026-12-23

The tabled PackCL BMC FAIL is resolved. It was neither a
correspondence mismatch nor ambiguous model semantics: it
was a real divergence in the formal reference encoding.
Concrete replay of the counterexample shape (single-beat
packet enqueued with `last`, then same-cycle refill
enqueue + deq + peek) decides it: the CL simulator returns
deq = peek = `[Some(42), None, None, None]`, param 7, and
the emitted SV DUT under identical stimulus returns
identical deq/peek beats with payload[0] `Some(42)`. Only
the reference encoding returned deq payload all-`None`
(constant zero in the generated reference module) while
its peek was correct.

Root cause, encoder layer: `deq` builds its beat in a
local (`let beat = PacketBeat { payload: self.chunks,
.. }; beat`) while `peek` returns the literal inline. The
bare literal carries no generic arguments, and the encoder
resolved `PacketBeat` without inferring its parameters
from the field values, substituting the config `T = u64`
for the payload type. The chunk-array leaves were present
in the literal's value but dropped on the local round-trip
(the local's recorded type had a scalar payload), and the
missing callee return leaves were silently zero-filled.

Fix: struct-literal lowering infers the struct's own
type/const parameters from field values (and `..rest`
base), overriding same-named ambient substitutions;
explicit generic arguments still win. Two silent-zero
paths on this route now refuse by name: a struct literal
whose field values lack a leaf of the resolved type, and
a callee return leaf missing from the lowered value.
Regression fixture `c3_packcl_deq_peek_encoder_replay`
(concrete encoder replay, fails pre-fix) plus PackCL in
the refinement core list.

The new missing-leaf refusal immediately exposed a
second silent-zero victim outside the corpus:
StorageManager's `AllocReq { idx: free_idx, .. }`, where
`free_idx` bound from `match find_free()` was a unit —
merging `return Some(idx)` with the tail `None`
(Option<()> placeholder) shrank the helper return type to
Option<()> and dropped the value leaf, so `idx` had been
silently zero-filled in the full encoding. `merge_val`
now keeps the wider type (Option<T> over Option<()>),
inference does not bind parameters from the None
placeholder, and None field values expand to the resolved
Option<T> leaf shape. StorageManager full encoding step
2,679 → 2,686 assignments with the real idx; discharge
remains over the count projection, whose verdicts are
re-run in the formal suite.

Encoding diff over all 56 corpus entries (state, inputs,
step, outputs, constraints, obligations, next/post
snapshots): only PackCL's encoding changes, so no other
C1–C4/CRG corpus verdict is touched. PackCL refinement now
proves on both engines (z3, cvc5) with BMC base pass.
Verdict counts: proven 31 → 32, BMC FAIL 1 → 0; all other
classes unchanged. The PackCL deq/peek open item is
closed; correspondence was not weakened.

## Re-verification addendum (2026-12-24, bare-None + signed-overflow encoder fixes)

Census in the `docs/FORMAL_C1.md` addendum of the same
date. Refinement re-run for the affected components at
the sweep timeouts (prove depth 4 both engines, BMC
depth 6 z3):

| component | old | new |
|---|---|---|
| DecodeCL | proven | proven (z3 5.0 s, cvc5 1.6 s, BMC 12.2 s) |
| ExecuteCL | Unknown (60 s/engine) | Unknown (60 s/engine, all three legs) |
| SerDivCL | Unknown both engines + BMC (300 s) | z3 prove PASS (180 s), cvc5 Unknown (300 s), BMC Unknown (300 s) |
| TopPipelineCL | emission-refused (`imem` plain-config) | emission-refused, same named reason |

SerDivCL is the one verdict movement: z3-only prove,
pair-required not proven, BMC base Unknown — it joins
CrcProcessorCL in the z3-only class rather than the
Unknown class. Coverage counts move accordingly:
Unknown 11→10, z3-only 1→2; proven remains 32 (PackCL
addendum), all other classes unchanged.

Interaction defect found and fixed here: the
signed-overflow fix spells the lower bound as MIN
sign-extended, and sign-extend of a literal had no SV
form in the miter, silently reclassifying ExecuteCL and
SerDivCL as miter-refused. Literal extension now
constant-folds in the `Expr` constructors, with a
miter-builds regression fixture; the Unknown verdicts
above are under the folded encoding. BypassQueueCL and
TopCL (overflow-obligation change) remain in the
refinement core and prove in the suite.

## Corpus admission 4 addendum (2026-12-24)

Refinement legs for the four admitted components
(specializations in the `docs/FORMAL_C1.md` addendum of
the same date; original sweep timeout 60 s/engine, prove
depth 4 both engines, BMC depth 6 z3, family invariants:
mux bound + taken coherence for the gearbox shapes,
packed-state mask for the LRU wrappers):

| component | verdict | legs |
|---|---|---|
| UnpackCL | **proven** | z3 prove PASS 8.9 s, cvc5 prove PASS 1.3 s, BMC PASS 19.3 s |
| DownConverterCL | refused by name at miter build | state leaf `in_req.payload.param` has no version signal (same named class as UpConverterCL) |
| SeqPlruCL | Unknown, tabled | prove Unknown both engines at 60 s, BMC Unknown at 60 s |
| SetAssocLruCL | Unknown, tabled | prove Unknown both engines at 60 s, BMC Unknown at 60 s |

No FAIL and no correspondence weakening: the Unknowns are
the helper-unroll query-size class (GearboxCL/PseudoLruCL/
TrueLruCL), and the DownConverterCL refusal is the
pre-existing param-leaf version-signal gap. Coverage
counts move from the 2026-12-24 re-verification table:
proven 32 -> 33, Unknown 10 -> 12, refused at miter build
4 -> 5; prove-only 2, z3-only 2, harness-only 1, refused
at SV emission 4, encode-refused 1 unchanged; total 60.
Original tables and dated addenda above stand
unrewritten; their 56-entry counts are as of their dates.

## Addendum 2026-12-24: Gearbox/PrimLfsr re-specialization

At the constructible corpus points (GearboxCL LCM=32;
PrimLfsrCL seed=1, coeffs=0xb8): PrimLfsrCL prove PASS
both engines (1.1/1.5 s) + BMC-6 PASS, as before;
GearboxCL prove/BMC Unknown at 60 s/engine under
parallel load, as before. No FAIL; counts unchanged.

## MultiplierCL re-discharge addendum (2026-12-24, slice-offset encoder fix)

Census in the `docs/FORMAL_C1.md` addendum of the same
date. MultiplierCL refinement re-run: SV emits, miter
build refuses by name, same named reason as the
packed-slice addendum (sign-extend of a non-simple
expression in the reference, refused by name;
materialize first). Old->new: miter-refused ->
miter-refused. Coverage counts unchanged; the
slice-offset asterisk on MultiplierCL is retired.

## Unknowns sliced-proving addendum (2026-12-24)

Sliced refinement miters (`emit_miter_sliced`, new):
the asserted conjunction decomposes by correspondence
group (`corr_r`, `corr_rnext`, `corr_io`, `auto_inv`,
`inv`) or clause (`corr_r[i]`, `corr_rnext[i]`,
`corr_io[i]`), assumptions identical to the full miter.
State-correspondence and invariant assertions are kept
in every slice — they are the k-induction hypothesis;
dropping them makes slice FAILs spurious (measured:
CrcProcessorCL `corr_io`-only prove FAIL z3 9.3 s from
an unreachable state, full miter z3 PASS; with the
hypothesis retained, `corr_io` z3 PASS 14.9 s). A
`corr_r[i]` clause slice asserts that clause plus
`auto_inv`/`inv` instead of full `corr_r`; measured
GearboxCL `corr_r[0]` z3 Unknown / cvc5 FAIL 28.7 s —
partial-hypothesis induction failure, tabled as such,
not a reachable counterexample. Conjunction of slice
PASS verdicts (prove + BMC base per slice) is exactly
the full-miter PASS. Original 60 s/engine cap per
query, pair-required; original tables unrewritten.
Sweep harness: `unknowns_c3_sliced_sweep` in
`crates/ratchet-formal/tests/unknowns_sliced.rs`,
env-gated like the C3 sweep. Slice-name refusals and
full-miter assertion completeness are asserted in the
suite (negative controls).

Measured group slices under parallel load (load
24-72; BMC-base z3 legs that previously passed timed
out at 60 s under load and are tabled load-sensitive,
not verdict changes):

- **CrcProcessorCL** (was z3-only): `corr_rnext` prove
  PASS both engines (z3 9.5 s / cvc5 4.6 s) — the
  next-boundary correspondence is pair-proven sliced.
  `corr_r`, `corr_io`, `auto_inv` prove z3 PASS
  (8.9/14.9/9.1 s), cvc5 Unknown at cap each. The
  remaining cvc5 obligation is the state-correspondence
  induction itself; decomposition does not shrink that
  cone because the hypothesis assertions are retained.
  Verdict unchanged: z3-only, not proven pair-required.
- **GearboxCL**: `corr_r` prove Unknown both engines
  at cap, group and clause[0] alike. Remaining group
  legs in the env-gated sweep. Verdict unchanged:
  Unknown, tabled.
- **ExecuteCL**: `corr_rnext` prove Unknown both
  engines at cap, BMC base Unknown under load.
  **SeqPlruCL / SetAssocLruCL**: group slice legs in
  the env-gated sweep; no PASS claimed beyond measured
  legs recorded there. Verdicts unchanged: Unknown,
  tabled.
- **Arbiter family**: C1 sliced safety is UNSAT per
  class (see FORMAL_C1.md addendum); C3 arbiter-family
  Unknowns (ChiselRr/Locking/LockingRr/LockUntil/
  CcStream/Packet) were not re-swept sliced here —
  separable, same harness.

Coverage counts unchanged: proven 33, Unknown 12,
prove-only 2, z3-only 2, harness-only 1, refused at
miter build 5, refused at SV emission 4, encode-refused
1; total 60. No FAIL verdict and no correspondence
weakening: slice FAILs above are named
partial-hypothesis induction failures.

## FpDivSqrt bounded-unroll addendum (2026-12-24)

FpDivSqrtCL encodes (bounded-unroll loop-bound
obligation; C1 addendum of the same date) and its miter
builds after one emitter fix: sign-extend of a compound
operand now spells the sign bit by shift-and-mask
replication instead of refusing by name (value-exact;
the miter is the differential gate). Refinement legs at
the sweep timeouts (prove depth 4 both engines, BMC
depth 6 z3, 60 s/engine): **Unknown, tabled**, all three
legs. No FAIL, no correspondence weakening; packed-slice
representability note on `req_arg0.op.tag < 2` as usual.
Coverage counts move: Unknown 12 -> 13, encode-refused
1 -> 0; proven 33 and all other classes unchanged;
total 60.


## FpDivSqrt sliced addendum (2026-12-24)

Group-sliced miter sweep for FpDivSqrtCL
(`emit_miter_sliced`, prove depth 4 z3+cvc5 and BMC
depth 6 z3, original 60 s/engine cap per query,
env-gated `unknowns_c3_sliced_sweep` with FpDivSqrtCL
now in the default targets): `corr_r`, `corr_rnext`,
`corr_io`, and `auto_inv` slices are **Unknown,
tabled**, every leg at the cap, under parallel load.
No FAIL, no correspondence weakening; slice Unknowns
are induction/bounded-search timeouts, not
counterexamples. Coverage counts unchanged: proven
33, Unknown 13, prove-only 2, z3-only 2, harness-only
1, refused at miter build 5, refused at SV emission 4,
encode-refused 0; total 60. Per-clause slices and a
strengthened invariant are the separable follow-ups.

## Remaining Unknowns addendum (2026-12-24)

Per-clause sliced sweep (,
env-gated, 60 s/engine original cap): corr_rnext[i] /
corr_io[i] slices retain the full corr_r past
assertion, so clause PASS conjunction is group PASS.
Measured cvc5 legs: CrcProcessorCL corr_rnext[0]
**Unknown at cap**, FpDivSqrtCL corr_rnext[0]
**Unknown at cap** — per-clause decomposition does not
shrink the cvc5 cone because the induction hypothesis
and whole DUT are retained in every slice. No FAIL.
Verdicts unchanged: CrcProcessorCL z3-only,
FpDivSqrtCL / GearboxCL / ExecuteCL / SeqPlruCL /
SetAssocLruCL Unknown tabled. Coverage counts
unchanged: proven 33, Unknown 13, prove-only 2,
z3-only 2, harness-only 1, refused at miter build 5,
refused at SV emission 4, encode-refused 0; total 60.

## Native SVA emission addendum (2026-12-24)

Native SVA is the preferred form for external
formal/simulation tools (user ruling 2026-12-24),
superseding the G1 deferral above; the monitor RTL
remains the portable form for yosys/SymbiYosys (checked:
Icarus and yosys do not parse concurrent SVA, Verilator
does). `ratchet_formal::sv::emit_native_sva` emits one
checker module per named property: the same census-leaf
presentation as the monitor (registered boundary-state
leaves presenting the encoder init at cycle 0,
combinational called/arg/ret leaves direct, leaves bound
through `bind_prop` over an `expose_versions` emission)
feeding a concurrent
`assert`/`assume`/`cover property (@(posedge clk)
disable iff (rst ...) ...)` statement. Report action
blocks under `RATCHET_NATIVE_SVA_REPORT` display the
deciding cycle. `append_native_sva` is opt-in
(`NativeSvaConfig`, default disabled): disabled returns
the generated SV byte-identical; enabled appends the
checker modules plus a `bind` into the DUT module
connecting each leaf input to its bound DUT expression,
so the DUT text is a byte-identical prefix (asserted in
tests both ways).

Translation preserves the concrete evaluator / monitor
attempt semantics exactly, which is not always the
idiomatic SVA spelling: `disable_if(c, p)` aborts only
on c at the attempt cycle in the evaluator, while SVA
`disable iff` aborts on c at any cycle of the attempt,
so assert/assume spell `(!c) |-> p` and cover spells
`(c or p)`; the only `disable iff` emitted is reset
plus the $past-history guard (attempts before cycle
`past` are undecided in the evaluator, and the guard
only rises). Overlap/non-overlap with a sequence
antecedent spell `|->` / `|=>`; a non-sequence
antecedent spells `(not a) or b` form. Bounded `until`
with boolean sides spells its deciding-cycle $past
formula so failure/hit fires exactly at t+n (a bare
sequence/property `or` is weak in Verilator and does
not fail at the deciding cycle; checked). Top-level
`always` unwraps (a concurrent assertion already
attempts every cycle). Refused by name: nested
`always`, temporal `$past` (only boolean
`$past(expr, depth)`), division/remainder in
arithmetic predicates (SV division by zero is x; the
guarded-division evaluator form has no exact SVA
spelling), until/delay-range expansions past the named
caps (32/64), unbound leaves, duplicate checker
modules, missing DUT module.

Differential gate (`tests/native_sva.rs`, Verilator
`--assert --coverage`, report define on; tool absence
is skip-with-lines): monitor RTL vs native SVA on 10
directed cases — overlap, delay-range, cover, assume,
$past, disable-if attempt-only (c rising mid-attempt
does not save the attempt), bounded until, planted
arithmetic invariant, eventually, non-overlap — monitor
bad/hit deciding-cycle sets equal SVA FAIL/HIT cycles
exactly, planted overlap/arithmetic failures at cycle
1. Generated-SV integration: BypassQueueCL emission
with `expose_versions`, three properties appended via
`bind`; planted `count<=1` fails first at
attempt/deciding cycle 3, enq-next-valid holds,
deq-count cover hits. No corpus verdict changes; C3
coverage counts unchanged.
## C3 cvc5 flattened-opt addendum (2026-12-24)

The sby script now flattens the miter hierarchy and
runs `opt -full` across module boundaries before
`prep` (`refine::sby_config`, used by both C3
harnesses). Plain `prep` optimizes DUT and reference
separately; the correspondence cone stays duplicated
and cvc5 cannot close it. Flatten/opt are
semantics-preserving yosys passes over identical
assertions/assumptions; differential control: the
CrcProcessorCL miter with `corr_io` negated FAILs
both engines under the same script
(`unknowns_c3_crc_opt_proven`).

Measured at the original 60 s/engine cap, prove
depth 4, BMC depth 6:

- **CrcProcessorCL: z3-only -> proven pair-required.**
  Baseline reproduced at low load: `corr_r` prove
  z3 PASS 4.1 s, cvc5 Unknown at cap (plain `prep`).
  Flattened+optimized: `corr_r` cvc5 PASS ~4 s,
  `corr_rnext`/`corr_io`/`auto_inv` slices PASS both
  engines, full miter prove z3 PASS ~4 s / cvc5
  PASS ~6 s, BMC base z3 PASS ~4 s.
- **FpDivSqrtCL: Unknown, tabled, unchanged.**
  Flattened+optimized script, strengthened boundary
  invariant now supplied to the miter (phase<=2,
  resp/taken coherence, not-consumed; proved
  base+step in `unknowns_fpdivsqrt_strengthened_
  invariant`), initial-phase case split 0/1/2,
  per-clause `corr_rnext[i]` slices, depth 2/3, and
  synth/abc variants: every prove leg Unknown at
  cap, both engines. The cone is the bounded-unroll
  loop body against the one-step recurrence;
  decomposition does not shrink it. No FAIL, no
  correspondence weakening.
- GearboxCL / ExecuteCL full miters under the same
  script: Unknown both engines at cap, unchanged.

Coverage counts move: proven 33 -> 34, z3-only
2 -> 1; Unknown 13, prove-only 2, harness-only 1,
refused at miter build 5, refused at SV emission 4,
encode-refused 0; total 60. Original tables
unrewritten.

### Addendum 2026-12-25: FpDivSqrtCL root causes, slang frontend, bounds invariant

The FpDivSqrtCL Unknown above was two stacked defects,
not one solver-hard cone:

1. **Frontend timeout.** Under the yosys AST frontend
   the miter script alone exceeds the 60 s/engine cap:
   plain `prep` 113.6 s, flattened+opt 146 s, of which
   `proc_mux` 92 s on the DUT `once_phase` decision
   tree (~2,000 lines from inlined helpers). The solver
   never started; every recorded leg was a frontend
   timeout. `refine::sby_config_slang` reads the miter
   with the yosys slang plugin (`read_slang`, then the
   same flatten/opt pipeline, ~28 s total) and
   `refine::slang_compatible_sv` spells `$initstate` as
   an init-1 flop. Differential gate
   `unknowns_c3_slang_differential`: CrcProcessorCL
   full miter prove PASS z3+cvc5 at cap under slang
   (same verdict as yosys frontend), negated-`corr_io`
   mutant FAILs both engines under slang.
2. **Reference signed-division spelling.** With the
   frontend fixed, the basecase FAILed at step 2:
   sqrt setup `exp = -2`, `exp.wrapping_div(2)` gave
   DUT `eng.exp = -1`, reference `0x7fffffff`. SV
   signedness is context-determined through ternary
   branches, so `($signed(a) / $signed(b))` inlined
   under an unsigned ternary evaluated unsigned.
   `expr_to_sv` now hugs the operation:
   `$unsigned($signed(a) / $signed(b))`, same for
   `bvsrem` and `bvashr` (minimal iverilog controls:
   bare form `0x7fffffff`, hugged form `0xffffffff`;
   wrapping the whole ternary does not fix it, the
   context propagates through branches). Signed
   comparisons are context-safe and unchanged. This
   was a formal-reference defect, not a DUT defect;
   any component whose reference inlines signed
   div/rem/ashr under a ternary was exposed (ExecuteCL
   class), masked wherever the frontend timed out.

With both fixed and the bounds invariant
(`fpdivsqrt_invariant` in unknowns_sliced: slot
lifecycle plus reachable engine bounds at the corpus
specialization W=8/EXP=4/MAN=3, phase shapes for
`eng` and valid `eng_next.value`, `quo < 2^(7-count)`,
sqrt `rem <= 2*quo`, div remainder below divisor /
below twice divisor at the leading digit):

- **FpDivSqrtCL depth-2 k-induction PASS bitwuzla
  (~41 s incl. frontend) and yices (~21 s), BMC-6
  PASS bitwuzla, negated-`corr_io` BMC-6 FAIL**
  (`unknowns_c3_fpdivsqrt_slang`), all at the original
  60 s/engine cap. Depth 2 is basecase plus the
  one-transition induction the bounds invariant
  carries; weaker bounds failed depth-2 induction on
  exactly the `quo`/count and leading-digit remainder
  relations, so the invariant is load-bearing, not
  decorative.
- **z3/cvc5 pair legs remain Unknown at cap** under
  slang+bounds (basecase PASS both; induction cone
  Unknown, including phase/count case splits via
  initial-state constraints). The corpus verdict class
  is therefore unchanged: FpDivSqrtCL Unknown,
  tabled, until the pair legs close or the engine
  pair is re-ruled; bitwuzla/yices evidence is
  recorded separately and not counted as pair-required
  proven.
- GearboxCL under slang: basecase PASS, induction
  Unknown z3+cvc5 at cap, unchanged. ExecuteCL not
  re-measured this stream.

Coverage counts unchanged: proven 34, Unknown 13,
prove-only 2, z3-only 1, harness-only 1, refused at
miter build 5, refused at SV emission 4,
encode-refused 0; total 60. Original tables
unrewritten.

### Addendum 2026-12-25: ExecuteCL/GearboxCL slang re-measure

Re-measured under the slang frontend after the
signed-division reference spelling fix
(`unknowns_c3_execute_gearbox_slang`, env-gated
`RATCHET_FORMAL_SLANG_REMEASURE=1`), full miter,
pair-required z3+cvc5 at the original 60 s/engine cap,
prove depth 4 and BMC depth 6:

- **ExecuteCL: Unknown both engines, both modes, at
  cap.** No FAIL: the signed-division-exposed class
  shows no basecase divergence under the fixed
  spelling. Diagnostic bitwuzla/yices prove-2 and
  BMC-6 also Unknown at cap.
- **GearboxCL: Unknown both pair engines, both modes,
  at cap**, unchanged. Diagnostic bitwuzla prove-2
  PASS (~5 s) and BMC-6 PASS (~5 s), pinned in the
  test and recorded separately, not counted
  pair-required proven; yices legs Unknown at cap.
- Differential control: negated `corr_io` FAILs BMC-6
  both pair engines for both components (ExecuteCL
  3.2 s/6.9 s, GearboxCL 3.0 s/6.7 s), so the slang
  frontend does not mask assertions and is not the
  bottleneck for these two (contrast FpDivSqrtCL):
  the solver cone is.
- Measured under parallel load ~16-22; a timeout is
  Unknown, tabled, never green.

Coverage counts unchanged: proven 34, Unknown 13,
prove-only 2, z3-only 1, harness-only 1, refused at
miter build 5, refused at SV emission 4,
encode-refused 0; total 60. Original tables
unrewritten.

## Signed-div census addendum (2026-12-25)

Re-verification of the `expr_to_sv` signed-division
spelling fix landed in the FpDivSqrtCL slang stream
above (cast hugs the operation:
`$unsigned($signed(a) / $signed(b))`, same for
`bvsrem`/`bvashr`). Exposure measured with iverilog
controls: SV signedness propagates through ternary
branches, so the pre-fix `bvsdiv`/`bvsrem` forms were
wrong in **every** context, not only under an outer
ternary -- their own zero-guard ternary has an unsigned
branch (root assignment `-2/2 = 0x7fffffff`,
`-7%2 = 1`). Pre-fix `bvashr` was wrong only under a
context-propagating ancestor (ternary branch, unsigned
binary op, unsigned comparison/equality); root, concat,
unary `-`/`~`, and width-adjust concat are safe. The
hug spelling is value-exact in all measured contexts.
The monitor/native-SVA arithmetic spelling was checked
separately: `PropExpr` has no ternary and the signed
comparison wrap keeps division/remainder signed
(measured), so no monitor verdict is exposed.

Census over all 60 corpus transition systems
(`crates/ratchet-formal/examples/signdiv_census.rs`,
gated in-suite by `unknowns_c3_signdiv_census`): exactly
three components carry a signed op in the reference
step, one `bvsdiv` each, all under ternary branches --
ExecuteCL (depth 4), TopPipelineCL (depth 4),
FpDivSqrtCL (depth 1). No `bvsrem` or `bvashr` occurs
anywhere in the corpus. Encoding diff: the fix touches
only `expr_to_sv` spelling, so the other 57 reference
modules are byte-identical pre/post fix and no other
C3 verdict is touched; C1/C2/C4/CRG discharge reads the
`Expr` AST, never the SV spelling.

Exposed verdicts re-run pair-required at the original
60 s/engine cap:

| component | recorded | post-fix re-run |
|---|---|---|
| FpDivSqrtCL | Unknown | Unknown (slang addendum above: pair legs Unknown, bitwuzla/yices PASS) |
| ExecuteCL | Unknown | Unknown, unchanged: full-miter prove depth 4 z3 Unknown 60 s, cvc5 Unknown 60 s, BMC depth 6 z3 Unknown 60 s, no FAIL (`RATCHET_FORMAL_SIGNDIV=1`, under parallel load) |
| TopPipelineCL | SV-emission-refused (`imem` plain-config) | unchanged by construction: refusal is at DUT emission, the reference is never spelled |

Coverage counts unchanged: proven 34, Unknown 13,
prove-only 2, z3-only 1, harness-only 1, miter-refused
5, SV-emission-refused 4, encode-refused 0; total 60.
Original tables unrewritten.

## Refused-class attack addendum (2026-12-25)

The miter-refused 5 and SV-emission-refused 4 were
attacked component by component. Six refusals were
formal-layer gaps and are closed; three are deliberate
D1 testbench shapes and stand.

Diagnoses and fixes:

- **ArbiterCL (site-count)**: encoder defect. The
  counter-loop trip bound carried +2 slack and capped
  symbolic iterations only, encoding 7 caller sites for
  the 4-trip arbitration loop against 4 SV sites. The
  bound is now the exact worst-case trip count
  (exclusive limit ceil(span/step), inclusive
  floor(span/step)+1) and caps total iterations. Sites
  7 -> 4, step 94 -> 67.
- **UpConverterCL / DownConverterCL (param leaf)**:
  encoder defect. `PacketBeat<Bits<FROM>>` omits `P`,
  whose declared default is `()`; the encoder dropped
  defaults and substituted the same-named component
  config parameter `P = u64`, encoding a spurious
  64-bit param state leaf with no SV version signal.
  Declared type/const generic defaults are now recorded
  and applied to angle-bracketed instantiations that
  omit trailing arguments (bare struct literals still
  infer from field values). State leaves 14 -> 13 /
  9 -> 8, step 70 -> 67 / 68 -> 64.
- **PacketFifoCL (plain uninit)**: refinement guard
  defect. Poison sub-leaves (`pay_data[0].first`) looked
  up a non-existent init leaf (`pay_data.init[0].first`)
  and refused as plain uninit. The guard now derives
  the Poison field's init leaf structurally
  (`pay_data.init[0]`, `pay_out_data.init`). With the
  corpus-point invariant (FIFO head/tail/level
  relations, occupied-entry init, unbuffered output
  registers never loading, pending accepted beat riding
  a non-full FIFO; per-clause step preservation
  pair-required in `unknowns_c3_refused_class_invariant`,
  weak-invariant negative control SAT) correspondence
  is inductive. Without the invariant prove FAILs both
  engines with basecase PASS (invariant gap, not a
  divergence). Note the occupied-offset form
  `(i + depth - head) % depth`: BV subtraction wrap
  residue mod 3 is nonzero, so `(i - head) % 3` is the
  wrong offset at depth 3.
- **MultiplierCL (sign-extend)**: already closed by the
  signed-division spelling fix; miter builds, legs
  Unknown at cap under parallel load.
- **PacketDispatcherCL (SV emission)**: corpus
  specialization gap. Family callees `deq`/`peek`
  present per output (N = 4); the emitter cannot derive
  a family-callee length from the const parameter, so
  `field_len("deq", 4)` / `field_len("peek", 4)` are now
  part of the corpus specialization. Encoding unchanged
  (transition-system hash identical).
- **SinkCL / RetireSinkCL / TopPipelineCL (SV
  emission)**: deliberate D1. Sink and retire sink are
  testbench-shaped and unmarked (not synth); the top
  holds the sink as a child. Refusal by name stands;
  marking them synth is a stdlib design decision, not
  a formal-layer gap.

Encoding census diff (reverify census, before/after):
transition systems change for exactly ArbiterCL,
UpConverterCL, DownConverterCL, PacketArbiterCL
(step 120 -> 108), PseudoLruCL (3999 -> 2757),
TrueLruCL (8237 -> 3149), SeqPlruCL (6530 -> 4442),
SetAssocLruCL (16850 -> 8801), SerDivCL (235 -> 223)
and the StorageManager fixture (2580 -> 1108) -- dead
counter-loop iterations removed, plus the two param
leaves. Fifteen further components change only in the
recorded loop-bound census text (transition system
identical); 36 of 61 census lines are byte-identical.
Lean corpus regenerated (9 modules + traces).

Refinement legs at the original 60 s/engine cap, prove
depth 4, BMC depth 6, under heavy parallel load
(load 40-180; Unknowns are load-sensitive and tabled,
never green; env-gated `RATCHET_FORMAL_C3REF=1` in
`unknowns_c3_refused_class`, miter-build gate always-on
in `c3_g2_refinement_refusals`):

| component | prove z3 | prove cvc5 | BMC z3 | class |
|---|---|---|---|---|
| DownConverterCL | PASS 21 s | PASS 53 s | PASS 28 s | **proven** |
| ArbiterCL | PASS 37 s | PASS 23 s | Unknown | prove-only |
| UpConverterCL | PASS 6 s | Unknown | PASS 21 s | z3-only |
| PacketDispatcherCL | PASS 10 s | Unknown | PASS 30 s | z3-only |
| PacketFifoCL | PASS 58 s | Unknown | PASS 37 s | z3-only |
| MultiplierCL | Unknown | Unknown | Unknown | Unknown |

Coverage counts move: proven 34 -> 35, prove-only
2 -> 3, z3-only 1 -> 4, Unknown 13 -> 14,
miter-refused 5 -> 0, SV-emission-refused 4 -> 3,
harness-only 1, encode-refused 0; total 60. Original
tables unrewritten.

Merge note (same day): the Lean scanner type-resolution
mirror now carries declared generic defaults in the raw
inventory and applies them exactly as the encoder does
(angle-bracketed instantiations only; defaults resolved
against earlier parameters; const defaults
const-evaluated, failure binds nothing), with a
defaults fixture in `resolve_ty_decisions` and the
scanner corpus regenerated. Without this the mirror
refused Up/DownConverterCL payloads the encoder now
resolves.

## Unknown-13 decomposition addendum (2026-12-25)

Decomposition of the 13 Unknowns by axis, harness
`unknowns_c3_unknown13_decomp` /
`unknowns_c3_unknown13_slices` in
`crates/ratchet-formal/tests/unknowns_sliced.rs`
(env-gated `RATCHET_FORMAL_C3UNK=1`; frontend, depth,
and engine selectable, defaults are the original
flattened-opt script, prove depth 4, BMC depth 6,
pair-required z3+cvc5, 60 s/engine cap throughout; a
timeout is Unknown, tabled, never green).
ExecuteCL, GearboxCL, and FpDivSqrtCL were already
decomposed in the slang addenda above (pair legs
Unknown; GearboxCL/FpDivSqrtCL bitwuzla PASS recorded
separately); this addendum covers the other ten
(arbiter family, PacketArbiterCL, LRU shapes) with
bounds invariants supplied to the miter
(`invariant_for`: arbiter grant/lock index < N=4 and
lock_count < COUNT=2, PacketArbiterCL grant_state < 4,
PseudoLruCL packed state < 8, TrueLruCL < 64, joining
the existing SeqPlruCL/SetAssocLruCL mask bounds; all
inductive from reset for any request/touch pattern).

**Pair-required legs, flattened-opt + bounds:**
PacketArbiterCL prove cvc5 PASS 33.1 s, z3 Unknown;
the other nine prove Unknown both engines; BMC-6 z3
Unknown all ten. No FAIL. Differential control
(negated `corr_io`, BMC-6): FAIL both pair engines
for all six arbiter/Packet shapes (z3 2.8-6.7 s,
cvc5 4.6-17.2 s), so the frontend and bounds
invariant do not mask assertions there; the four LRU
mutant legs are Unknown both engines -- inconclusive
controls, recorded as such. Slang frontend probe
(PseudoLruCL): every leg Unknown including the
mutant, with ~30 s of the cap spent in the frontend
alone (30k-line miter); slang is not the LRU axis.

**Depth axis:** prove depth 2 / BMC depth 2.
ChiselLockingArbiterCL, ChiselLockingRrArbiterCL, and
CcStreamArbiterCL prove-2 z3 FAIL fast (3.8/9.9/9.4 s)
-- induction-hypothesis failures at reduced depth
(the depth-4 history constraints are load-bearing for
the locking shapes), not divergences: BMC-2 PASS for
the arbiter shapes measured (ChiselRrArbiterCL 7.6 s,
ChiselLockUntilReleaseRrArbiterCL 8.2 s,
PacketArbiterCL 4.0 s) and the mutant controls above
FAIL. PacketArbiterCL prove-2 cvc5 PASS 52.2 s, z3
Unknown. LRU prove-2 and BMC-2 Unknown both engines.

**Engine axis (diagnostic, not counted
pair-required):** bitwuzla prove-4 + BMC-6 PASS for
all six arbiter/Packet shapes (prove 6.7-12.4 s,
BMC 7.0-11.4 s, mutant FAIL 4.2-9.5 s, under load
~45); yices prove-4 PASS for the five Chisel/CcStream
arbiters (9.3-20.2 s, load ~60; PacketArbiterCL yices
Unknown under that load, some yices BMC/mutant legs
Unknown load artifacts -- the bitwuzla and pair-engine
mutant FAILs are the controls of record). The four
LRU shapes are Unknown on bitwuzla and yices as well,
prove and BMC, mutant legs included.

So the Unknown-13 splits by mechanism, not by cone
size alone: six arbiter/Packet shapes are
pair-engine-hard but bitwuzla/yices-proven (same
class as GearboxCL/FpDivSqrtCL -- closing them is the
engine-pair question, not more decomposition);
ExecuteCL is Unknown on every engine measured;
the four LRU shapes are Unknown on every engine,
frontend, and depth measured, mutant legs included
-- the helper-unroll cone itself, separable follow-up
is group/clause slices (`unknowns_c3_unknown13_slices`)
or a touch-case decomposition, neither measured here
under load.

Merge note (same day): the refused-class stream
landed first (addendum above; counts there: proven
35, Unknown 14 with MultiplierCL joining, prove-only
3, z3-only 4, miter-refused 0, SV-emission-refused
3) and shrank the LRU/PacketArbiter encodings (dead
counter-loop iterations removed: PseudoLruCL step
3999 -> 2757, TrueLruCL 8237 -> 3149, SeqPlruCL
6530 -> 4442, SetAssocLruCL 16850 -> 8801,
PacketArbiterCL 120 -> 108). Re-measured on the
merged tree, pair-required at cap under load ~40-60:
LRU four and PacketArbiterCL prove/BMC Unknown both
engines (PacketArbiterCL cvc5 PASS above was at load
~11 -- load-sensitive, tabled), mutant legs as
before (PacketArbiterCL FAIL both, LRU Unknown).
Verdict classes unchanged by this stream; coverage
counts are the refused-class addendum's. Original
tables unrewritten.

## Addendum 2026-12-25: full LTL (strong eventually/always/until)

User-identified gap vs SVA/Zaozi LTL, investigated and
landed. The property surface now carries unbounded LTL
with unrestricted nesting:

- AST (`prop::Prop`): `StrongEventually` (F),
  `StrongAlways` (G, nestable; distinct from the
  trace-bounded `Always` that unwraps at top level),
  `StrongUntil` (U), `WeakUntil` (W).
- Surfaces: combinators `s_eventually(p)`, `s_always(p)`,
  `s_until(a, b)`, `weak_until(a, b)`; `sva!` SVA
  spellings `req |-> s_eventually grant`,
  `always s_eventually grant` (fairness),
  `busy s_until done`, `busy until done`. SVA
  `s_always` stays refused by name in `sva!`: IEEE 1800
  16.12.11 makes it bounded-range only (checked under
  Verilator 5.055: "s_always range must be bounded");
  unbounded G spells `always`.
- Concrete evaluator: three-valued finite semantics.
  A strong obligation undischarged at trace end is
  undecided (`None`), never a pass; `G F p` never passes
  on a finite trace; decided-false (busy drops before
  done, G safety body violated) fails exactly.
- Native SVA emission (preferred external form):
  `s_eventually`, `always`, `s_until`, `until` spell
  natively, nested included. `NativeSva::liveness`
  flags the property and `window == u32::MAX` marks
  unbounded. Verilator differential in
  `tests/ltl.rs`: response attempt discharged at cycle
  2 (`RATCHET_SVA_PASS resp cyc=2`), pending fairness
  attempts fail at `$finish` (strong-attempt
  semantics), matching the evaluator's undecided.
- Monitor RTL and SMT monitor compilation refuse
  liveness by name (no finite window); the refusal
  names the two discharge routes below. Bounded forms
  (`eventually(n, p)`, `until(a, b, n)`, `##[m:n]`)
  are unchanged.
- Discharge (`crate::ltl`, ranking function):
  `prove_eventually_ranked` (invariant base/step,
  rank bounded below, rank strictly decreases or goal
  next tick), `prove_strong_until_ranked` (plus
  `inv /\ !goal => hold`), `prove_weak_until` (safety
  only, phase-aware invariant). Every obligation is a
  one-tick SMT query, pair-required both engines UNSAT;
  fairness/environment assumptions are named inputs
  recorded in the verdict, never proved here.
  Differential/mutation controls in `tests/ltl.rs`:
  counter eventually/s_until/weak-until proven;
  constant-rank mutation SAT on `rank-decreases`;
  fairness-gated counter proves only modulo the named
  fairness assumption and fails without it.

Boundary: no Buchi/automata product construction and
no general LTL model checking over the transition
system; liveness proof is ranking-shaped (the shape
hardware response/fairness properties take), or native
SVA handed to an external formal tool. Corpus verdict
counts unchanged by this stream.
## Engine-pair ruling addendum (2026-12-25)

Ruling (a): pair-required means **any two independent
engines** agreeing on a definite verdict, not
specifically z3+cvc5. The default pair is unchanged
(z3+cvc5); a single engine's PASS still never counts
proven; definite disagreement between any two engines
is still a hard failure; an Unknown leg neither counts
nor vetoes two agreeing definite legs. Landed in
`SolverConfig` (`agreed_verdict`, duplicate-kind
refusal -- the same engine twice is not independent)
with yices added as a supported engine kind
(SMT-LIB via `yices-smt2`, `RATCHET_FORMAL_YICES`);
boolector legs below are sby-engine legs.

Counted legs re-verified at the original 60 s/engine
cap (`unknowns_c3_engine_pair_ruling` +
`unknowns_c3_engine_pair_second_probe`, env-gated
`RATCHET_FORMAL_ENGPAIR=1`, load ~14-20; mutant =
negated `corr_io` BMC-6 under bitwuzla):

| component | prove legs PASS | BMC-6 | mutant |
|---|---|---|---|
| ChiselRrArbiterCL | bitwuzla 5.6 s, yices 6.1 s (depth 4) | bitwuzla PASS 6.6 s | FAIL 5.3 s |
| ChiselLockingArbiterCL | bitwuzla 4.3 s, yices 4.6 s (depth 4) | bitwuzla PASS 4.1 s | FAIL 3.2 s |
| ChiselLockingRrArbiterCL | bitwuzla 8.7 s, yices 9.7 s (depth 4) | bitwuzla PASS 8.6 s | FAIL 7.4 s |
| ChiselLockUntilReleaseRrArbiterCL | bitwuzla 6.8 s, yices 8.4 s (depth 4) | bitwuzla PASS 7.6 s | FAIL 6.2 s |
| CcStreamArbiterCL | bitwuzla 7.9 s, yices 9.1 s (depth 4) | bitwuzla PASS 8.6 s | FAIL 7.9 s |
| PacketArbiterCL | bitwuzla 4.4 s, yices 14.7 s (depth 4; cvc5 47.1 s and boolector 4.1 s also PASS) | bitwuzla PASS 5.4 s | FAIL 2.7 s |
| FpDivSqrtCL | bitwuzla 56.2 s, yices 51.0 s (slang, depth 2, bounds invariant) | bitwuzla PASS 54.3 s | FAIL 46.8 s |
| GearboxCL | bitwuzla 5.0 s, boolector 12.9 s (slang, depth 2; yices Unknown at cap) | bitwuzla PASS 5.0 s | FAIL 4.2 s |

All eight reclassify Unknown -> **proven**. No FAIL
divergence on any unmutated leg; no correspondence
weakening; no timeout inflation (FpDivSqrtCL legs are
near cap under load -- a timeout there is Unknown,
tabled, never green, and does not un-prove the
recorded legs).

Coverage counts move: proven 35 -> 43, Unknown
14 -> 6 (ExecuteCL, MultiplierCL, and the four LRU
shapes), prove-only 3, z3-only 4, harness-only 1,
miter-refused 0, SV-emission-refused 3,
encode-refused 0; total 60. Original tables
unrewritten.

## D1 synth decision addendum (2026-12-25)

The three remaining SV-emission refusals are closed by
a stdlib design decision, not a formal-layer workaround:
`SinkCL`, `RetireSinkCL`, and `TopPipelineCL` are now
`#[cl_component(synth)]`.

Evidence for marking rather than permanent refusal:
the capture/retire logs are fixed 64-entry register
files (no dynamic storage), every other shape is
already in the synth subset (pending slot, state
arrays, dynamic index with generated bounds assertion),
`SourceCL` (the symmetric testbench source) and `TopCL`
(pure wiring over synth children) are already
synth-marked, and the top is pure wiring. The one
unsound shape was capacity: readiness did not enforce
`count < 64`, so a 65th accept faulted on the log index
in CL and aliased under SV address truncation. Capacity
is now readiness-enforced (`SinkCL.recv` ready only
while `ready && count < 64`; `RetireSinkCL.recv` only
while `count < 64`), so overflow is backpressure --
execute's always-accept assertion fires on a full
retire log instead of an out-of-bounds write. In SV,
`SinkCL.ready` is a reset-true register; the CL poke
remains a testbench affordance. Random-legal stepping
now records zero obligation violations for all three
(the log `oob` class is retired). Encoding/Lean corpus
regeneration touches exactly the three components.

`TopPipelineCL` emission additionally needed the fetch
instance specialization in the formal harness: corpus
`imem` is all-Halt, now supplied as the packed SV
literal matching the encoder config (the recorded
`imem` plain-config refusal). The sink child is
instantiated, not externalized.

Refinement legs at the original 60 s/engine cap, prove
depth 4, BMC depth 6, capacity invariant (`count <= 64`,
pending beat rides a non-full log, log entries at/after
`count` reset-zero; without the reset-zero clauses the
RetireSinkCL boolector leg is load-sensitive at cap),
env-gated `RATCHET_FORMAL_D1=1` in
`unknowns_c3_d1_synth`, miter-build gate always-on in
`c3_g2_refinement_refusals`:

| component | prove legs | BMC-6 | mutant |
|---|---|---|---|
| SinkCL | bitwuzla PASS 23.7 s, boolector PASS 45.8 s (z3/cvc5/yices Unknown) | bitwuzla PASS 13.5 s | FAIL 10.7 s |
| RetireSinkCL | bitwuzla PASS 29.0 s, boolector PASS 56.3 s (z3/cvc5/yices Unknown) | bitwuzla PASS 24.7 s | FAIL 18.4 s |
| TopPipelineCL | z3/bitwuzla/boolector Unknown | bitwuzla PASS 37.6 s | FAIL 29.1 s |

SinkCL and RetireSinkCL reclassify SV-emission-refused
-> **proven** under the any-two-engines ruling;
TopPipelineCL reclassifies SV-emission-refused ->
Unknown, tabled (prove cone includes ExecuteCL, itself
Unknown; BMC base passes, no FAIL divergence).

Coverage counts move: proven 43 -> 45, Unknown 6 -> 7
(ExecuteCL, MultiplierCL, the four LRU shapes,
TopPipelineCL), prove-only 3, z3-only 4, harness-only
1, miter-refused 0, SV-emission-refused 3 -> 0,
encode-refused 0; total 60. Original tables
## LRU slice decomposition addendum (2026-12-25)

The four LRU Unknowns were frontend-bound, not
cone-bound. Group/clause slices do not shrink the
cone (hypothesis retained, full step spelled):
PseudoLruCL `corr_r` slice prove-4 Unknown at cap on
z3, cvc5, and bitwuzla at load ~6-11. Diagnosis, two
stacked frontend costs:

1. `obligations_bad` was spelled as a single
   398k-char line: every fault term inlined with its
   full path condition, including constant-false
   conjuncts over config-derived helper locals
   (`ways = 4`). `refine::emit_miter` now substitutes
   constant step targets via `Expr::simplify`
   (semantics-preserving by construction) into the
   step/legal/obligations/auto-inv/output spellings
   and emits one wire per obligation term.
   PseudoLruCL miter 2.94 MB -> 2.18 MB, longest line
   398k -> 10k chars.
2. The slang script's `opt -full` + `prep` cost ~33 s
   on top of ~30 s `read_slang` elaboration of the
   DUT text, so the solver never started within the
   60 s/engine cap. Lean script
   (`refine::sby_config_slang_min`: `proc -noopt`,
   `memory -nomap`, `opt_clean`) leaves the
   assertion/assumption set unchanged.

Counted legs (`unknowns_c3_lru_slang_min`, env-gated
`RATCHET_FORMAL_LRU=1`, bounds invariant supplied,
original 60 s/engine cap, any two independent
engines; mutant = negated `corr_io` BMC-6):

| component | prove-4 PASS | BMC-6 | mutant |
|---|---|---|---|
| PseudoLruCL | bitwuzla 33.1 s, boolector 32.2 s | bitwuzla PASS 35.3 s | FAIL 36.0 s |
| TrueLruCL | bitwuzla 15.2 s, boolector 14.9 s | bitwuzla PASS 16.2 s | FAIL 17.1 s |

Both reclassify Unknown -> **proven**. Differential
control: mutant FAILs under the lean script, so the
script and the obligation simplification do not mask
assertions. z3 leg on PseudoLruCL remains Unknown at
cap (recorded, does not veto under the engine-pair
ruling).

SeqPlruCL and SetAssocLruCL stay Unknown, tabled:
their DUT SV text alone (3.0 MB / 5.4 MB, helper
unroll duplicated across once/commit/reset phases)
elaborates >60 s under `read_slang` before any
solver leg, and >47 s under yosys `read -sv`
(SeqPlruCL measured). Reference-side simplification
above applies to their miters too (4.68 MB / 8.30 MB
total); the remaining cost is DUT-text elaboration,
separable follow-up is SV-emitter size (phase
duplication), not decomposition. Mutant legs
inconclusive (Unknown), recorded as such.

Coverage counts move (merged with the D1 addendum
above, which landed first at proven 45, Unknown 7,
SV-emission-refused 0): proven 45 -> 47, Unknown
7 -> 5 (ExecuteCL, MultiplierCL, SeqPlruCL,
SetAssocLruCL, TopPipelineCL), prove-only 3, z3-only
4, harness-only 1, miter-refused 0,
SV-emission-refused 0, encode-refused 0; total 60.
Original tables unrewritten.
## Unknown-5 decomposition addendum (2026-12-25)

Attack on the remaining five Unknowns (ExecuteCL,
MultiplierCL, SeqPlruCL, SetAssocLruCL,
TopPipelineCL) under the lean slang script
(`sby_config_slang_min`) and the obligation-simplified
miter, any two independent engines at the original
60 s/engine cap, harness `unknowns_c3_unknown5`
(env-gated `RATCHET_FORMAL_UNK5=1`, targets/engines/
depth/script/slice selectable; mutant = negated
`corr_io` BMC-6).

**Defect found and fixed: compound-operand SExt
spelling.** MultiplierCL BMC-6 FAILed in 8.4 s
(`corr_io` slice; corr_r/corr_rnext/auto_inv slices
Unknown) under every script (lean slang, slang,
flattened-opt). Counterexample: `Mulw` result --
DUT sign-extends the low 32 product bits, the
reference zero-extended. Root cause in
`expr_to_sv`: SExt of a compound operand (a slice)
replicated the shift-and-mask sign form
`((s >> 31) & 1'b1)`, which is 32 bits wide in SV,
so the replication made a 1024-bit concat whose
truncation zero-filled the extension. The replicated
form is now the 1-bit comparison
`(((s >> hi) & 1'b1) == 1'b1)`, with a unit
regression (`sext_compound_operand_replicates_one_bit`).
Census: corpus `.sext` sites are MultiplierCL
(slice, XLEN=64, exposed), SerDivCL (slice,
WIDTH=32 corpus point, extension is a no-op),
Booth/Saturating (simple-name operand, spelling
already exact). No other counted verdict's reference
spelling changes; C1/C2/C4/CRG read the AST, never
the spelling. The FAIL was masked before by solver
Unknown at cap, the same masking class as the
signed-division spelling defect.

**Verdicts after the fix** (prove-4 / BMC-6 /
mutant, bitwuzla unless noted):

| component | prove | BMC-6 | mutant |
|---|---|---|---|
| ExecuteCL | Unknown bitwuzla+boolector (depth 2 and 4) | Unknown | FAIL 1.7 s |
| MultiplierCL | Unknown bitwuzla+boolector (depth 2 and 4) | Unknown | FAIL 7.8 s |
| SeqPlruCL | Unknown | Unknown | Unknown (inconclusive) |
| SetAssocLruCL | Unknown | Unknown | Unknown (inconclusive) |
| TopPipelineCL | Unknown bitwuzla+boolector depth 4; depth-2 induction FAIL 32.2 s (history/invariant gap, BMC base passes) | PASS 12.0 s | FAIL 11.5 s |

No FAIL divergence remains. ExecuteCL/MultiplierCL
cones are solver-bound at both depths (64-bit
multiply/CLMUL and execute datapath); SeqPlruCL/
SetAssocLruCL were DUT-text elaboration-bound
(3.0 MB / 5.4 MB DUT, 4.68 MB / 8.30 MB miter);
re-measured on the merged SV-emitter-size tree
(DUT 1.05 MB / 1.33 MB, miter 2.75 MB / 4.20 MB)
prove-4/BMC-6 still Unknown bitwuzla+boolector,
SetAssocLruCL mutant now FAILs 48.0 s, SeqPlruCL
mutant still inconclusive -- now solver/frontend
bound at cap, not text-size bound; TopPipelineCL contains ExecuteCL and needs
a boundary invariant or the Execute cone to close.
The unknowns harness `emit_dut` now mirrors the
hierarchy-top emit (fetch all-Halt imem literal) so
TopPipelineCL builds there.

Coverage counts unchanged: proven 47, Unknown 5
(ExecuteCL, MultiplierCL, SeqPlruCL, SetAssocLruCL,
TopPipelineCL), prove-only 3, z3-only 4,
harness-only 1, miter-refused 0,
SV-emission-refused 0, encode-refused 0; total 60.

## Addendum 2026-12-25 (SV-emitter size)

The separable follow-up named above landed in the SV
emitter (`crates/ratchet-sv/src/lower.rs`), no formal
encoder or harness change:

- Sound-constant propagation: branch-local constants fold
  inside their branch and merge out soundly (a constant
  assigned under a guard never leaks past it); helper
  parameters bound to sound-constant arguments, loop
  counters in plain (no break/continue/return) unrolled
  loops, and constant helper return values propagate as
  literals. Done/brk/cont guards are omitted when no
  return/break/continue has actually been lowered yet
  (e.g. a constant-pruned early return), so constants flow
  through the common guard shape.
- Both-operands-constant binary/wrapping arithmetic folds
  to a literal; a fold that would fault in CL (plain
  overflow, div/rem by zero or MIN/-1, shift amount out
  of range) is refused and the fault assertion is emitted
  as before. Constant-index bounds assertions fold as
  before, now reached via substituted literals.
- Pure-helper CSE: identical calls at guard depth 0
  within one inline invocation reuse the first call's
  result var (both execute whenever the invocation does,
  so its fault-assert temps execute under the same
  conditions); constant-argument calls with a literal
  result and no added assert temps or cost sites cache
  per phase across invocations. Argument values are
  pinned by local assignment epochs in the key.
- Dead-temp elimination at assembly: emitter
  temps/locals/flags no emitted line reads lose decl,
  phase defaults, and simple assign lines, iterated to a
  fixpoint. Assert temps are kept (sampling block reads
  them); partial bit-select assigns count as reads.

DUT SV size at corpus specializations, before -> after:

| component | bytes before | bytes after | lines after |
|---|---|---|---|
| SeqPlruCL | 2,972,607 | 1,044,341 | 26,519 |
| SetAssocLruCL | 5,417,359 | 1,315,103 | 34,451 |
| PseudoLruCL | 1,314,502 | 382,734 | 10,301 |
| TrueLruCL | 1,304,387 | 165,925 | 4,641 |
| MultiplierCL | 426,030 | 254,926 | 4,985 |

DUT-only elaboration (`read_slang`, hierarchy, flatten,
`proc -noopt`, `memory -nomap`, `opt_clean`): SeqPlruCL
39 s (was >60 s for the DUT text alone), SetAssocLruCL
12 s. No verdict or count change in this addendum:
SeqPlruCL and SetAssocLruCL stay Unknown until a counted
miter leg runs at the original cap; that attack is the
separate Unknown-5 stream. Counts unchanged: proven 47,
Unknown 5, prove-only 3, z3-only 4, harness-only 1,
miter-refused 0, SV-emission-refused 0; total 60.
Original tables unrewritten.

## Addendum 2026-12-26 (Unknown-5 invariant strengthening)

Strengthened boundary invariants for the five Unknowns
in the unknowns harness (`invariant_for`), plus a
slang `opt -fast` script (`sby_config_slang_fast`):
constant folding across the DUT/reference boundary at
lower frontend cost than full opt/prep, assertion set
unchanged, mutant control under the same script.
Boundary is post-ONCE, so clauses are over
effective/conditional values: ExecuteCL effective
countdown (`div_rem_next` if valid) against the riding
packet's latency and op tag; MultiplierCL op-tag bound
and unclaimed request; SeqPlruCL state/cur mask bounds
with pending set bounds; SetAssocLruCL mask bounds
plus transitive-tournament (total-order) reachable
states, 24 of 64 per set, with pending set bounds;
TopPipelineCL at the all-Halt corpus point (every
occupied packet slot is the pc-0 Halt packet with
latency 1, fetch issues at most that packet, execute
never rides/flushes/drops, register file and retire
log zero, depth-2 queue shapes). Gate
`unknowns_c3_unknown5_invariant_gate`: init holds for
all five (planted false conjunct fails init);
per-clause step preservation sliced pair-required
(env-gated `RATCHET_FORMAL_UNK5_INV=1`) proven for
ExecuteCL, MultiplierCL, and TopPipelineCL (197
clauses); SeqPlruCL/SetAssocLruCL state-bound clause
z3 UNSAT, cvc5 Unknown at the 20 s sliced cap (helper
unroll cone) -- the miter asserts the invariant
thereafter in any case, so no clause silently
strengthens a counted leg.

**Verdicts** (prove-4, 60 s/engine cap, strengthened
invariant): TopPipelineCL bitwuzla PASS 45.2 s under
`opt -fast` (47.1 s full slang; lean-min and yosys
scripts Unknown, depth-2 induction FAIL before the
invariant is now Unknown lean-min / PASS bitwuzla
slang), BMC-6 PASS 23.5 s, mutant FAIL 19.3 s;
boolector/yices/z3/cvc5 Unknown at cap under every
script tried, so TopPipelineCL is bitwuzla-only, not
any-two proven. ExecuteCL, MultiplierCL, SeqPlruCL,
SetAssocLruCL prove Unknown bitwuzla+boolector under
lean-min, `opt -fast`, and full slang scripts; their
cones remain solver/frontend-bound at cap (64-bit
multiply/CLMUL, execute datapath, LRU helper unroll
elaboration). No FAIL divergence.

Coverage counts: proven 47, Unknown 4 (ExecuteCL,
MultiplierCL, SeqPlruCL, SetAssocLruCL), prove-only 3,
z3-only 4, bitwuzla-only 1 (TopPipelineCL),
harness-only 1, miter-refused 0, SV-emission-refused
0, encode-refused 0; total 60. Original tables
unrewritten.

## Addendum 2026-12-26 (LRU invariant preservation pair)

The SeqPlruCL/SetAssocLruCL strengthened-invariant
preservation legs left cvc5-Unknown in the previous
addendum now discharge pair-required. Decomposition:
preservation in fact holds unconditionally under the
caller precondition (input set/way indices in range,
the env the safety legs use), so the new
`prove_step_sliced_unconditional` slice -- goal cone
only, neither `obligations_bad` nor the legality
constraints as roots or assertions -- is sound for
preservation (dropping assumptions strengthens the
query; safety remains the separate C1 legs) and cuts
the slice from 3,125 / 7,203 assignments to
1,920 / 2,682-2,690 on state clauses and single
digits elsewhere. cvc5 remains Unknown at the 20 s
sliced cap on the state-clause helper cone, sliced
and boundary-case-split alike (z3 UNSAT ~1.2 s /
~3-4.8 s); under the any-two-engines ruling the
counted pair is z3 + bitwuzla via
`prove_step_sliced_unconditional_with_config`
(bitwuzla 0.35 s / 0.78-0.92 s per state clause).
Gate `unknowns_c3_unknown5_invariant_gate`
(env-gated `RATCHET_FORMAL_UNK5_INV=1`): all
SeqPlruCL (9) and SetAssocLruCL (26, transitive
clauses flattened) invariant clauses UNSAT both
engines at cap; init and planted-false-conjunct
controls unchanged. Differential
`unknowns_lru_preservation_unconditional_differential`:
conditional and unconditional forms agree UNSAT on a
clause both discharge (3,046 vs 3 assignments), and
a planted false goal is SAT under the unconditional
form, so dropping the fault/legality cones does not
vacuously discharge. `SlicedProof::summary` now names
the actual engines instead of hardcoding z3/cvc5.

No C3 verdict or count change: the miter legs for
SeqPlruCL/SetAssocLruCL remain Unknown at the 60 s
cap, so counts stand as in the TopPipelineCL
addendum below: proven 48, Unknown 4, prove-only 3,
z3-only 4, bitwuzla-only 0, harness-only 1,
refused 0/0/0; total 60. What
changed is the invariant the miter asserts is now
itself preservation-proven pair-required for both
LRU wrappers, as it already was for ExecuteCL,
MultiplierCL, and TopPipelineCL. Original tables
unrewritten.

## Addendum 2026-12-26 (TopPipelineCL second engine)

TopPipelineCL second-engine attack: group slices
(corr_io/corr_rnext/inv/auto_inv/corr_r) boolector
Unknown at cap under `opt -fast` (hypothesis retained,
cone does not shrink); depth-2 boolector/yices/z3/cvc5
Unknown; abc pdr and aiger suprove timeout. Frontend
is not the wall (read_slang + opt -fast 4.7 s). New
script `sby_config_slang_optfull` (`opt -full`, no
`prep`): prep transforms hurt this cone, opt -full
alone shrinks it enough. Counted legs (prove-4,
60 s/engine cap, strengthened invariant, harness
`unknowns_c3_unknown5` script=optfull, load ~70):
boolector PASS 55.7 s, bitwuzla PASS 46.9 s, BMC-6
boolector PASS 23.6 s, negated-corr_io mutant FAIL
18.2 s. TopPipelineCL is any-two proven.

Coverage counts: proven 48, Unknown 4 (ExecuteCL,
MultiplierCL, SeqPlruCL, SetAssocLruCL), prove-only 3,
z3-only 4, bitwuzla-only 0, harness-only 1,
miter-refused 0, SV-emission-refused 0,
encode-refused 0; total 60. Original tables
unrewritten.

## Addendum 2026-12-26 (Execute/Multiplier decomposition)

ExecuteCL/MultiplierCL cone attack. Full miters and
group slices (`corr_io`/`corr_rnext`) are Unknown at
the 60 s/engine cap under opt-full (depth 2 and 4,
bitwuzla+boolector; ExecuteCL depth-1 induction
FAIL, hypothesis not 1-inductive): a group slice
still asserts full `corr_r`, so its cone is the full
cone. New multi-term decomposed slices in
`emit_miter_sliced`: terms joined by `+`, hypothesis
exactly the named `corr_r` clauses plus
`auto_inv`/`inv`, `assume:` terms hypothesis-only
(assumed past for `corr_r`, now for
`corr_rnext`/`corr_io`, never asserted), initstate
assumption mirroring the hypothesis subset.
Soundness is simultaneous induction over a coverage
checklist (every clause asserted in some slice,
every assumed clause asserted in some slice),
checked in `unknowns_c3_decomposed`
(env-gated `RATCHET_FORMAL_DECOMP=1`); a too-small
hypothesis FAILs spuriously, never unsoundly
(ExecuteCL control without register hypothesis FAIL
9.8 s). Slice refusals by name extended to empty/
unknown/out-of-range multi-term and non-clause
`assume:` terms; duplicate terms define one wire.
Harness mutant wire is selectable
(`RATCHET_FORMAL_UNK5_MUTANT_WIRE`) so each slice
carries a negated-clause differential control. New
script `sby_config_slang_abc` (`opt -full` + ABC
AIG rewriting), measured on the prod slices below.

**ExecuteCL any-two proven by decomposition**
(opt-full, prove-4, 60 s/engine cap, load ~70;
counted legs `unknowns_c3_decomposed`): datapath
(result/regs-next slot, hypothesis registers+cur)
bitwuzla PASS 5.2 s, boolector PASS 51.5 s, BMC-6
PASS 7.9 s, mutant FAIL 2.8 s; control-b1
(cur/countdown/flush/counters + control io/next)
PASS 8.0/44.6 s, BMC-6 PASS, mutant FAIL;
control-b2 (next-boundary registers) PASS 2.8/3.1 s,
BMC-6 PASS, mutant FAIL; regs-rnext (register
preservation from proven next-boundary
correspondence, assumed) PASS 2.6/3.2 s, BMC-6 PASS,
mutant FAIL. Coverage complete: corr_r 22,
corr_rnext 40, corr_io 7 clauses asserted, every
assumed clause asserted in another slice. Direct
register-preservation slices without the rnext
hypothesis are Unknown on every engine/script/depth
tried; the rnext hypothesis is what closes it.

**MultiplierCL stays Unknown, prod clauses the named
hole.** Decomposed slices any-two proven: control
(opt-full) PASS 9.1/9.2 s, BMC-6 PASS, mutant FAIL;
io (lean-min, hypothesis datapath registers) PASS
13.2/14.9 s, BMC-6 PASS, mutant FAIL; clmul
(lean-min) PASS 31.2/33.7 s, BMC-6 Unknown at cap,
mutant FAIL; clmulr (lean-min) PASS 23.1/28.7 s,
BMC-6 Unknown, mutant FAIL. Coverage complete
(corr_r 12, corr_rnext 13, corr_io 7). The remaining
prod_hi/prod_lo slices (single-clause, hypothesis
request slot) are Unknown at cap on bitwuzla,
boolector, z3, cvc5, and yices under lean-min,
opt-fast, opt-full, full slang, and abc scripts at
depth 2 and 4 (depth-1 induction FAIL), BMC-6
Unknown, mutant FAIL: 64-bit multiply equivalence
is the wall, isolated to two clauses. No FAIL
divergence anywhere.

Coverage counts: proven 49, Unknown 3
(MultiplierCL, SeqPlruCL, SetAssocLruCL), prove-only
3, z3-only 4, bitwuzla-only 0, harness-only 1,
miter-refused 0, SV-emission-refused 0,
encode-refused 0; total 60. Original tables
unrewritten.

## Addendum 2026-12-26 (Multiplier prod decomposition lemma)

MultiplierCL prod_hi/prod_lo, the named hole of the
previous addendum, close by decomposition. The
request-slot-only hypothesis
(`corr_r[3|4]+assume:corr_r[7..11]+corr_rnext[3|4]`)
is Unknown at the 60 s/engine cap on every
engine/script/depth tried, and measured alternatives
do not close it either: output bit-range sub-slices
(16/32-bit ranges of each prod clause), smtbmc
`--nopresat` (word-level bvmul retained), depth 2/3,
and pono k-induction/IC3-bits over the BTOR2 miter
(corr clauses Unknown; negated-clause mutant SAT, so
the route is live, not masking). A chunked-product
identity lemma (64-bit product = 32/16-bit partial
products) is Unknown at cap on bitwuzla/z3/cvc5 as a
standalone SMT query; a multiply-congruence lemma
(equal operands => equal 128-bit product) is UNSAT
instantly any-two as a standalone SMT query, and its
assumption instance in the prod slices closes BMC-6
but not prove at cap with the request-slot
hypothesis.

The decomposition lemma that closes the prod slices
is the full correspondence hypothesis:
`corr_r[3|4]+assume:corr_r+corr_rnext[3|4]`
(lean-min script). The prod clause follows from full
state correspondence, and every assumed `corr_r`
clause is asserted in some slice of the decomposition
(control 0,1,2,7,8,9,10,11; prod_hi 3; prod_lo 4;
clmul 5; clmulr 6), so the simultaneous-induction
composition and coverage checklist are unchanged in
form; the checklist now expands `assume:corr_r` to
all 12 clauses and verifies each is asserted
somewhere. No lemma assumption is carried: with the
full hypothesis the congruence-lemma instance is
unnecessary (measured PASS with and without it), so
the counted slices assume only correspondence clauses
discharged by sibling slices. A too-small hypothesis
still FAILs/Unknowns spuriously, never unsoundly.

Counted legs (`unknowns_c3_decomposed`,
`RATCHET_FORMAL_DECOMP=1`, prove-4, 60 s/engine cap,
full run 654 s under parallel load): mul-prodlo
bitwuzla PASS 12.7 s, boolector PASS 13.9 s, BMC-6
PASS 13.7 s, negated-clause mutant FAIL 12.3 s;
mul-prodhi bitwuzla PASS 13.2 s, boolector PASS
15.8 s, BMC-6 PASS 16.4 s, mutant FAIL 14.0 s.
All other ExecuteCL/MultiplierCL slices PASS any-two
in the same run (clmul/clmulr BMC-6 Unknown at cap,
mutant FAIL, as before); coverage complete
(ExecuteCL corr_r 22/corr_rnext 40/corr_io 7,
MultiplierCL corr_r 12/corr_rnext 13/corr_io 7).
**MultiplierCL is any-two proven by decomposition.**
No FAIL divergence anywhere.

Coverage counts: proven 50, Unknown 2
(SeqPlruCL, SetAssocLruCL), prove-only 3, z3-only 4,
bitwuzla-only 0, harness-only 1, miter-refused 0,
SV-emission-refused 0, encode-refused 0; total 60.
Original tables unrewritten.

## Addendum 2026-12-26 (LRU decomposition)

SeqPlruCL/SetAssocLruCL cone attack. The wall was
elaboration, not the solver: the emitter's
combinational phases (once/commit/reset, helper
bodies inlined as decision trees) make `proc_mux`
-- yosys AST and slang-internal alike -- consume
the 60 s/engine cap before solving (SeqPlruCL
miter frontend ~95 s, `proc_mux` ~60 s;
SetAssocLruCL ~34 s frontend plus prep, induction
Unknown at cap). `proc -nomux` leaves `$proc`
cells sby prep refuses; `read_verilog -sv` is
worse. New `refine::ssa_comb_sv`: DUT
`always_comb` processes rewritten to SSA
continuous assigns (fresh version per assignment,
branch merges as muxes on the condition wire,
partial assignments as concat/mask-insert over the
previous version), then literal/single-use/dead
versions inlined to a fixpoint and dead final temp
assigns dropped (SeqPlruCL miter 2.75 MB -> SSA
2.66 MB, SetAssocLruCL 4.21 MB -> 4.06 MB; kept
versions ~5.2k SetAssocLruCL). Refused by name:
unparsed combinational line, missing declared
width, latch-risk variable. Assert-temp (`a_*`)
assignments are dropped, so SSA text must not be
used with `RATCHET_SV_ASSERT` defined (formal
miter scripts never define it). New script
`sby_config_slang_ssa` (`read_slang`, flatten,
`opt_muxtree`, `opt_clean`; no `proc`/`memory`).
Differential: `unknowns_c3_ssa_differential`
(PipeValidCL full miter prove PASS bitwuzla+
boolector under SSA text, negated-clause mutant
FAIL, refusal names pinned).

Second wall: asserting the strengthened invariant
in every slice re-proves preservation inside each
slice cone (SetAssocLruCL state slice induction
Unknown at cap asserted, ~20 s solver assumed).
New slice term `assume:inv`: invariant as
induction hypothesis instead of asserted past
wire, refused by name with no supplied invariant.
Sound composed with the separately discharged
invariant init + preservation proof
(`unknowns_c3_unknown5_invariant_gate`,
pair-required z3+bitwuzla for both LRU
components); `auto_inv` remains asserted.

**SeqPlruCL any-two proven by decomposition**
(SSA text, muxtree script, prove-2, BMC-4, 60
s/engine cap; counted legs
`unknowns_c3_decomposed` prefix `seq-`): state0-3
slices (assert state[i], hypothesis cur_state +
slots -- update writes
`plru_next(current_state, ...)`), cur slice
(hypothesis state + access slot), slots slice
(hypothesis state + cur; slot corr_r, slot
corr_rnext, corr_io) -- all bitwuzla+boolector
PASS 21.0-36.0 s, BMC-4 PASS 19.9-34.9 s,
negated-clause mutant FAIL 20.6-38.2 s (load
~14-24).
Coverage complete: corr_r 12, corr_rnext 14,
corr_io 6 asserted, every assumed clause asserted
in another slice, invariant hypothesis discharged
by the preservation gate.

**SetAssocLruCL any-two proven by decomposition**
(same script/depth/cap; counted legs prefix
`set-`): state0/state1 slices (hypothesis slots),
slots slice (hypothesis state; slot corr_r, slot
corr_rnext, corr_io) -- all bitwuzla+boolector
PASS 35.0-53.1 s, BMC-4 PASS 33.8-50.1 s, mutant
FAIL 32.1-53.9 s (load ~6-25; legs are
load-sensitive -- one boolector leg was Unknown
at cap under load ~30 before short SSA version
names cut frontend parse ~2.5 s). Coverage complete:
corr_r 17, corr_rnext 21, corr_io 8. BMC-6 on the
state slice is Unknown at cap under load
(frontend+prep ~35 s fixed), hence BMC-4 for SSA
slices; prove-2 basecase covers reset
correspondence.

Coverage counts: proven 52, Unknown 0, prove-only
3, z3-only 4, bitwuzla-only 0, harness-only 1,
miter-refused 0, SV-emission-refused 0,
encode-refused 0; total 60. Original tables
unrewritten.

## Remaining-8 closure addendum (2026-12-27)

Attack on the last non-proven classes after Unknown
reached 0: prove-only 3 (ChiselArbiterCL,
PrimArbiterFixedCL, ArbiterCL -- both original engines
prove, BMC base Unknown under load), z3-only 4
(SerDivCL, UpConverterCL, PacketDispatcherCL,
PacketFifoCL -- z3 prove + BMC, cvc5 Unknown),
harness-only 1 (SyncFifoBufferedCL -- induction FAIL,
BMC-clean, invariant gap). Counted legs in
`unknowns_c3_remaining8` (env-gated
`RATCHET_FORMAL_REM8=1`), full miter, lean slang
script (`sby_config_slang_min`), prove-4, BMC-6,
mutant = negated `corr_io` BMC-6, original
60 s/engine cap, any two independent engines
(bitwuzla+boolector), load ~2-4:

| component | prove-4 bitwuzla | prove-4 boolector | BMC-6 | mutant |
|---|---|---|---|---|
| ChiselArbiterCL | PASS 0.9 s | PASS 1.0 s | PASS 1.4 s | FAIL 0.8 s |
| PrimArbiterFixedCL | PASS 1.0 s | PASS 1.0 s | PASS 1.4 s | FAIL 0.9 s |
| ArbiterCL | PASS 1.2 s | PASS 1.1 s | PASS 1.5 s | FAIL 0.9 s |
| SerDivCL | PASS 6.7 s | PASS 9.0 s | PASS 15.7 s | FAIL 5.0 s |
| UpConverterCL | PASS 0.7 s | PASS 0.7 s | PASS 0.8 s | FAIL 0.7 s |
| PacketDispatcherCL | PASS 2.1 s | PASS 1.9 s | PASS 2.7 s | FAIL 1.5 s |
| PacketFifoCL | PASS 4.4 s | PASS 2.9 s | PASS 1.6 s | FAIL 1.1 s |
| SyncFifoBufferedCL | PASS 2.0 s | PASS 1.8 s | PASS 0.8 s | FAIL 0.7 s |

No decomposition was needed for the first seven: their
tabled classes were z3/cvc5-and-load artifacts of the
original sweep, not cone walls -- under the any-two
ruling the full miter proves in seconds. UpConverterCL
and PacketFifoCL keep their refused-class invariants;
the other five need none.

SyncFifoBufferedCL (corpus point DEPTH=4, T=u64)
closes with a strengthened boundary invariant
(`sync_fifo_buffered_invariant` in
`tests/unknowns_sliced.rs`, mirrored in `tests/c3.rs`
`invariant_for`): inner FIFO depth 3
head/tail/inner_level relation
(`tail = (head + inner_level) % 3`), occupied inner
entries Poison-initialized, the unused fourth storage
slot never initialized, output register initialized
when `out_valid`, pending claims riding their guards
(push presented only inner-not-full, pop only
`out_valid`, neither consumed at the post-ONCE
boundary). Init holds (checked in the counted test);
per-clause step preservation pair-required z3+cvc5,
13/13 clauses UNSAT at the 20 s cap
(`unknowns_c3_unknown5_invariant_gate` with
`RATCHET_FORMAL_UNK5_INV_TARGETS=SyncFifoBufferedCL`).
Differential controls in the counted test: the same
miter without the invariant FAILs induction
(bitwuzla 1.7 s, basecase PASS -- the harness-only
gap), so the invariant is load-bearing and the lean
script does not mask assertions; SerDivCL, the
largest cone, also proves under the opt-full script
(bitwuzla PASS 10.7 s), so the verdict is not a
lean-script artifact.

Coverage counts: proven 52 -> 60, Unknown 0,
prove-only 3 -> 0, z3-only 4 -> 0, bitwuzla-only 0,
harness-only 1 -> 0, miter-refused 0,
SV-emission-refused 0, encode-refused 0; total 60.
Every corpus component is now any-two proven. Original
tables unrewritten.
