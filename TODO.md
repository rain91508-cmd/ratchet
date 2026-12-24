# Ratchet TODO

Open items, in the order they were logged. Each item states the goal,
the boundary, and what is known about its size. Nothing here is
scheduled; items are taken up on the maintainer's word.

## 1. Interface-only access to subcomponents — DONE (2026-12-22)

Remove direct access to subcomponent member variables. A component
reaches its subcomponents only through interfaces (callee/caller
methods and `bind`); testbench code may still access component
internals directly for checking and observability.

Why: a parent reading a child's field inside an action is an
undeclared cross-component dependency the derived schedule cannot see.
Interface calls carry derived summaries, so every dependency is in
the schedule DAG.

Landed with the ruled defaults (spec §3 "Interface-only
subcomponent access", skill §8): in action bodies
(callee/once/commit/guard, component pure methods) the only legal
child interaction is `call`/`try_call`/`rdy` through a `#[caller]`
field (caller-array `len()` shape read included). Banned: handle
field/container read/write/clone/index/measure, `.borrow()` family,
path access through plain structs containing handles or embedded
components, non-interface touches of `#[caller]` fields, calls
through non-caller fields, helper-laundered access
(`pure::f(&mut self.child)`, helpers/callees taking or returning
wiring), wiring named in action signatures/bodies/guards, and
wiring in classified storage or caller argument/return types (a
plain `Caller` field included). Exempt: construct/bind (including
forwarding a child's callee upward), registration, trace naming,
testbench `borrow()`, and merely holding handles (empty-`#[cl_impl]`
top shape). No observability exemption: parent reads child counters
via a query callee; FST trace covers dump. Census confirmed zero
existing model rewrites.

Enforcement, three layers. Macro: `#[cl_component]` emits a
per-field class constant, `#[cl_impl]` a const assertion per
field-touch form (touch / shape-read / call) in body and guard —
compile error naming method, field, rule, and legal alternative
(generic components: evaluates on method/registration
instantiation) — plus syntactic wiring-name and borrow-family
rejection in actions, guards, and `#[cl_pure]` helpers, and
definition-site storage rejection. Elaboration: action/callee/guard
summaries touching a handle-containing field (registration probe,
containers probed elementwise — fixing a pre-existing hole where
generic container probe impls resolved element dispatch to the
empty fallback, making container handles/embedded components
invisible) or a `#[caller]` field other than through call forms /
shape reads reject; guards make no interface calls. Driver
(resolved-type backstop): storage class rules, MIR place walk
(alias-hidden and plain-struct-nested handles/components,
foreign-crate components detected via `ClComponent` impls), and
marked-signature wiring rejection; frozen `Vec<CompHandle<T>>`
sanctioned as a hierarchy-link container (skill pattern).

Evidence: derive macro-error tests
`wiring_in_classified_storage_rejected`,
`hierarchy_link_and_caller_fields_classified`,
`action_touch_forms_emit_interface_assertions`,
`legal_caller_forms_emit_call_and_control_assertions`,
`borrow_and_handle_methods_in_action_rejected`,
`wiring_named_in_action_signature_or_body_rejected`,
`guard_caller_call_rejected`, `pure_helper_wiring_rejected`;
stdlib tests `query_callee_observability_ok`,
`alias_handle_read_in_action_rejected_at_elaboration`,
`alias_handle_array_shape_read_rejected_at_elaboration`,
`caller_array_shape_and_indexed_calls_ok`; driver fixtures
`direct-handle-read`, `alias-handle-read`, `nested-handle-struct`,
`foreign-embedded-component` (reject) and `clean-hierarchy`
(accept: forwarded caller, query call, caller-array shape, frozen
handle vec, empty top impl). Suite green both profiles, driver
clean, fixtures all as expected (counts in the landing report).

Audit evidence (Codon-restrictions audit, 2026-12-21, rows
30/32/37/38): the Codon translator retired exactly these forms
model-side at real cost — wiring-as-data (interface/component
elements never values), back-references (carry via method
interface), attach handles/callback fields/dynamic children, and
component-list elements as values. Ratchet closed the channel
before models grew on it.

## 2. SystemVerilog generation from CL code — exploration done, D1–D10 ruled, P0–P3 landed, P4 topology rulings landed in spec/tests (2026-12-22)

Generate SystemVerilog directly from Ratchet CL code. The restriction
exploration is done (`docs/SV_EXPLORATION.md`), decisions D1–D10 are
ruled (2026-12-22, report §11; D9 async reset), spec §11 item 1 is
unparked, and P0 — subset checker + layout, no emitter — is landed:
`#[cl_component(synth)]` / `#[cl_component(blackbox)]` markers,
macro + driver subset checks, elaboration closure over handle-held
children, packed-layout API (`ratchet::sv`) + driver layout pass,
mandatory div/mod cost report; stdlib corpus marked synth 14/17
(SinkCL/RetireSinkCL testbench-shaped and TopPipelineCL, which holds
the retire sink, unmarked), ArbiterCL `rr_ptr` fixed to `u32`.
P1 single-component emitter (report §10) is landed in the
`ratchet-sv` crate (syn-AST lowering over source text +
specialization config; schedule-versioned signals, per-site port
groups, async reset D9(b), generated assertions, div/mod cost
report, blackbox shell), with the CL-vs-SV equivalence harness
(Verilator + Icarus, directed + seeded randomized stimulus,
mutation checks, shape ledger in `docs/SV_P1_LEDGER.md`).
Hierarchy/pipeline emission (P2) is landed: `emit_design`
elaborates `CompHandle` hierarchies into leaf/core modules plus a
flattened top wrapper (construct-parsed or explicit binds,
forwarded interfaces, caller arrays / callee families, blackbox
children, externalized unmarked children such as the pipeline
retire sink), verified CL-vs-SV in `tests/hierarchy.rs`; see the
ledger §Hierarchy. Model fuzzer landed
(`ratchet_sv::fuzz`, campaign 240/240 in the ledger). Remaining
P1 gate items: Nova StorageManager in corpus at next pin bump.
Translated basic-library blocks are in the SV equivalence corpus
(`tests/corpus_tranche.rs`, ledger section;
BufferValidReadyCL via `emit_design` in `tests/hierarchy.rs`).
P3 polish is landed: array/Vec of PendingBatch and Next,
drain/as_slice/iter as values, freed-before-set exact CL mirror,
classed fault assertions with negative tests
(`tests/assertions.rs`; assertions now fire in Verilator sim
without --assert), blackbox per-site caller groups + stub-body
equivalence, bit-count family, const-position `!`, sugar
rejected matching CL. Remaining named holes are ledgered with
reasons. P4 topology rulings (user,
2026-12-22, both option (a) — topology is config) are landed in
spec v0.13 (§1, §3 "Topology is config", §11 item 1) with ruling
behavior tests in `crates/ratchet-sv/tests/p4_rulings.rs`:
`Option<CompHandle<T>>` is design-time specialization (absent
child + its binds do not exist, no tied-off semantics, two
configs are two designs; a caller site/bind targeting the absent
child is an elaboration/emission error naming it), and
conditional wiring takes an elaboration-constant condition only
(non-constant = spec-stated named error, ruled spec, no longer
ledgered as a hole). Emitter status against the rulings:
integrated (P4) — absent-Option emission (no instance/module/
ports/stub), two-config specialization, caller/bind-to-absent
error naming the child field, present `unwrap()` bind target,
const-condition wiring both branches, and the non-constant
named error all behave as ruled (p4_rulings 5/5; the superseded
absent-Option assertion in `tests/hierarchy.rs` updated).
P4 mechanical holes status (2026-12-22): batch drain/iter
adapters + indexing, local batch/Poison metadata, zero-length
degenerate, cross-crate `cl_pure` descriptor recognition, and
repeated caller-site per-instance groups are closed in the
emitter/driver (ledger §Named holes); residuals stay named
there (collect/sum/product, zero-length caller array, blackbox
mutual-exclusion obligation, CL purity whitelist widening for
local batch/Poison construction).
P5 named-holes status (2026-12-22): collect terminals lower
(bounded array/batch/snapshot + ()/Option<()>; collect_len
faults), sum/product stay named matching CL (not
whitelist-admitted, profile-flip); whole-array batch/next
iter/as_slice/first/last/get + bare element/array snapshots
lower; sim.add-less registration inferred at unambiguous
handle uses (ambiguous = named error with fix); D1 unmarked
mixed diagnostic names path + fixes, D1 not weakened; CL
purity whitelist admits local PendingBatch/Poison
construction (fixtures 44/44); tranche 7-13+/RAM/arith
blocks in SV corpus (tests/corpus_p5.rs, 76 tests) — corpus
found and fixed FIR emitter panic (128-bit bound overflow)
and fp_round overflow divergence (helper-call return
inference), plus turbofish/type-inference/unroll-bound/
cross-module-pure/associated-const/generic-default/macro-twin
classes, all moved to Verilator+Icarus equivalence. Remaining
named: sum/product, heap collect targets, zero-length caller
array, blackbox mutual-exclusion obligation, float/char/str/
Box/Vec storage, match guards, recursion, data-dependent
bounds, usize index domain (clean-rejection fixtures). The exploration
questions below are kept as the record of what was asked; answers
are in the report.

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
  models, cycle by cycle — a CL-vs-SV equivalence fixture, named
  explicitly (audit row 73: Python-only verification did not gate
  compiled semantics; SV-only or CL-only verification must not gate
  the other).
- Bitstruct packing (audit row 15): a struct of `Bits` fields is
  manual packing today; SV generation needs a packed-struct
  mapping rule (field order, total width, slice/concat lowering).
- Control flow Ratchet leaves open today (audit rows 74-77):
  data-dependent loop bounds and recursion in helpers
  (termination is convention), division/modulo and float cost,
  early `return`/`?` across interface calls, `match` on payload
  enums, `usize`/plain-int width truth, `Option<T>` in storage,
  arrays of structs, `Poison`/`uninit` reset behavior.

Properties already in Ratchet's favor: elaboration-time fixed-size
storage, no dynamic allocation, derived schedule with ambiguity
rejected, purity enforced, single clock with synchronous reset.

## 3. Automatic multithreaded execution of independent methods — LANDED (2026-12-22, toggleable, default off)

Execute independent methods/actions in parallel across threads to
speed up simulation, automatically — no model annotations, no
parallelism constructs in model code.

Landed as spec §6 "Parallel execution" (v0.14):
`Sim::set_parallel_threads(n)` / `set_parallel(bool)`, default
off, serial path unchanged when off, toggleable between ticks.
Answers to the questions below, as built: level-synchronous
execution (longest-path DAG levels, interval batches in schedule
order with pairwise-disjoint physical touch sets — own component
plus callee targets, `rdy` included) on a persistent worker pool
with the caller participating and a barrier per batch; externals
are serial steps at their schedule position; COMMIT/reset stay
serial. Granularity gate `set_parallel_min_actions` (default 32
`#[once]` actions) keeps small models serial; pool spawns lazily.
`Rc<RefCell>` storage is not redesigned: soundness rests on
disjoint touch sets + unique calling action + checked-body purity
(no statics/`unsafe`/interior mutability), documented at the one
unsafe wrapper (`ExecPtr` in `sim.rs`). Determinism: results,
cycle counts, and FST samples identical across thread counts
(tests in `crates/ratchet-stdlib/tests/parallel.rs`); faulting
batch reports the earliest fault in schedule order, no later
batch/level runs, cycle neither sampled nor advanced, same-batch
peers complete (no rollback). Measurement harness:
`crates/ratchet/examples/parallel_bench.rs` (numbers in the
landing report). Remaining, if demanded: parallel COMMIT
(per-component units commute, §6), finer-than-level ready-set
scheduling, per-action work estimation for the gate.

Why Ratchet is positioned for it: the derived schedule DAG already
computes action independence, and ambiguity rejection means any
linear extension of that DAG is result-invariant, so parallel
execution of incomparable actions is semantics-preserving by
construction. The scheduler already knows what may run concurrently;
today it just runs it sequentially.

Questions to answer when taken up:

- Thread pool vs level-synchronous execution: a persistent pool fed
  from the DAG ready set, or barrier-synchronized levels (all
  actions at one DAG depth, then commit) — which fits the
  once/commit cycle structure and the interface-call mechanism.
- Granularity threshold so small models do not pay synchronization:
  per-action work estimate or action-count cutoff below which
  execution stays single-threaded.
- Component storage is Rc<RefCell>, which is not Send: interior
  mutability redesign (Send-safe storage, unsafe partitioning
  proofs) or per-thread partitioning of the component tree, and
  what each does to the borrow discipline and the driver checks.
- Deterministic result and trace ordering: results must not depend
  on thread timing; trace/FST records emitted in schedule order,
  not completion order.
- Fault/panic propagation across threads: a faulting action on a
  worker thread surfaces identically to the single-threaded fault,
  with no partial cycle committed.
- FST sampling unchanged: sample points and values identical to
  single-threaded execution.
- Measurement on a large model before/after: speedup and
  synchronization overhead on a model big enough to matter, as the
  gate for keeping the machinery.

P1 gate criteria (user concern 2026-12-22: testcase coverage): shape-coverage ledger (lowering shapes exercised vs enumerated, holes named) — DONE (`docs/SV_P1_LEDGER.md`); mutation checks (break vis wiring / refill bubble / slot equation / reset-commit, fixture must catch) — DONE (emitter mutation flags, all four caught; pure-state commit-transform hole closed by reset-phase commit comb, ledger §Named holes); model fuzzer (random in-subset components, CL-vs-SV cycle compare) — DONE (`crates/ratchet-sv/src/fuzz.rs`, campaign 240 models x 220 cycles, 78 shapes, 2 emitter bugs found+fixed; ledger §Model fuzzer); Nova StorageManager in corpus at next pin bump — OPEN; translated basic-library blocks (tranche 1-6) in the SV equivalence corpus — DONE (`tests/corpus_tranche.rs`; BufferValidReadyCL via hierarchy emission).

## 4. KDB generation for WHAT integration — CL layer landed (2026-12-22)

Landed as the `ratchet-kdb` crate (`emit_kdb` / `write_kdb` from a
live elaborated `Sim`, `emit_kdb_snapshot` from the new
`ratchet::design` snapshot export), with the contract, mapping, and
answers to the questions below recorded in `docs/KDB.md`. In short:
CL layer is the v1 source of truth (SV layer is a follow-on);
naming is the shared FST naming pass, so KDB paths match the FST
trace exactly (synthetic `TOP` root only when the design has
several top-level scopes); drivers are field-level from derived
summaries (action/method reads drive writes, argument/`ret`/`rdy`
through the interface equations, auto-commit and pending
invalidation explicit, constant sentinel otherwise); delivery is a
separate crate with dependency-free encoding (hand-rolled protobuf
+ raw-block zstd frame); source locations are a generated
placeholder listing, since the live records carry none.
Verification parses the payload with an independent decoder (the
WHAT loader silently substitutes a mock on decode failure) and
asserts format invariants plus exact KDB/FST signal match and the
execute → redirect → fetch driver chain on the pipeline
(`crates/ratchet-kdb/tests/pipeline_kdb.rs`); loading the pair in
WHAT itself remains the manual end-to-end check. The original item
text follows as the record of what was asked.

Support generating a KDB (design database with driver information,
KDB-compatible format) from a Ratchet design, to prepare integration
with the WHAT project: WHAT loads KDB + FST waveforms into its
existing framework for hierarchy browsing, signal/driver tracing, and
waveform display. Ratchet already emits FST traces and, via
ratchet-sv, synthesizable SV with schedule-versioned signals; the
missing piece is the static design database WHAT consumes alongside
the waveform.

Questions to answer when taken up:

- KDB format contract: exact schema WHAT expects (hierarchy tree,
  scopes, signal declarations with widths/types, driver/load
  relations per net, source locations), versioned against WHATs
  loader; what the Icarus tgt-kdb target emits as reference.
- Source of truth: derive from the elaborated CL design (components,
  fields, pending/batch/next, caller/callee wiring) or from the
  emitted SV netlist (schedule-versioned wires, port groups) — or
  both layers with a mapping, so WHAT can show CL-level structure
  and SV-level drivers.
- Driver information: per-signal driver identification (which action
  / callee site / commit block drives each version), fanout/loads,
  and how pending vis classes and per-site port groups present.
- Name stability: KDB signal paths must match FST trace paths
  exactly (same naming pass), across specialization configs.
- Delivery form: ratchet-kdb crate or ratchet-sv output mode;
  generation from source text + config like the emitter, or from a
  live Sim elaboration.
- Verification: load generated KDB + FST in WHAT, walk hierarchy,
  trace a driver chain end to end on the pipeline design; checker
  script in the WHAT style.
