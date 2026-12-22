# SV P1 ledger — single-component emitter + equivalence harness

Status: P1 landed in `crates/ratchet-sv` (syn-AST emitter, D10) with
the CL-vs-SV equivalence harness in
`crates/ratchet-sv/tests/equivalence.rs`. Decisions D1–D10 from
`docs/SV_EXPLORATION.md` §11 are honored as ruled, including D9(b)
async reset. Hierarchy/pipeline emission (P2) is landed in
`crates/ratchet-sv/src/hier.rs` with equivalence in
`crates/ratchet-sv/tests/hierarchy.rs` (§Hierarchy below).

## How the emitter obtains definitions

Source-text syn-AST lowering. The caller passes the Rust source
files defining the component (plus payload structs/enums,
`#[cl_pure]` helpers, constants) and an `EmitConfig`
specialization: generic type parameters, const generics,
frozen-`Vec` field lengths, plain config-field values, callee
`method_sites`, and `order_before` schedule witnesses. This works
for the stdlib corpus (pass `crates/ratchet-stdlib/src/lib.rs` /
`pipeline.rs` text) and for a user crate (`include_str!` of the
model file) with no proc-macro metadata channel and no nightly
driver. Packed layout follows `ratchet::sv` exactly; `Ty::layout`
converts to the P0 `TypeLayout` for cross-checking against
`Sim::sv_layouts` / driver layout facts. No driver changes were
needed for P1.

## Lowering shape

One component → one module, `clk` + async active-high `rst`
(D9(b)): `always_ff @(posedge clk or posedge rst)`. CL runs
COMMIT before the first ONCE, so reset values are the commit
transform of the defaults: when commit blocks exist they are
lowered a third time over reset inputs (state defaults, empty
slots/batches, invalid next fields) into a reset-phase
`always_comb` computing `*_rd` wires (all inputs constant, so
`*_rd` constant-folds for synthesis), and the reset branch loads
`*_rd` for state a commit block writes (including Poison payload
+ init bit), `*_valid_rd` / `*_count_rd` for slots/batches.
State no commit writes resets to its default; Poison payload and
slot payload registers are otherwise not reset (D5, init-bit
tracking only, one bit per element for `[Poison<T>; N]`; a payload
register is reset-loaded only if a commit block writes it, a
phase-illegal shape the emitter lowers anyway). Reset-phase
assertion temps are sampled while `rst` is held, so an
initial-COMMIT fault (overflow, empty-slot consume, uninit Poison
read) fires at reset and not after it. Equivalence is stated
under edge-aligned reset.

The derived schedule (§5) is recomputed from parsed summaries and
`vis` classes. Callee methods and `#[once]` blocks lower in
schedule order into one `always_comb` (ONCE phase); `#[commit]`
blocks into a second `always_comb` computing next-state from the
final ONCE versions (the edge ending cycle N is COMMIT of tick
N+1); registers update in the `always_ff`. Pending slots, batches,
and `#[next]` fields are version variables threaded procedurally
in schedule + program order — the §3.1 versioning principle made
literal. Consequences that fall out rather than being
special-cased: `vis = bypass` readers see the post-set version,
`vis = pipe` readers the pre-set version, the bypass refill
bubble (derived `ready` evaluated before the consumer's claim
exists), pipe refill (`ready` sees the claim), and
`valid_d = final_valid && !final_consumed` over the
end-of-ONCE-plus-COMMIT final version (the audit correction; the
OR-of-events form is wrong for set-then-consume in one ONCE).

Interfaces are ready/valid port groups: one per callee method (per
family index; per textual call site via `method_sites`, chained in
program order inside the callee), and one per textual
`call`/`try_call`/`rdy` site on each `#[caller]` field. Return
values are output data (`<prefix>_ret`, meaningful when the site
fires). Faults (overflow, OOB index, shift, div-by-zero, contract
violations, Poison init) become generated assertions sampled at
the clock edge under `` `ifdef RATCHET_SV_ASSERT `` (D3/D5);
synthesis wraps/truncates. Div/mod sites are collected into the
mandatory cost report (D4), also printed in the generated header.
Blackbox components (D8) emit a port-group shell with stub assigns
so the shell elaborates standalone; the body is external.

Every unlowerable shape is a named error, never a silent skip.

## Equivalence harness

Same stimulus drives the CL model (external caller handles via
`tick_parts`, sink/source components for caller fields) and the
generated SV (generated testbench under Verilator `--trace-fst`,
Icarus as secondary check). Per cycle, where CL can observe them:
callee `ready`/`ret`, caller fired transfers and valid-under-ready,
and selected internal registers/slot versions via hierarchical
probes sampled at end of SV cycle (= CL state after that tick's
ONCE). Under backpressure the CL interface cannot observe a caller
attempt; the held value is covered by internal probes and the
eventual fired arg. One FST leaf diff (wellen) checks Verilator
waveform leaves against CL values cycle-by-cycle.

Tool discovery: `RATCHET_SV_VERILATOR` / `VERILATOR_ROOT` / `PATH`,
`RATCHET_SV_IVERILOG` / `PATH`. Absent tools print an explicit
SKIP line (never a silent pass); `RATCHET_SV_REQUIRE_TOOLS=1`
makes absence a failure. Emission-only tests always run.

Corpus + fixtures verified (directed prefix + seeded randomized
ready/valid toggling, seeds recorded in the test source and
printed per run): Bypass/Pipe/Normal queues (N=4, Normal also
N=2), IncrStage, DelayPipeDeq D=0/1/3, DelayPipeSend D=0/1/3,
ArbiterCL fixed + round-robin (N=3), SourceCL, FetchCL (demo
program imem), DecodeCL, ExecuteCL, and fixture components for
PendingBatch (capped alloc multi-site, len guard + double push),
pure helpers incl. `&mut` field form, payload enum/struct,
peek_mut, multi-site callee+caller, Bits<12>, standalone Next
with take, div/mod cost. Roughly 6,000 component-cycles per tool,
each compared cycle-by-cycle under both Verilator and Icarus.

Mutation checks (emitter flags in `EmitConfig.mutations`, mutated
emission labeled in the SV header): `break_vis` (swap vis classes),
`break_refill_bubble` (derived ready uses end-of-cycle claim),
`break_slot_equation` (`valid_d = final_valid`). Each is caught
by the IncrStage fixture at a named cycle/signal while the
unmutated emission passes on the same stimulus.

## Shape-coverage ledger

Each emission returns the set of lowering shapes it exercised
(`Emitted.shapes`). Enumerated shapes and where they are
exercised (C = stdlib corpus, F = fixture, Z = model fuzzer, — = not yet exercised):

| Shape | Exercised |
|---|---|
| async-reset, schedule-versioned-signals, slot-equation | C+F (every emission) |
| commit-reset-comb | C+F+Z (every component with a commit block; CommitCounterStage fixture, fuzzer commit-counter variant) |
| state-register, state-read, state-write | C+F |
| config-specialized | C (Arbiter policy, Source base/limit, Fetch imem) F (DivStage divisor) |
| pending-slot, pending-slot-array | C+F |
| slot-set, slot-consume, slot-peek, slot-valid-test | C+F |
| slot-peek-mut, slot-payload-write | F (PeekMutStage) |
| slot-consumed-test, slot-try-consume | Z (fuzzer) |
| slot-set-sugar | — (emitter lowers it; CL macro rejects assignment sugar, so no CL-valid model exercises it) |
| consume-before-set (derived-rdy exclusion) | — (lowered; Decode held set is not dominating-try_consume form) |
| pending-batch, batch-push, batch-drain, batch-len | F (BatchAlloc, BatchLenGuard) |
| batch-entry-read, batch-clear | Z (fuzzer; entry read is `batch[i]` index form — `as_slice()[i]` is the named hole below) |
| drain-before-push | — (lowered; unexercised) |
| derived-rdy-slot | C+F |
| derived-rdy-batch | F |
| callee-port-group, callee-guard | C+F |
| callee-family | C (Arbiter recv[i]) |
| caller-try-call-site | C+F |
| caller-call-site, caller-rdy-site | Z (fuzzer rdy+call forward variant) |
| next-auto-commit, next-auto-commit-mux, next-set | C+F |
| next-standalone, next-valid-test, next-take | F (NextStage) |
| next-peek | — (lowered; unexercised) |
| next-set-sugar | — (same CL-macro asymmetry as slot-set-sugar) |
| once-block, commit-block | C+F |
| poison-no-reset, poison-get, poison-set | C (queues data) |
| pure-helper-inline, helper-mut-field | F (BatchAlloc, HelperStage) |
| early-return | F (HelperStage, EnumStage, BitsStage, NextStage) |
| if-stmt, if-expr, match, short-circuit | C+F |
| if-let | C (Decode) F (EnumStage) |
| while-unroll | C (Arbiter scan, DelayPipe advance) |
| for-range-unroll, for-array-unroll | F+Z / Z |
| arithmetic, comparison, bitwise, cast | C+F |
| overflow-assertion, bounds-assertion, generated-assertion | C+F |
| shift, shift-assertion | Z |
| divmod (+ cost report) | C (queues %N, Execute div) F (DivStage, EnumStage %) |
| wrapping-arithmetic, bits-arithmetic | F (BitsStage) |
| saturating-arithmetic, checked-arithmetic | Z+F (CheckedSignedStage regression, below) |
| struct-value, struct-field | C (pipeline pkts) F (Pair) |
| tuple-value | C (Execute result tuple) |
| tuple-field | Z |
| tuple-struct-value | — (lowered; unexercised) |
| enum-value | C (Op, ArbPolicy) F (Msg) |
| enum-discriminant-cast | Z |
| option-value, option-test | C+F |
| option-unwrap | Z |
| array-index | C+F |
| array-literal | Z |
| bits-construct, bits-slice, bits-concat, bits-extend, bits-convert | F (BitsStage) |
| bits-get, bits-set | F (helpers/ECC fixtures) + Z |
| assert-macro | C (Execute retire/redirect asserts) |
| blackbox-shell | F (ExtBlackbox, lint-verified) |
| component-alias | C (BufferCL, CRC catalog aliases) |
| child-instance, bind-wiring, forwarded-interface | C (TopCL, TopPipelineCL) F (FanTop, MixTop) |
| caller-array, caller-array-len, caller-array-wiring | F (DistStage, FanTop, ParentStage) |
| callee-family-wiring | F (FanTop arb.recv[i]) |
| blackbox-child | F (BbTop, lint-verified) |
| externalized-instance, feedthrough | C (TopPipelineCL sink/status) |
| shared-instance | F (MixTop child) |
| glitch-free-port-assign | C+F (every emission) |

## Hierarchy (P2)

`emit_design(sources, &DesignConfig)` elaborates a
multi-component design. Child specializations are inferred from
the `CompHandle<..>` field type (parent specialization
substituted) and frozen-`Vec` lengths from `construct`
assignments; `instances[path]` overrides supply plain config
values (Fetch `imem`, Source `base`/`limit`), lengths, and
module names. Wiring is parsed from `construct` code —
`sim.add`/`add_named` creation, `cl_new` plain-field assignment
identifying child instances, `bind`/`bind_declared` calls,
`for` loops unrolled over elaboration-constant ranges (caller
array element to callee family index included) — or supplied
explicitly as `BindSpec`s when the wiring code is not in the
supplied sources. Conditional wiring, instances without
`sim.add`, unassigned child fields, duplicate binds, and two
callers bound to one callee (unique-calling-action rule) are
named errors.

The top wrapper is flattened: CL `bind` is elaboration wiring,
not module encapsulation (an ancestor may bind a descendant's
caller; one instance may be aliased at several levels), so an
intermediate wrapper's interface would depend on its ancestors'
binds. Every instance is instantiated once in the top wrapper
under its field-path name (`fetch`, `prods_0`, `parent`); a
component with own logic plus children contributes a
`<Component>_core` module (handle and forwarded-caller fields
removed), pure-wiring components contribute no module and need
no synth mark, and leaf/core modules are shared per
specialization. SV-keyword instance names gain an `_i` suffix.

Wiring semantics: a bound caller field's site port groups wire
to the callee's site groups in program order (the callee module
is specialized with `method_sites` = the caller field's textual
site count, so multi-site chaining evaluates in caller program
order; a `rdy`-only site chains with `valid` tied low, so its
`ready` is the callee ready at that chain point; surplus callee
sites from family-wide `method_sites` are tied off). Caller
arrays lower in the leaf emitter too: one port group per
element per site, dynamic-index `valid` decode, ready/ret mux,
`len()` shape read. A zero-site caller field bound to a child
callee is a forwarded interface and becomes a top-level callee
port group named after the field; unbound callees/callers
become top groups named `<instance>_<method|field>`; an unbound
forwarded caller is exposed with `ready` tied low. Blackbox
children instantiate their shell (one caller group per
field/element).

Externalization: an unmarked child with own logic (the pipeline
retire sink) is a named D1 error unless its path is in
`DesignConfig::externalize`. An externalized instance is not
instantiated; binds into it become top-level caller port groups
named after the caller endpoint (`execute_retire`), binds from
it become top-level callee groups, and a forwarded interface
whose target is externalized becomes a feedthrough pair
(`status_req` callee side wired to `status_ext` caller side),
preserving exact ready/valid semantics for any callee. The
stdlib sink is not marked synth and the pipeline stages are
unchanged; the design-level externalization is the honest
boundary (the sink is testbench-shaped: log arrays).

Port outputs are assigned once at the end of each phase from
version temps (`glitch-free-port-assign`): default-then-set
directly on a port glitches 1->0->1 on every `always_comb`
re-execution, which oscillates forever in event-driven
simulation once ready/valid paths form a block-level cycle
across modules (Icarus hung on the pipeline before this). A
single end-of-phase assignment of an unchanged value is not an
event, so settling terminates; synthesis sees the same
combinational function. The wrapper carries
`verilator lint_off UNOPTFLAT` for the same block-level cycles,
which are logically acyclic by the CL schedule DAG.

Equivalence (`tests/hierarchy.rs`, Verilator + Icarus,
`RATCHET_SV_REQUIRE_TOOLS=1` semantics as P1): TopCL forwarded
deq under randomized valid (160 cycles, source/stage/queue
probes); TopPipelineCL with externalized sink, directed 16-instr
demo program (40 cycles: retire transfers compared
cycle-by-cycle including exact trace, DIV stall and redirect
flush via fetch/decode/execute/queue probes and register
probes) plus reset-mid-run during the DIV stall (44 cycles,
post-reset trace exact). Retire backpressure is not a
meaningful randomized variant — execute asserts the sink always
accepts — so `retire_ready` is held high as the CL sink behaves;
the status feedthrough is checked by driving `status_ext_ret`
with the CL retired count and comparing `status_req_ret`.
Fixture designs: FanTop caller-array -> producers -> arbiter
family with forwarded status under randomized downstream ready
(200 cycles), MixTop mixed core+children with shared instance
and ancestor binds (120 cycles, randomized forwarded drive),
BbTop blackbox child lint/elaboration only (shell body
external). Emission-only tests cover explicit binds, duplicate
and unique-calling-action errors, the unmarked-sink named
error, and the array-of-PendingBatch / array-of-Next holes.

## Model fuzzer (P1 gate, landed)

`crates/ratchet-sv/src/fuzz.rs` (`ratchet_sv::fuzz`), campaign CLI
`examples/fuzz_campaign.rs`, CI-fast smoke test `tests/fuzz.rs`
(6 models x 90 cycles default; size via `RATCHET_SV_FUZZ_MODELS` /
`_CYCLES` / `_SEED_START`; absent tools print explicit SKIP,
`RATCHET_SV_REQUIRE_TOOLS=1` makes absence a failure).

Generator: random synth-subset component as Rust source text from
a template family ambiguity-free by construction (unique
consumer/call site, `vis` witnessing observable pairs, one
`order_before` witness for the payload-write callee). Axes:
payload type (u64/u32/i32/Bits<12>/struct/enum/Option/array/
tuple, rotated by seed), req/out `vis` (all four combinations),
recv guard/multi-site, PendingBatch (guard/clear/entry-read),
peek_mut bump callee, query callee, standalone Next bonus, aux
caller with return, forward variant (try_call / rdy+call /
multi-site), hist/flag/mode Next-paired state, config divisor,
counter form (Next-advanced vs commit-block counter, rotated
by seed),
process variant (valid+consume / try_consume / peek), pure
helpers, random wrapping/saturating/checked/masked-plain
expression trees, bounded for/while/match/if blocks. The identical
source text compiles in a scratch crate against `ratchet` for
the CL run and feeds the emitter for SV; seeded stimulus
(directed stall prefix + ready/valid toggling) drives both;
per-cycle compare covers callee ready/ret, caller fired
transfers, and internal register/slot-version probes.
Arithmetic is fault-free by construction, so a CL fault or SV
assertion is classified generator bug; elaboration/emission
rejection is recorded with reason; failures save repro artifacts
(source + SV + stimulus + first mismatch) under
`target/fuzz-failures/`.

Campaign 2026-12-22 (seeds 1..241, 220 cycles/model, jobs=12,
Icarus every 4th): **240/240 models compared, 52,800 cycles,
Verilator 240 models, Icarus 60 models, 0 rejections, 0
failures.** Emitter shape tags exercised by fuzzing: 78. Not
exercised by the fuzzer: pending-slot-array, callee-family,
poison-*, struct-value, blackbox-shell (corpus/fixtures cover
these), and consume-before-set, drain-before-push, next-peek,
tuple-struct-value, slot/next-set-sugar (unexercised anywhere;
sugar is emitter-only, see ledger rows). Re-run after the
commit-counter variant landed (seeds 1..73, 220 cycles/model,
jobs=6, Icarus every 4th): **72/72 models compared, 15,840
cycles, Verilator 72 models, Icarus 18 models, 0 rejections, 0
failures, 79 shape tags** (36 commit-counter models).

Bugs found by fuzzing, fixed in the emitter, regression fixture
`CheckedSignedStage` (directed i32 extremes + randomized,
Verilator+Icarus): checked-arithmetic and saturating-arithmetic
range comparisons used bare unsigned literals against a
`$signed` extended temp, making the comparison unsigned —
negative in-range signed results read as overflow (checked) /
saturated to max (saturating); unsigned forms only tripped
Verilator UNSIGNED warnings (31/240 campaign models). Both sites
now use `$signed` literals, matching the overflow assertion.
The fixture fails pre-fix at cycle 0 and passes post-fix.

## Translated basic-library corpus (tranche 1-6)

`crates/ratchet-sv/tests/corpus_tranche.rs` (fixtures in
`tests/fixtures/corpus_helpers.rs` / `corpus_ecc.rs`) brings the
translated stdlib blocks into the same CL-vs-SV equivalence
contract: directed prefix + seeded randomized stimulus,
per-cycle callee ready/ret, query-callee returns, and internal
probes, under both Verilator and Icarus
(`RATCHET_SV_REQUIRE_TOOLS=1`, explicit SKIP otherwise). The
harness is duplicated in miniature rather than refactored out of
`equivalence.rs`, so the corpus lands without touching that file;
the two must stay semantically identical. Coverage, 4,492
component-cycles per tool: Spill/Stream/FallThrough, PipeValid/
PipeReady/Buffer (alias), Delay N=2/3 (190 cycles each);
SyncFifo DEPTH=5/1/0 and SyncFifoBuffered DEPTH=4/1/0 incl.
level/writable/readable queries every cycle (190 each);
DeltaCounter sticky+transient, Counter, WrapCounter N=5/1
(182-187 each); CRC-32/ISO-HDLC, CRC-16/X-25, CRC-16/XMODEM via
catalog aliases (186 each); a fixture evaluating all 16
`helpers::pure` functions per cycle (172) and an ECC fixture
encode/flip/decode at DW=8 and DW=16 (182). Shape union over
the tranche emissions: 47 tags, including the new
`component-alias`.

`BufferValidReadyCL` composes two subcomponents through
handles/forwarded callers: single-component `emit` rejects it by
name (`buffer_valid_ready_is_named_hierarchy_hole`), and P2
`emit_design` emits it with CL-vs-SV equivalence in
`tests/hierarchy.rs` (190 cycles, Verilator+Icarus). Integration
found a caller-site counting bug there: `if let Some(v) =
self.pv_deq.try_call(..)` scrutinee (`Expr::Let`) was not walked,
misclassifying `pv_deq` as forwarded; fixed in
`count_caller_sites_expr` with the equivalence test as regression.

The helpers/ECC fixtures call stdlib `#[cl_pure]` helpers across
the crate boundary; the driver does not yet recognize foreign
cl_pure markers and rejects those calls under
`compiler/check.sh -p ratchet-sv --tests` (which also carries
pre-existing equivalence-fixture rejections). The default driver
check over the stdlib is clean; cross-crate pure-helper
recognition is a driver hole, not an emitter one.

Emitter fixes found by this corpus, all in `lower.rs`, each
regressed by the corpus test named in parentheses: bare
const-generic idents in type position (`Bits<W>`, `Foo<W>`,
`PendingBatch<T, N>` — syn parses them as type arguments;
counters/CRC/helpers/ECC); generic unification through
struct/enum fields and array lengths, bare-name struct
specialization from the caller substitution (counters/ECC);
helper turbofish seeding and return-type unification for
const generics absent from arguments, const-bound helper
parameters as while-unroll bounds (ECC, `uint_to_oh`, CRC
`crc_reflect`); `Bits::<W>::ZERO/ONES/from_*` width from an
ident turbofish (counters/helpers/ECC); component type-alias
resolution (`BufferCL`, CRC catalog); `wrapping_shl/shr` with
Rust shift-amount masking (CRC/helpers/ECC); unary `!` as
bitwise not on non-bool (was logical not, truncating `!x` on
`Bits<8>` to one bit — helpers); unsigned range-decided
comparison folding (`level < DEPTH` at DEPTH=0 — Verilator
UNSIGNED warning-as-error); zero-length array element
select/assign and zero-width poison init (was an emitter panic,
subtract overflow, at SyncFIFO DEPTH=0).

## Named holes (P1)

- Pure-state commit transforms: CLOSED. A `#[commit]` block
  that transforms state not driven by pending/next final
  versions (e.g. a commit-block counter) used to diverge by the
  initial CL commit (first ONCE sees commit(defaults); async
  reset loaded the defaults). Reset values are now computed
  through the commit comb (reset-phase lowering, above).
  Regression fixture `CommitCounterStage` (commit counter +
  config step, Poison written in commit, pending-drained state;
  directed + randomized, Verilator+Icarus) passes post-fix and
  diverges at cycle 0 under the `break_reset_commit` mutation
  (pre-fix reset behavior). The fuzzer generator's commit-counter
  variant (half the models) covers the
  shape in campaigns. One shape is rejected by name instead:
  a caller interface used in `#[commit]` (CL phase rule; it
  would also multi-drive the caller port group from the reset
  comb).
- Hierarchy shapes not lowered: `Option<CompHandle<..>>` optional
  instances, conditional/data-dependent wiring in `construct`,
  instances created without `sim.add`, and a mixed
  logic+children component that is unmarked (D1) unless
  externalized — all named errors (§Hierarchy).
- Array/`Vec` of `PendingBatch`, array of `Next`.
- Float/char/str/String/Box/`Vec` storage; `usize`/`isize` in
  storage/payload/ports (D2 ban, enforced).
- Closures/iterator adapters (spell a bounded `for`), match
  guards (rewrite as nested `if`), range/slice patterns,
  let-else, `?` in actions (D7 ban), recursion, indirect calls,
  helper parameter patterns.
- Data-dependent `while`/`for` bounds and unbounded `loop`
  (static unroll bound required: countdown/countup over a
  const-initialized local, const range, fixed array, batch
  drain/as_slice/iter).
- Batch `drain`/`as_slice`/`iter` as a value outside `for`.
- Integer `count_ones`/leading/trailing zeros.
- Caller textual site evaluated more than once per cycle
  (loop/helper instances of one site must be mutually exclusive;
  exclusivity is asserted). Arbiter's dynamic send is the
  intended use.
- Freed-before-set derived-rdy exclusion recognizes top-level
  dominating `try_consume`/`drain`/`clear` only, not the
  dominating-consume-plus-guard-implies-valid form.
- Blackbox caller port groups are one per caller field (per-site
  groups need the body).
- Type inference limits: unannotated bindings whose type cannot
  be inferred from the initializer (const items, tuples, struct
  literals, casts, field/slot/caller results are inferred) error
  naming the site; annotate the binding.
- `usize` index domain is represented 32-bit in SV; index values
  beyond that in index/cast positions would diverge (storage is
  banned by D2 regardless).
- Callee `_ret` when the site does not fire is 0, not a CL return
  value; compare only on fire.
- Plain config ROM/array values are raw SV packed literals
  supplied by the caller (containing `'`), packed per the layout
  rules by the caller (Fetch imem in the harness).

## Judgment calls

- Definition acquisition is source text + explicit specialization
  config (above), not proc-macro metadata or driver facts: it is
  the route that works for both the stdlib corpus and a user
  crate today. Layout still follows the P0 API and is
  cross-checkable via `Ty::layout`.
- Assertions are bool temps assigned at the program point and
  sampled at the posedge under `RATCHET_SV_ASSERT`, avoiding
  combinational settling artifacts; synthesis sees clean RTL.
- Guard fault assertions are gated by the callee `valid` (guard
  faults matter only when a call is attempted); `ready` itself is
  combinational at the schedule point.
- Generated SV carries `` `timescale 1ns/1ps `` so testbench/FST
  time alignment is defined; synthesis ignores it.
- Summary scan widens dynamic indices to the whole field
  (conservative schedule); family instances of one callee are not
  observable against each other (distinct elements).
- The model fuzzer from the P1 gate criteria landed after P1
  (section above). Translated basic-library blocks are in the
  corpus (section above; BufferValidReadyCL via P2
  hierarchy emission). Nova StorageManager corpus entry remains a gate
  item for the next pin bump.
