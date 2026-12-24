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
so the shell elaborates standalone; the body is external. Shell
caller groups are per textual `call`/`try_call`/`rdy` site (per
caller-array element), site indices in CL schedule + program
order exactly as synth lowering assigns them, `rdy` sites
ready-only; a zero-site caller field is a forwarded interface and
gets no shell group. The shell header lists each caller site's
form and action, and states the body's obligations (callee
`ready` = guard conjoined with the derived slot/batch-free
condition at the callee's schedule point; `ret` meaningful on
fire).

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
PendingBatch (capped alloc multi-site, len guard + double push;
P3: array of batches + paired array of Next, drain-as-value with
partial consumption, slice/iter entry reads, freed-before-set +
drain-segment guard arithmetic — 4 fixtures x 220 cycles),
pure helpers incl. `&mut` field form, payload enum/struct,
peek_mut, multi-site callee+caller, Bits<12>, standalone Next
with take, div/mod cost, consume-before-set / drain-before-push /
next-peek / tuple-struct-value (HoleStage, 206 cycles), and
integer `!` + bit-count family (IntStage, 170 cycles). Roughly 7,300 component-cycles per tool,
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
| slot-set-sugar | rejected by name (assignment sugar is spec notation; CL elaboration rejects direct assignment to a #[pending] field, emitter now matches) |
| consume-before-set (derived-rdy exclusion) | F (FreedSegStage guard-implies-valid consume; HoleStage replace) |
| pending-batch, batch-push, batch-drain, batch-len | F (BatchAlloc, BatchLenGuard) |
| pending-batch-array | F (BatchArrayStage, per-element versioning; `Vec` form emission-only in hierarchy tests, frozen length via `field_len`) |
| batch-drain-value, batch-slice-value, batch-iter-value | F (BatchDrainValueStage partial-consume writeback; BatchSliceStage slice local entry reads; BatchArrayStage) |
| batch-drain-next | — (emitter lowers `next()`/`size_hint()` on drain/iter values; CL purity whitelist rejects both, so no CL-valid model exercises it) |
| batch-entry-read, batch-clear | F+Z (BatchArrayStage `batches[1][0]` + `as_slice()[1]`; BatchSliceStage slice `[i]`/`first`/`last`/`get`/`contains`, clear) |
| drain-before-push | F (FreedSegStage segment arithmetic; HoleStage flush_push) |
| derived-rdy-slot | C+F |
| derived-rdy-batch | F (BatchAlloc, FreedSegStage segment form) |
| callee-port-group, callee-guard | C+F |
| callee-family | C (Arbiter recv[i]) |
| caller-try-call-site | C+F |
| caller-call-site, caller-rdy-site | Z (fuzzer rdy+call forward variant) |
| next-auto-commit, next-auto-commit-mux, next-set | C+F |
| next-standalone, next-valid-test, next-take | F (NextStage) |
| next-array | F (BatchArrayStage paired `[Next<u64>; 2]` elementwise auto-commit; `Vec<Next>` standalone emission-only in hierarchy tests) |
| next-peek | F (HoleStage process) |
| next-set-sugar | rejected by name (same alignment as slot-set-sugar) |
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
| fault-assertion-<class> (per-class tag, §Fault assertions) | F (tests/assertions.rs) |
| shift, shift-assertion | Z |
| divmod (+ cost report) | C (queues %N, Execute div) F (DivStage, EnumStage %) |
| wrapping-arithmetic, bits-arithmetic | F (BitsStage) |
| saturating-arithmetic, checked-arithmetic | Z+F (CheckedSignedStage regression, below) |
| struct-value, struct-field | C (pipeline pkts) F (Pair) |
| tuple-value | C (Execute result tuple) |
| tuple-field | Z |
| tuple-struct-value | F (HoleStage Wrap) |
| enum-value | C (Op, ArbPolicy) F (Msg) |
| enum-discriminant-cast | Z |
| option-value, option-test | C+F |
| option-unwrap | Z |
| array-index | C+F |
| array-literal | Z |
| bits-construct, bits-slice, bits-concat, bits-extend, bits-convert | F (BitsStage) |
| bits-get, bits-set | F (helpers/ECC fixtures) + Z |
| assert-macro | C (Execute retire/redirect asserts) |
| blackbox-shell | F (ExtBlackbox lint; ExtStage2/BbParent equivalence with hand-written stub body) |
| blackbox-caller-sites | F (ExtStage2/BbParent rdy+call sites; ExtFam family + caller-array shell) |
| bit-count | F (IntStage count_ones/zeros, leading/trailing zeros, ilog2) |
| caller-site-repeated | F (P4: per-instance port groups, chained in program order; tests/p4_caller.rs equivalence + emission) |
| iter-adapter-* (map/filter/filter_map/fold/any/all/find/position/count/last/enumerate/zip/chain/rev/take/skip/take_while/skip_while/copied/cloned) | F (P4 AdapterStage, tests/p4_batch.rs) |
| local-batch, local Poison metadata | F (P4 LocalStage: packed count/init bits cross port/helper boundary) |
| zero-length degenerate (batch/next arrays, frozen Vec 0, cap-0 batch) | F (P4 ZeroStage + negative fault stages) |
| component-alias | C (BufferCL, CRC catalog aliases) |
| child-instance, bind-wiring, forwarded-interface | C (TopCL, TopPipelineCL) F (FanTop, MixTop) |
| caller-array, caller-array-len, caller-array-wiring | F (DistStage, FanTop, ParentStage) |
| callee-family-wiring | F (FanTop arb.recv[i]) |
| blackbox-child | F (BbTop lint; BbChainTop equivalence, blackbox caller sites bound to synth sink + external aux) |
| externalized-instance, feedthrough | C (TopPipelineCL sink/status) |
| shared-instance | F (MixTop child) |
| glitch-free-port-assign | C+F (every emission) |
| expose-versions | formal C3 G1 (additive `expose_versions` option, default off: leaf-binding table `Emitted::signals`/`EmittedDesign::signals` + `obs_<leaf>_<phase>` observation ports; schedule/D10 shape unchanged, existing verdicts unaffected) |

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
children instantiate their shell with per-site caller groups
wiring site-by-site like synth callers (a bound callee is
specialized to the blackbox caller's site count, `rdy` sites
chaining with `valid` tied low); a blackbox parent holding
`CompHandle` children emits a `<Component>_core` shell and its
children instantiate in the wrapper. Wiring under an
elaboration-constant condition in `construct` (const generic /
config value / const local) is decided at elaboration, taken
branch only. `Option<CompHandle<..>>` is design-time
specialization (topology is config, ruled (a) 2026-12-22, spec
v0.13 §3): `Some(handle)` is an ordinary child; `None` / a
const-false presence means the child does not exist in this
config — no instance, module, ports, or tied-off stub is
emitted, two configs (present/absent) are two designs, and a
bind/caller (construct `unwrap()` spelling or explicit bind
spec) targeting the absent child is an emission error naming
the child field. Conditional wiring under a condition that is
not an elaboration constant is a spec-stated named error
(ruled spec, not a hole).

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
external), BbChainTop blackbox child with rdy+call caller sites
bound to a synth sink and an external aux caller (220 cycles)
and BbParent blackbox parent holding a synth child (180
cycles), both equivalence-checked with a hand-written stub SV
body implementing the CL model semantics substituted for the
shell. Emission-only: blackbox zero-site forwarded caller,
const-condition wiring (both branches), `Option<CompHandle>`
child present/absent/two-config and caller-to-absent named
error (tests/p4_rulings.rs, topology-is-config ruling (a)
2026-12-22). Emission-only tests cover explicit binds, duplicate
and unique-calling-action errors, the unmarked-sink named
error, and array/`Vec` of PendingBatch / array of Next emission
(per-element versioning; frozen `Vec` length supplied via
`field_len`, missing length is a named error).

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
these). Consume-before-set, drain-before-push, next-peek, and
tuple-struct-value are fixture-covered (HoleStage);
slot/next-set-sugar is rejected by name (see ledger rows). Re-run after the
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
the crate boundary. Cross-crate `cl_pure` recognition is CLOSED
(P4): the `ratchet_cl::pure` tool attribute does not survive
into crate metadata, so the driver recognizes a foreign helper
by its macro-emitted sibling summary descriptor
`__cl_summary_<name>` with the exact descriptor signature
`fn(&mut Summary, &str, Elem)` in the same module/impl (the
helper body was macro-checked at its own crate's compile and is
MIR-checked when that crate runs under the driver). The 36
rejections `compiler/check.sh -p ratchet-sv --tests` previously
carried are dispositioned: foreign-pure calls accept via
descriptor recognition (fixtures `clean-foreign-pure` accept /
`foreign-unmarked` reject, check-fixtures), a constant shift
amount below the operand width no longer reads as a missing
overflow pin (rustc elides the check), and a closure's capture
environment self-reference no longer reads as recursion;
`check.sh -p ratchet-sv --tests` is clean.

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
`Bits<8>` to one bit — helpers; plain-integer `!u32`/`!i32`/`!u64`
and const-position `!` verified by the IntStage fixture, P3); unsigned range-decided
comparison folding (`level < DEPTH` at DEPTH=0 — Verilator
UNSIGNED warning-as-error); zero-length array element
select/assign and zero-width poison init (was an emitter panic,
subtract overflow, at SyncFIFO DEPTH=0).

## Fault assertions (P3 audit)

Naming/grouping: every generated assertion is a bool temp
`a_<class>_<action>_<n>` holding the pass condition at its
program point (default pass); the sampling block groups by
class and the `$fatal` label is `ratchet-sv fault [<class>]:
<site>`. Each emission also tags `fault-assertion-<class>`
shapes. `RATCHET_SV_ASSERT` behavior: with the define, temps
sample at the posedge (`!rst`; reset-phase temps while `rst`
is held, for initial-COMMIT faults), each `assert` paired with
`if (!temp) $fatal` — Verilator ignores immediate assertions
unless built with `--assert`, so the assert-only form was
inert in simulation (found by the negative tests; the pair
keeps the formal assertion and makes simulation fire without
a tool flag). Without the define there is no sampling block:
temps are dead combinational logic synthesis prunes,
arithmetic wraps/truncates, and the module lints clean under
Verilator `-Wall` (internal version/assert decls carry
`lint_off UNUSEDSIGNAL`; the sampling block carries
`lint_off SYNCASYNCNET` for the intentional sync sample gate
on the async `rst`). Negative tests:
`crates/ratchet-sv/tests/assertions.rs` (42 FaultStage cases
plus guard and initial-commit components; synthesis lint
off/on). Zero-length bounds/capacity assertions spell the
pass condition as constant `1'b0`, not an unsigned
constant comparison (Verilator UNSIGNED warning-as-error in
the depth-0 FIFO corpus). Live assertions also catch the
`break_refill_bubble` emitter mutation by `slot_set` abort
before observable divergence; `mutation_checks` accepts
either catch mode.

Audit: every CL fault class (runtime sites in
`crates/ratchet/src/lib.rs`/`bits.rs`, spec §1/§3 arithmetic
pinning) vs generated assertion. "Was" is pre-P3 presence.

| Fault class | Was | Now (test case) |
|---|---|---|
| `+ - *` overflow, binary + compound | yes | `overflow` (0) |
| unary `-` signed MIN | yes | `overflow` |
| unary `-` unsigned nonzero; `usize`/`isize` neg | no / rejected | added `overflow` (14, 40) |
| shift amount >= width / negative | Int only, amount truncated to 32 bits | `shift_assert` full-width, `usize`/`isize` too (2, 15, 16, 18) |
| div/mod by zero (binary, compound, wrapping) | yes | `div_zero` (1, 26) |
| MIN / -1, MIN % -1 | binary only | compound too, `div_overflow` (17) |
| checked_div/rem MIN/-1, zero | returned wrapped value, valid | returns `None` (25, 41) |
| OOB index: array/state/plain/caller/Bits get/set | yes | `bounds` (3); compare width now represents `len` (literal truncation false-fire removed, defensive: current callers coerce index to 32-bit `usize`) |
| OOB index: one-element slot/Poison array, dynamic idx | no (aliased element 0) | `bounds` (33, 39) |
| Bits::slice dynamic `lo` | named hole | `bounds` assert (24, 36) |
| batch index >= len | yes but index truncated to count width (alias) | full-width compare, `batch_index` (32, 38) |
| local PendingBatch index | cap bound only (weaker than len) | P4 CLOSED: local batch values carry packed occupancy, full `batch_index` len compare (tests/p4_batch.rs negative cases) |
| slot set valid-unconsumed / peek invalid / peek_mut invalid-or-consumed / consume invalid-or-consumed / try_consume consumed | yes | `slot_set`/`slot_peek`/`slot_peek_mut`/`slot_consume`/`slot_try_consume` (28, 4, 30, 5, 29) |
| batch push full | yes | `batch_push` (31) |
| batch drain/clear empty or repeated | legal in CL (no-op / explicit drop; unique consumer is elaboration) | no assertion, by design |
| Next peek/take invalid | yes | `next_peek`/`next_take` (11, 6) |
| Next double-set in the single writer | legal in CL (program-order last wins; two writers is elaboration) | no assertion, by design |
| Poison get uninit (scalar, array element) | yes | `poison_init` (12); P4 local scalar/array Poison carries packed init bits, same class |
| Poison direct index `self.data[i]`, whole read `self.seeded` | no (payload read silently) | `poison_init` (22, 23); P4 CLOSED for locals: local `[Poison<T>; N]` index carries per-element init bits and asserts `poison_init` |
| call with rdy false | yes | `call_not_ready` (10); try_call/rdy do not fault; unbound-caller rdy is a wiring/top-port shape (ready tied low in hierarchy, call asserts) |
| caller site evaluated twice in a cycle | yes | P4 RETIRED for synth bodies: each static instance gets its own port group chained in program order, case 13 completes (assertions.rs); blackbox shell keeps textual groups with a named mutual-exclusion obligation on the external body |
| guard faults (div zero, overflow, OOB in guard) | yes, gated by callee `valid` | fires on call attempt, idle valid-low does not (guard component); a pure `rdy()` query of a faulting guard is the stated divergence — ready is combinational and the callee cannot see the query, ungating would fire on cycles nobody calls |
| assert! / panic! / unreachable! / todo! | yes | `assert_macro`/`panic_macro` (8, 9) |
| assert_eq! / assert_ne! | named hole | `assert_macro` (20, 27, 37); `debug_assert!` stays a named hole (not whitelisted, spec §1) |
| Option unwrap None | yes | `unwrap` (7) |
| Option expect None | named hole | `unwrap` with message (21) |
| clamp lo > hi | no | `clamp` (19, 35) |
| match fallthrough (invalid tag) | yes | `match_fallthrough` (34) |
| initial-COMMIT faults (any class in commit at reset) | yes, sampled under rst | reset component; inert-in-Verilator fix above applies to all classes |
| wrapping/saturating/checked arithmetic | no fault by construction (wrapping div zero above) | other checked_*/saturating_*/overflowing_* spellings, `abs`/`pow`, Result unwrap remain named holes (emitter rejects, never silent) |
| Bits arithmetic/shift wrap, cast truncation | legal in CL | no assertion, by design |

D4 cost report now also records compound-assign (`/=`, `%=`)
and wrapping/checked div/rem sites, not only binary div/mod.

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
- Hierarchy shapes: Option/conditional wiring RULED (a)
  topology-is-config 2026-12-22 (spec v0.13 §3) and CLOSED in
  the emitter (P4): absent `Option<CompHandle<..>>` (`None` /
  const-false presence, no binds) emits without child
  instance/module/ports/stub; present vs absent configs are
  two designs; a bind/caller targeting the absent child
  (construct `unwrap()` or explicit bind spec) errors naming
  the child field, and a present `unwrap()` bind target
  resolves. Wiring under a non-elaboration-constant condition
  is a spec-stated named error (ruled spec, not a hole).
  Instances created without `sim.add`: CLOSED (P5) —
  registration inferred at unambiguous handle uses (field/
  array/Vec assignment, bind endpoint, unwrap, pass-through;
  aliasing dedups), noted with shape `inferred-registration`;
  ambiguous creations are named errors naming component/owner
  + fix. Optional presence not decided by an elaboration
  constant and unmarked mixed logic+children (D1) remain
  named errors; P5 diagnostics name the field/path and the
  exact fixes (mark synth / externalize / split), D1 not
  weakened (tests/p5_hier.rs 5/5).
- Array/`Vec` of `PendingBatch` and array/`Vec` of `Next`: CLOSED
  (P3, per-element versioning like pending-slot-array; paired
  next arrays auto-commit elementwise). Zero-length degenerate
  CLOSED (P4): zero-length batch/next arrays, frozen `Vec`
  length 0, and capacity-0 batches emit and fault by class on
  element access / push (ZeroStage + negative stages); a
  zero-length caller array remains a named residual. Other
  whole-array batch/next `iter`/`as_slice`/`first`/`last`/`get`,
  bare batch-array element and bare array as value: CLOSED
  (P5, per-element snapshots). Element methods without an
  index stay named with the index-an-element remedy.
- Float/char/str/String/Box/`Vec` storage; `usize`/`isize` in
  storage/payload/ports (D2 ban, enforced).
- Closures outside bounded sequence adapters (spell a bounded
  `for`), match guards (rewrite as nested `if`), range/slice
  patterns, let-else, `?` in actions (D7 ban), recursion,
  indirect calls, helper parameter patterns. Iterator adapters
  over bounded snapshots are CLOSED (P4, next bullet).
- Data-dependent `while`/`for` bounds and unbounded `loop`
  (static unroll bound required: countdown/countup over a
  const-initialized local, const range, fixed array, batch
  drain/as_slice/iter).
- Batch `drain`/`as_slice`/`iter` as a value outside `for`:
  CLOSED (P3, packed snapshot values `{count, entries}`; entry
  reads, `len`/`count`/`contains`/`first`/`last`/`get`, `for`
  over the value with partial-consume writeback). Iterator
  adapters + indexing CLOSED (P4): `map`/`filter`/`filter_map`/
  `fold`/`any`/`all`/`find`/`position`/`count`/`last`/
  `enumerate`/`zip`/`chain`/`rev`/`take`/`skip`/`take_while`/
  `skip_while`/`copied`/`cloned` over drain/slice/iter/array/
  const-range snapshots, each step guarded on the live count
  (and short-circuit flag), plus drain/iter indexing with
  `batch_index` faults; a `&[T]` let annotation and a `&[T]`
  helper parameter lower as bounded snapshots (capacity from
  the argument). Stated divergence: evaluation is eager at
  adapter construction — a closure bound into an adapter value
  only partially consumed has still been evaluated for every
  live entry, where Rust's lazy iterator evaluates only the
  consumed prefix (terminal chains in one expression are
  exact; fault negative controls cover beyond-live-count and
  short-circuit cases). `collect` CLOSED (P5): bounded array/batch/snapshot targets
  with `collect_len` length faults, `()`/`Option<()>`
  terminals; heap targets named. `sum`/`product` stay named
  matching CL (not whitelist-admitted; overflow profile-flip;
  spell fold). Residual named: an adapter
  closure touching component state, adapters over a
  non-constant range, and a `&[T]` storage field (capacity is
  not in the type).
- Local batch/Poison metadata CLOSED (P4): local
  `PendingBatch` values and scalar/`[Poison<T>; N]` locals
  carry packed occupancy / per-element init bits across port
  and helper boundaries, so local indexing asserts the full
  `batch_index` len compare and `poison_init` (fault table).
  CL purity whitelist widening CLOSED (P5): local
  PendingBatch/Poison construction + local ops admitted in
  checked bodies (macro + driver backstop, escape fixtures
  reject Box/Vec/fake constructors; fixtures 44/44).
- Integer bit-count family CLOSED: `count_ones`/`count_zeros`/
  `leading_zeros`/`trailing_zeros`/`ilog2` (plus `rotate_left`/
  `rotate_right`/`swap_bytes`, same whitelisted family) lower to
  generated adder/priority trees and byte concat — no
  `$countones`, whose Icarus support is not universal. On
  `usize`/`isize` the count family is a named D2 error (32-bit
  index domain is not width-truthful). `leading_ones`/
  `trailing_ones` are not in the CL purity whitelist, so they
  stay named holes like `signum`/`to_be`/`from_be`.
- Caller textual site evaluated more than once per cycle:
  CLOSED for synth bodies (P4). Each static instance (bounded
  loop unroll, helper inline instance, callee family/site
  instance, caller-array element) gets its own port group,
  chained in program order inside the bound callee; hierarchy
  `method_sites` sizing derives from the expanded instance
  count (fixpoint across hops). The emission carries the
  `caller-site-repeated` shape + a note, and the
  `caller_exclusive` fault class is retired for synth bodies.
  Retained obligation: a blackbox external body keeps textual
  shell groups with a named mutual-exclusion obligation (its
  repetition is not statically bounded).
- Freed-before-set derived-rdy exclusion: CLOSED (P3). The
  emitter mirrors CL derivation exactly: per element, top-level
  `try_consume`/`drain`/`clear` frees, and top-level `consume`
  frees when the guard tests that element's `valid()`; batch
  pushes split into room-before-first-drain + capacity-per-
  drain-separated segment; helper-expansion pushes/frees are an
  independent conjunct and never cross the helper boundary.
  Non-top-level frees (if/match/block) do not free, matching CL.
  dominating-consume-plus-guard-implies-valid form.
- Cross-crate `cl_pure` CLOSED (P4, driver): foreign helpers
  recognized by sibling summary-descriptor presence + exact
  signature; the 36 prior `check.sh -p ratchet-sv --tests`
  rejections dispositioned (descriptor recognition, const-shift
  overflow-pin false positive, closure-env self-reference);
  fixtures `clean-foreign-pure` / `foreign-unmarked` pin both
  sides (see §Translated basic-library corpus).
- Blackbox caller port groups CLOSED: per-site groups in CL
  schedule + program order (schedule derivation is only needed
  when a field has more than one site; if it fails there, the
  error names the ordering problem and the `order_before`
  remedy). A caller site inside a callee guard counts as a site
  for both synth and blackbox naming.
- Type inference limits: unannotated bindings whose type cannot
  be inferred from the initializer (const items, tuples, struct
  literals, casts, field/slot/caller results are inferred) error
  naming the site; annotate the binding.
- `usize` index domain is represented 32-bit in SV; index values
  beyond that in index/cast positions would diverge (storage is
  banned by D2 regardless).
- Callee `_ret` when the site does not fire is 0, not a CL return
  value; compare only on fire. Stated in the generated module
  header; a blackbox body may drive anything when not firing
  (the stub drives 0).
- Plain config ROM/array values are raw SV packed literals
  supplied by the caller (containing `'`), packed per the layout
  rules by the caller (Fetch imem in the harness).

## Judgment calls

- Definition acquisition is source text + explicit specialization
  config (above), not proc-macro metadata or driver facts: it is
  the route that works for both the stdlib corpus and a user
  crate today. Layout still follows the P0 API and is
  cross-checkable via `Ty::layout`.
- Assertions are bool temps (`a_<class>_<action>_<n>`) assigned
  at the program point and sampled at the posedge under
  `RATCHET_SV_ASSERT`, avoiding combinational settling
  artifacts; synthesis sees dead temps to prune (§Fault
  assertions for the ifdef contract and the Verilator
  `--assert` inertness fix).
- Guard fault assertions are gated by the callee `valid` (guard
  faults matter only when a call is attempted); `ready` itself is
  combinational at the schedule point. A pure `rdy()` query of
  a faulting guard therefore does not fire in SV — stated
  divergence, §Fault assertions.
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

## P5 corpus expansion (2026-12-22)

`tests/corpus_p5.rs` (76 tests): tranche 7-13+, RAM, and
arithmetic blocks in CL-vs-SV equivalence (Verilator+Icarus,
directed + seeded randomized, exact incl. ready; no masking).
Corpus-found emitter bugs fixed: FIR panic at 128-bit bound
computation; fp_round overflow divergence (helper-call return
type inference). Rejection classes closed and moved to
equivalence: turbofish const-generic extraction, type
inference (helper returns, nested index, struct generics,
branch joining), unroll-bound generalization, cross-module
pure-call resolution (missing source stays named),
associated consts, generic defaults, restricted macro
expansion for macro-generated twins. Note: several emitted
designs are multi-megabyte SV (CsaPrefix/DigitSerial/
RocketAlu); Verilator compile dominates corpus wall time.
Clean-rejection fixtures pin float/char/str/String/Box/Vec
storage, match guards, recursion, data-dependent bounds,
usize storage (compiler fixtures, 44/44).
