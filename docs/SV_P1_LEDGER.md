# SV P1 ledger — single-component emitter + equivalence harness

Status: P1 landed in `crates/ratchet-sv` (syn-AST emitter, D10) with
the CL-vs-SV equivalence harness in
`crates/ratchet-sv/tests/equivalence.rs`. Decisions D1–D10 from
`docs/SV_EXPLORATION.md` §11 are honored as ruled, including D9(b)
async reset. Hierarchy/pipeline emission is P2 (named hole below).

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
(D9(b)): `always_ff @(posedge clk or posedge rst)`, state defaults
are reset values, pending valid / batch count reset to 0, Poison
registers have no reset (D5, init-bit tracking only, one bit per
element for `[Poison<T>; N]`), payload registers are not reset.
Equivalence is stated under edge-aligned reset.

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
| bits-get, bits-set | Z |
| assert-macro | C (Execute retire/redirect asserts) |
| blackbox-shell | F (ExtBlackbox, lint-verified) |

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
sugar is emitter-only, see ledger rows).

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

## Named holes (P1)

- Pure-state commit transforms: a `#[commit]` block that
  transforms state not driven by pending/next final versions
  (e.g. a commit-block counter) diverges by the initial CL
  commit — CL runs COMMIT before the first ONCE, so the first
  ONCE sees commit(defaults), while async reset (D9(b)) loads
  the defaults themselves into the SV registers. Commit blocks
  driven by pending/batch/next final versions (drain/consume
  forms, the corpus pattern) align exactly. Found by the model
  fuzzer; generator avoids the shape (counters advance through
  Next). Fix would need reset values computed through the commit
  comb; P2 candidate.
- Hierarchy: subcomponent instances, `bind` wiring, forwarded
  interfaces, caller arrays — P2. `TopCL`/`TopPipelineCL` are
  rejected with an error naming P2.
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
  (section above). Nova StorageManager corpus entry and
  translated basic-library blocks remain gate items for the next
  pin bump / library tranche.
