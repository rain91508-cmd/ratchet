# Auto-synth Phase 0+1 — census record and landing notes

Date: 2026-12-23. Base: latency tree (SPEC v0.23, detached
`c7aa254` + uncommitted latency changes), copied to
`ratchet-autosynth` including uncommitted files; this
landing depends on that tree and is uncommitted.
Crate: `crates/ratchet-autosynth`. Spec: §13 (v0.24).

Rulings implemented: tier-3 non-synth CL -> synth CL only
(dynamic-size/general Rust out of scope, named rejects);
cycle-exact combinational except `#[latency]` sites;
bound-exceed faults with a pre-narrow check; full float
incl. combinational div/sqrt is the float phase (registry
skeleton only here); cfg struct retired (const generics +
plain config fields, v0.22); substitution registry keyed
(op, types, latency, throughput), no-match named error
listing nearest, comb+delay fallback opt-in with a warning
ledgered; contract carry-over for narrowing bounds
(requires/ensures range facts become obligations).

## Phase 0 census (measured 2026-12-23)

Command: `cargo run -p ratchet-autosynth --example census
-- stdlib=crates/ratchet-stdlib/src
storage-manager=/Local/chenpeng/nova/src/cl/storage_manager.rs`

Counting rules are stated in `src/census.rs` (type-position
counting; const-generic/cast positions excluded; sanctioned
frozen `Vec` counted separately; recursion by qualified-name
call graph; macro-token contents not counted; doc comments
not string values).

| class | stdlib (41 files, 26,784 lines, 86 comp, 82 synth) | StorageManager (1,018 lines, 1 comp, 0 synth) |
|---|---:|---:|
| usize-domain | 74 | 55 |
| isize-domain | 0 | 0 |
| float | 5 | 0 |
| char | 0 | 0 |
| match-guard | 0 | 1 |
| try-operator | 0 | 3 |
| let-else | 0 | 3 |
| or-pattern | 8 | 0 |
| at-binding | 0 | 0 |
| nested-pattern | 4 | 0 |
| range-pattern | 0 | 0 |
| slice-pattern | 0 | 0 |
| recursion | 0 | 0 |
| data-dependent-loop | 6 | 0 |
| result-type | 0 | 0 |
| heap-type | 2 | 0 |
| sanctioned-frozen-vec | 21 | 0 |
| string-literal | 11 | 10 |
| dyn-trait / fn-pointer / interior-mutability / static | 0 | 0 |
| macro-beyond-whitelist | 1 | 0 |
| latency-annotation | 2 | 0 |

Reading: stdlib is already synth-shaped — float is exactly
the latency FPU surface (5 sites, 2 `#[latency]` methods),
heap is the two TB log-sink `Vec` returns, string literals
are construct/schedule names (elaboration), the 6
data-dependent loops are pure/const helpers (`loop` /
unbounded `while` in elaboration-shaped code), or/nested
patterns already lower in the emitter. StorageManager is
the one real tier-3 datapath: 55 `usize` type sites, 1
guard, 3 `?`, 3 let-else, nothing else. Phase 1 alone
makes it synth-shaped: transformed output compiles as a
`#[cl_component(synth)]` component against `ratchet`
(checked in a scratch crate, warnings only), with 55
usize-carrier, 126 index-cast, 24 const-cast, 12 len-cast,
3 try, 3 let-else, 1 guard site ledgered. Width choice
beyond exact `u64` (narrowing) remains the ruling-priced
later phase; the API change to `u64` indices is ledgered
as a delta.

## Phase 1 mechanism

- Transformer (`src/transform.rs`): syn source-to-source,
  inspectable output + `AutoReport` (sites, obligations,
  warnings, semantic-delta ledger). Desugars: guard
  decision tree (done-flag, no body duplication), `?`,
  let-else, or/`@`/nested/range/slice patterns, `matches!`,
  `debug_assert!` -> `assert!`, `usize`/`isize` exact
  carriers (index/len/const/attribute/assert-macro casts),
  `char` carrier + validity obligation/assert, synth
  marker. `#[latency]`, blackbox, and `#[cfg(test)]` pass
  through untouched.
- Registry (`src/registry.rs`): key
  (op, types, latency, throughput); skeleton entries name
  the real stdlib shapes (combinational FP add/mul helpers,
  `FpuLatencyCL` div 10-pipelined / sqrt 20-multicycle);
  no-match named error with nearest; comb+delay fallback
  opt-in, warned + delta-ledgered, never reverse.
- Bound facts: config facts + harvested
  `#[requires]`/`#[ensures]` range facts become narrowing
  obligations; `pre_narrow_check` emits the fault check.
  No datapath narrowing in Phase 1 (exact carriers only).
- Equivalence (`src/equiv.rs`): pure and stateful/cycle
  differential harness, directed + deterministic random,
  fault-class comparison. Proven on guard/`?`/usize,
  pattern forms (10k random each), overflow fault matching,
  and a ticked OrigCL (usize+guard) vs SynthCL (u64+
  decision tree, synth-marked) pair over 2,007 cycles
  comparing (accepted, acc) per cycle.

## Named exclusions / deviations

- Float datapath rewriting: float phase (below).
- Recursion, data-dependent loops: bounded-unroll phase,
  named errors.
- Heap/dyn/fn-pointer/interior-mutability/statics/string
  values: not tier-3, named errors.
- `Result` carrier unchanged; SV emitter Result lowering
  is a separate hole, ledgered as an obligation.
- Transformed-match scrutinee must be `Copy` (obligation);
  `?` on `Result` assumes no `From` conversion
  (obligation); or-patterns in binding position and
  or-expansion over 64 arms are named errors.
- Attribute contents are rewritten only where they parse
  as meta name-values or a single expression; comments are
  not preserved (doc comments are).
- No driver fixture: the transformer is a library + example
  tools; driver integration is not Phase 1 scope. The
  transformed output is checked by the existing derive
  synth scan when compiled (StorageManager proof above).

## Float phase (SPEC v0.25)

Date: 2026-12-23. Transformer float rewriting + real
registry entries; stdlib combinational div/sqrt helpers
(`fp_divsqrt::{f32_div,f64_div,f32_sqrt,f64_sqrt}`) landed
concurrently by the stdlib agent.

Mechanism (`src/float.rs` + `transform.rs` integration):

- Syntactic type tracking: struct fields, fn/method
  arguments and returns, locals (annotation or inferred
  init), type aliases, known-function signatures, and
  expected-type context propagation (binary operands, cast
  source, call/method arguments, struct fields, tuple/array
  elements, branches, return, state defaults). `f32` ->
  `Bits<32>`, `f64` -> `Bits<64>` in every type position
  including `LatencyCaller` payloads (callee and caller
  rewrite together). Untracked float-only operands
  (`sqrt`, `is_nan`, ...) are assumed `f64` with a
  `float-type-assumed` obligation; unsuffixed literals with
  no tracked context default to `f64` (the Rust default)
  with a `float-literal-default` obligation.
- Rewrites, each resolved through the registry (the emitted
  path is the registered implementation, spelled
  `ratchet_stdlib::<module>::pure::<fn>` for CL-body
  purity): `+ - * /` and compound assigns, unary neg
  (`sgnjn(a, a)`, payload-preserving), comparisons
  (`== != < <= > >=` via cmp_eq/lt/le, gt/ge swapped, ne
  negated), casts (float<->float; int->float via fcvt W/L
  with narrow sources widened through the pattern;
  float->int with the Rust saturating wrapper below),
  `sqrt`/`abs`/`min`/`max`/`is_nan`/`is_infinite`/
  `is_finite` (classify masks)/`to_bits`/`from_bits`
  (FMV), associated-constant and literal patterns.
  `rm = 0` (RNE) everywhere except float->int truncation
  (`rm = 1` RTZ). Flags discarded (unobservable in Rust).
- NaN canonicalization is ledgered per site via the
  registry entry delta. Float->int preserves Rust
  saturating semantics: explicit NaN check (NaN -> 0),
  truncation, saturation, narrow-target clamp; the delta
  vs raw RISC-V `fcvt` (NaN -> largest positive) is named
  per site. Min/max zero-sign follows RISC-V
  (min(-0,+0)=-0, max(-0,+0)=+0); Rust leaves it
  unspecified (host debug/optimized disagree), ledgered in
  the registry delta.
- State defaults: float literals/constants in attribute
  position fold to call-free Bits construction
  (`Bits::<W>::ZERO`, or `ONES` shift/or arithmetic for
  nonzero patterns) because the purity rule rejects calls
  in defaults. Constant float arithmetic in defaults folds.
- Registry: combinational entries for all 54 float ops the
  transformer emits (add/sub/mul/div/sqrt/neg/abs/min/max/
  cmp_eq/cmp_lt/cmp_le/classify/is_nan/is_infinite/
  is_finite/to_bits/from_bits per width, plus 18 fcvt
  conversions), each with delta text; latency entries only
  for the real iterative unit: `FpDivSqrt32CL` f32 div/sqrt
  28 multicycle, `FpDivSqrt64CL` f64 div/sqrt 57
  multicycle. The Phase 1 skeleton latency entries naming
  `FpuLatencyCL` div 10 / sqrt 20 are removed: no unit
  meets those contracts exactly.
- `#[latency]` methods: signature and body rewrite
  combinationally (sim exact); each arithmetic op
  (add/sub/mul/div/sqrt) additionally resolves at the
  annotated `(latency, throughput)`: exact `FpDivSqrtCL`
  entry, or opt-in comb+delay fallback (warning + delta
  ledgered), else named `RegistryNoMatch` listing nearest.
  `FpuLatencyCL` (div 10 pipelined, sqrt 20 multicycle) is
  therefore a named error by default and transforms under
  `allow_comb_delay_fallback`.
- Named errors: float `%`, unsupported float methods
  (`sin`, ...), 128-bit fcvt casts, cast-to-float from an
  untracked source type, unparseable latency attributes.
  Blackbox float storage stays untouched, with a boundary
  obligation when float rewriting and blackboxes coexist.

Verification (`tests/float_autosynth.rs`, 10 tests):

- Rewrite structure: fields/args/returns/locals, all ops,
  comparisons, methods, literals, consts, casts; report
  site/delta counts; output re-parses.
- Registry: all 54 combinational entries resolve with
  `pure::` implementations and delta text; latency exact /
  no-match / fallback behavior incl. wrong-throughput miss.
- `FpuLatencyCL`: default named no-match; comb+delay
  opt-in transforms to synth + `Bits<64>` with 2 warnings;
  transformed source emits SV via `ratchet-sv` with the
  `fp_divsqrt` pure-helper source supplied (module
  `FpuLatencyCL` emitted).
- Equivalence vs host through the emitted helpers
  (`run_differential`): f64 arith/cmp/min/max/classify/
  neg/abs over directed specials (incl. sNaN and NaN
  payloads) + 8,000 random (8,324 cases); f64 casts
  (i32/u32/i64/u64/i16/u8 saturating wrapper + f32
  narrowing) over directed + 4,000 random; int->float
  endpoints + 2,000 random; f32 arith directed + 2,000
  random. NaN results compare canonicalized (the ledgered
  delta); min/max zero-sign canonicalized to the RISC-V
  choice.
- Transformed-source compile proof (scratch crate, not in
  tree): a synth component with float state defaults,
  latency div/sqrt at exact contracts, casts, and methods
  transforms and `cargo check`s clean against `ratchet` +
  `ratchet-stdlib` (warnings only). This caught two real
  constraints now handled: `pure::` call spelling and
  call-free state defaults.

Deviations / limits:

- Type tracking is syntactic, per file: float values
  crossing from other files or through generic/variant
  payloads rely on the assumed-width obligation or an
  annotation. Method resolution is by name for known
  signatures (ambiguous same-name signatures are dropped).
- The equivalence tests hand-mirror the emitted helper
  forms (asserted present in transformer output) rather
  than compiling generated code inside the test; generated
  code compilation is proven by the scratch-crate check
  above and SV emission by the `ratchet-sv` test.
- SV emission supplies only `fp_divsqrt.rs` as helper
  source; supplying `fp_foundation.rs` alongside makes the
  emitter fail to resolve `canonical_nan` (duplicate
  helper name across files) — an emitter/helper-supply
  constraint, not a transformer output issue.


## Auto-narrow phase (SPEC v0.26)

Date: 2026-12-23. Opt-in (`AutoConfig::narrow`, default
off; existing transformer behavior unchanged). Module:
`crates/ratchet-autosynth/src/narrow.rs`; tool:
`cargo run -p ratchet-autosynth --example narrow --
<in.rs> [--param DEPTH=64] [--bound free_count<=DEPTH]
[--saturate NAME] [--formal NAME]
[--transform out.rs report.md]`.

Mechanism:

- Domain: interval `[lo, hi]` with affine
  const-generic/config bounds (`a*PARAM + b` sums,
  `PARAM - 1`, `clog2(PARAM)`-affine) plus known-zero/
  known-one mask; join (sound slack for incomparable
  bounds, tightened by harvested parameter floors such as
  `DEPTH >= 2`), widening to the obligation ceiling or
  top (widening to the ceiling is explicitly *not* a
  construction proof).
- Transfer: assignment (state defaults, struct-literal
  inits, `Some(..)` payloads, compound assigns),
  arithmetic (overflow-pin aware), mask/shift/min/max/
  clamp/mod-constant and mod-parameter, casts, `len()` of
  arrays/batches, summary return bounds, comparison
  branch refinement (incl. affine `x + 1 < DEPTH`),
  counting loops (init 0, +1 once per iteration, proven
  iteration bound from while-guard/range/batch capacity;
  re-initialized counters take the max bound, accumulating
  counters the sum).
- Facts: `requires`/`ensures`/`invariant` predicates,
  `assert!` in bodies and `construct` (parameter floors),
  config `BoundFact`s, index-into-storage obligations
  (fault-matching: the original faults out of range).
  Summary range facts (param precondition, return bound)
  propagate through assignments (forward only when every
  assign source is bounded; reverse to params) and call
  sites (callee precondition onto the argument place).
  Place reads are resolved to their place key at
  collection time, so reused local names (`req` bound to
  different request types in one commit block) cannot
  re-resolve under the wrong owner.
- Obligation ladder per site, ledgered in
  `AutoReport::narrowing` plus site/obligation records:
  construction -> formal (named external discharge,
  property ledgered, not re-proven here) -> runtime
  assert (pre-narrow check on the wide value before
  `Bits::from_u64` truncation; bound-exceed faults) ->
  keep wide (named reason). Saturate opt-in per site
  clamps instead of faulting, ledgered as a delta.
- Rewrite: plain `usize`/`u64` storage fields and
  annotated locals to `Bits<W>`. Literal `W` for constant
  bounds or configured parameter values; symbolic
  `clog2(PARAM)` is not spellable as a Rust const-generic
  argument, so the spellable form is a `W_<PARAM>` const
  generic on the owner (equal bounds share one; different
  bounds over one parameter get per-field generics) plus
  a construct capacity assert (`W` covers the bound), or
  a capacity check at each write when there is no
  `construct`. State defaults respell call-free (`ZERO`,
  bit decomposition over `ONES` shifts); a symbolic or
  absent state default keeps the field wide, named.
  Reads widen via `.to_u64()`; arithmetic stays wide and
  the write crossing re-checks — `Bits<W>` arithmetic is
  never emitted, so the wrap-vs-fault trap (Bits wraps,
  plain int faults) cannot diverge silently. Contract/rdy
  attribute predicates mentioning narrowed fields respell
  reads as `.to_u64()`.
- Keep-wide with named reason: nested carriers
  (`Option`/array/enum payload, analyzed with proven
  width), port carriers (params/returns; precondition/
  return bound ledgered, caller side must transform too),
  unannotated locals, symbolic width whose parameter is
  not a const generic of the owner (request structs),
  signed carriers, unbounded/self-referential counters
  with no invariant, nested `clog2(clog2(..))` widths,
  width >= 64 / above the configured cap, negative lo.

Verification (`tests/narrow_autosynth.rs`, 22 tests):
domain unit tests; analysis (FIFO construction rung,
contract/assert/invariant/config carry-over, transfer
mask/shift/min/max/mod, counting loop, nested/unspellable
reasons); transformer (default-off unchanged, symbolic
`W_DEPTH` + construct assert, runtime check before
truncation on the wide value, literal field/local,
parameter values, saturate ledger, formal rung without
runtime assert, compound-assign wide arithmetic);
equivalence wide-vs-narrow directed bound-1/bound/
bound+1 + 10k random with fault matching, wrap-vs-fault
mutation caught by the harness, datapath `x + 1`,
stateful modulo-counter cycles, saturate subdomain. A
transformed FIFO (`head`/`tail: Bits<W_DEPTH>`,
construction rung) compiles and runs as a
`#[cl_component(synth)]` component against `ratchet` in a
scratch crate (warnings only; `Bits` must be in scope in
the output crate, as with float).

### StorageManager measurement (2026-12-23)

Command: `cargo run -p ratchet-autosynth --example narrow
-- /Local/chenpeng/nova/src/cl/storage_manager.rs`
(analysis only; `--transform` also runs and ledgers all
100 sites, rewriting none, reasons below).

Counting: analysis sites include inferred locals, so the
total (100) exceeds the census type-site count (55):
8 storage fields, 9 payload fields, 28 params, 10
returns, 45 locals. **93 narrowable** (19 construction,
74 runtime-assert), **7 keep-wide**, **0 rewritten**.

Widths: `Bits<clog2(DEPTH)>` x49,
`Bits<clog2(NUM_THREADS)>` x26, `Bits<clog2(DEPTH + 1)>`
x7, batch-cap widths (`clog2(MAX_ALLOCS + 1)` x3,
`clog2(MAX_INSERTS + 1)` x2, `clog2(MAX_SQUASHES + 1)`
x2, `clog2(2*MAX_ALLOCS + 1)`,
`clog2(2*MAX_ALLOCS + MAX_INSERTS + 1)`,
`clog2(NUM_THREADS + 1)`), and one merged-local width
`clog2(DEPTH + 2*MAX_ALLOCS + MAX_INSERTS +
MAX_SQUASHES + 1)` (`commit.i` reused across loops;
sound join slack, named imprecision). Construction rung
is the counting locals (`steps`/`cnt`/`alloc_count`/
`pending`/`reserved` class) and `count_entries` return
(`<= DEPTH`); runtime rung is the index-obligation class
(every `tid` at `clog2(NUM_THREADS)`, every entry index
at `clog2(DEPTH)`, incl. `AllocReq`/`InsertReq`/
`WriteReq`/`SquashReq`/`TidReq` fields, `nxt_ptr`/`head`/
`tail`/`free_head`/`PeekCursor::At` payloads, alloc/
insert/push/head/tail/free-head return bounds, and param
preconditions in the summary facts).

Keep-wide (7), all `unbounded` with provenance:
`StorageManager.free_count` and `StorageManager.count`
(self-referential counters, no invariant in the source;
supplying `--bound free_count<=DEPTH` makes the site
runtime-rung but the `DEPTH` state default has no
call-free `Bits<W>` spelling, so it still does not
rewrite), `count -> ret` (inherits `count`),
`ResetReq.tid` + `reset_storage.tid` (out-of-range reset
tid is a no-op in the source, no fault to match),
`reachable.idx` + `is_reachable.idx` (compared, never
indexed; out-of-range returns false).

Not rewritten (93), by named reason:
`local-annotation-required` x45 (locals are unannotated),
`port-carrier-kept-wide` x34 (params/returns),
`nested-carrier-not-rewritten` x7 (Option/array/enum
payloads), `symbolic-width-not-spellable` x7 (request
struct fields: `DEPTH`/`NUM_THREADS` are not const
generics of `AllocReq` etc.). Rewriting StorageManager
storage therefore needs the nested-carrier phase plus
either request-struct width generics or configured
parameter values; the analysis widths above are the
priced input to that phase.

Deviations / limits:

- Formal rung is a named external discharge, not a
  solver run inside the transformer; the property text
  is ledgered for the formal layer.
- Merged locals: same-name locals in one function share
  one place (join over incarnations); counting bounds
  take max when re-initialized per loop, sum when
  accumulating, but incomparable loop bounds join with
  slack (the `commit.i` width above).
- Relational bounds beyond counting loops (e.g.
  `cnt <= steps` without a guard on `cnt`) are not in
  the domain; such sites keep wide or take the counting
  bound only.
- Param entry asserts are not inserted for kept-wide
  ports: a precondition obligation is checked at the
  narrowed write crossing, not at function entry (an
  out-of-range insert anchor is a legal no-op in
  StorageManager and must not fault at entry).
- Use sites of a narrowed component type
  (`CompHandle<FifoCL<DEPTH>>`) are not updated to supply
  `W_<PARAM>`; that API change is ledgered as a delta.
