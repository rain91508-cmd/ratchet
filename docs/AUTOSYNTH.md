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

- Float datapath rewriting: float phase. Registry resolves
  names/contracts only; float sites outside
  `#[latency]`/blackbox are named errors.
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
