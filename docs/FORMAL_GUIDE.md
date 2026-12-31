# Formal Guide

User-facing consolidation of the formal surface. Verdicts,
ledgers, and design records live in the sibling `FORMAL_*.md`
files; this guide is syntax and workflow. Rust snippets below
are compile-verified in
`crates/ratchet-formal/tests/guide_examples.rs` or cited from
corpus contracts, so drift fails tests.

## Discharge classes and engines

Never conflate classes in counts:

- `smt` — SMT-LIB subprocess discharge. Pair-required means
  **any two independent engines** agreeing on a definite
  verdict (ruling 2026-12-25); default pair z3 + cvc5.
  Single-engine PASS never counts proven; definite
  disagreement is a hard failure; an Unknown leg neither
  counts nor vetoes; duplicate engine kind refuses by name.
- `lean` — Lean kernel proof / `decide`, axiom gate
  {propext, Classical.choice, Quot.sound} only.
- `lean+smt` — DIY translator statement discharged by SMT
  (trusted, no reconstruction), or lean-smt reconstruction
  for the leaf-abstracted Int fragment.
- `axiom` — `#[axiom]`, assumed, listed, never proven.

Engines: z3, cvc5 (Int + BV), bitwuzla (BV; Int refused by
name at capability probe), yices, boolector (sby legs).
Selection is configuration, not code:

```rust
let cfg = SolverConfig::from_env_map(&|k| map.get(k).cloned())?;
// RATCHET_FORMAL_SOLVERS=bitwuzla,z3
// RATCHET_FORMAL_SOLVER_TIMEOUT_SECS=60
// RATCHET_FORMAL_Z3 / _CVC5 / _BITWUZLA / _YICES = paths
```

One engine without explicit single policy refuses by name;
policy is never silently weakened. Tool absence is
skip-with-lines; `RATCHET_FORMAL_REQUIRE_SOLVERS=1` (or
`_REQUIRE_TOOLS=1`) makes absence a failure. The native-SVA
Verilator differentials were checked under Verilator 5.055,
which is the gate's minimum (`MIN_VERILATOR_VERSION`):
an older Verilator on PATH (e.g. Debian 5.020, which rejects
`##[m:n]`/`s_eventually`/`always`/`until` in properties)
skips with lines naming the found and minimum versions,
or fails under `_REQUIRE_TOOLS=1`; point
`RATCHET_FORMAL_VERILATOR` at a newer binary to run them.

CI runs this suite with solvers in the `formal-solvers`
job (`.github/workflows/ci.yml`): pinned OSS CAD Suite
2026-12-18 (SHA-256 verified, cached archive) provides
z3/cvc5/bitwuzla/boolector/yices, yosys + sby + the slang
plugin, Verilator 5.055, iverilog/vvp, and fst2vcd;
`scripts/check-formal-tools.sh` verifies the set by name
before the run. The job sets
`RATCHET_FORMAL_REQUIRE_SOLVERS=1` and
`RATCHET_FORMAL_REQUIRE_TOOLS=1`, points every
`RATCHET_FORMAL_*` tool path at the pinned suite, installs
the pinned nightly for the syn-parse differential, and
runs `cargo test --locked --release -p ratchet-formal --
--test-threads=2`. The plain `stable` job has no solvers,
so its formal legs are skip-with-lines and prove nothing
about discharge; `formal-solvers` is the CI evidence for
solver-gated verdicts. Env-gated heavy sweeps
(`RATCHET_FORMAL_UNKNOWNS_SWEEP`, `RATCHET_FORMAL_C3_SWEEP`,
and kin) stay opt-in and are not part of either job.

### Proof cache

Definite per-engine verdicts can be reused across
discharges and runs. Opt-in only, default off:

```rust
let cfg = SolverConfig::from_env()?
    .with_proof_cache(ProofCache::new(".proof-cache"));
let rs = cfg.check(&query)?;
// A later identical discharge answers from cache:
let rs = cfg.check(&query)?;
assert!(rs.iter().all(|r| r.cached));
```

`RATCHET_FORMAL_PROOF_CACHE=<dir>` enables it for every
`from_env` config (`=memory` memoizes in-process only,
`=off` disables explicitly; the CI `formal-solvers` job
sets a directory and restores it via `actions/cache`).
A hit requires the exact SMT-LIB query text, engine kind
and argv, and — when the present engine reports a
version — the recorded engine version; a version bump
stales entries out, an absent engine may still be
answered from cache (named `cached` on the result).
`Unknown` is never stored, and the timeout is not in the
key: a definite verdict is a fact about the query, not
the budget. Pair-required counting is unchanged — legs
cache independently, one cached leg never counts alone,
cached disagreement is the same hard failure. Corrupt or
query-mismatching entries are counted misses, never
verdicts; the directory is a trusted store at solver-
binary level (checksum detects corruption, not a writer
who can recompute it). `ProofCache::stats/inspect/
prune_to_bytes/clear` administer it. Scope is SMT-LIB
discharge through `SolverConfig`; sby refinement legs
and Lean are not cached.

### Portfolio parallelism

Engine legs and batch queries can discharge concurrently
under a bounded subprocess budget. Opt-in, default
sequential:

```rust
let cfg = SolverConfig::from_env()?
    .with_portfolio_workers(4);
let rs = cfg.check(&query)?;          // legs concurrent
let batch = cfg.check_many(&queries)?; // queries concurrent
```

`RATCHET_FORMAL_PORTFOLIO_WORKERS=<n>` (1..=64) enables it
for every `from_env` config. The budget is total solver
subprocesses in flight: a batch splits it across
concurrent queries, so nested leg parallelism never
exceeds it. Portfolio is scheduling only, never verdict
policy: every configured leg is awaited — no early cancel
when an agreeing pair lands first, because an unseen leg
could still disagree and definite disagreement is a hard
failure — result order is configuration/input order, a
batch error is the lowest-index one, and pair-required
counting, capability gate, proof cache, and absent-solver
skip discipline are unchanged. Speedup is therefore
slowest-leg instead of sum-of-legs for one discharge, and
budget-wide for batches; it composes with the proof cache
(cached legs spawn nothing). Scope is SMT-LIB discharge
through `SolverConfig`; sby refinement legs and Lean run
as before.

### Proof certificates

A discharge can carry independently checkable evidence
instead of resting on the engine pair alone
(`crate::cert`, schema `ratchet.proof-cert/1`):

```rust
let cfg = SolverConfig::from_env()?;
let cert = certify_query(&cfg, "bool-unsat", &query)?;
let report = check_certificate(&cert, Some(&query));
assert!(report.checked(), "{}", report.summary());
let json = cert.to_json();
let back = ProofCertificate::from_json(&json)?;
```

The certificate binds by SHA-256 the exact SMT-LIB query
text, the counted verdict, every engine leg (kind,
program, argv, version, verdict, proof-cache provenance),
and its evidence. Pair-required counting is unchanged: a
certificate never upgrades a single definite leg under
pair policy, definite disagreement is a hard failure at
capture and at check, and an Unknown verdict refuses
certification by name. Tampered query/proof/Lean text
fails the hash binding at import; wrong schema and
unknown fields refuse by name.

Evidence routes, by verdict:

- SAT: the model, checked by concrete replay against
  the query's assertions. Replay needs the originating
  `Query`; a certificate checked without it is
  `Unchecked`, named — the model is hash-bound but not
  replayed. Quantified/datatype asserts refuse replay
  by name.
- UNSAT: captured proof text (cvc5 Alethe, z3 native).
  The in-tree Alethe checker verifies the proof step by
  step, including `(anchor ...)` subproof scopes:
  top-level assumptions must be query asserts consumed
  once each, inner assumptions belong to their scope and
  a `subproof` step must discharge exactly them and
  conclude their negations plus the inner clause,
  resolution is chain-checked pivot by pivot,
  reordering/contraction set-checked, `symm`/`trans`/
  `refl` shape-checked, boolean tautology rules
  brute-force checked over the clause's atoms, and the
  final step must derive the empty clause (or the single
  `false` literal cvc5 derives). No rule name is trusted:
  theory steps (`trust`/`undefined`/`la_generic`/
  `lia_generic`/`cong`/`forall_inst`/unknown rules) count
  only when their premise clauses independently entail
  the conclusion clause. Bool/BV steps are decided by
  bit-blasting the entailment to CNF (arithmetic,
  comparison, shift, division, extract/concat/extend
  circuits with exact SMT-LIB zero-divisor and overshift
  semantics) and running an in-tree CDCL SAT solver
  (`bv_theory_steps` in the report). Int/array/datatype/
  FP steps are decided by a ground theory checker
  (`theory_steps`): lazy SMT over the step's atoms with
  exact rational-simplex + branch-and-bound linear Int
  arithmetic (div/mod by constant, abs, disequalities),
  nonlinear Int polynomials by ring normalization with
  monomial relaxation (square/tangent/product-
  monotonicity lemmas, sign branching, bounded
  enumeration over relaxation-proven bounds, and
  genuine-model search -- sound, and incomplete by name
  outside that fragment, as ground nonlinear Int is
  undecidable), congruence closure with equality
  sharing, array read-over-write and extensionality
  (including the proof's skolem witness index), datatype
  constructor distinctness/injectivity/selector/tester/
  acyclicity, and FP classification/comparison/equality/
  abs/neg/min/max plus exact arithmetic/conversion
  circuits (add/sub/mul/div/fma/sqrt/rem/
  roundToIntegral, `to_fp`/`fp.to_sbv`/`fp.to_ubv`, all
  five rounding modes, subnormals; a NaN result's bit
  pattern is left unspecified as SMT-LIB leaves it, and
  `fp.to_sbv`/`fp.to_ubv` are unconstrained when the
  value is unrepresentable) decided over bit patterns
  (all NaNs equal, `+0` distinct from `-0`). Quantified
  formulas are instantiated at the step's ground terms
  with skolem witnesses for the dual polarity. A step
  the checker can only abstract -- nonlinear Int beyond
  the relaxation/enumeration fragment, FP arithmetic
  outside the circuit fragment or its caps (cvc5
  symbolic FP proofs let-bind an exponential bit-blast
  DAG; steps over the let-expansion cap are unchecked
  by name, never expanded), Real/String
  arithmetic, recursive definitions, an undeclared name
  it cannot place, or any encoding/branching cap --
  makes the leg
  `Unchecked`, named by rule and reason (`trust_steps`
  counts only unchecked trust steps); a genuine
  counterexample fails the step by name. Z3 native
  proofs have no in-tree checker and are
  recorded-unchecked, named.
- UNSAT over Int/Bool: a Lean export (theorem `False`
  from the asserts, `omega` / Bool case split) attaches
  at capture; `check_certificate_with_lean` kernel-checks
  it and gates `#print axioms` to {propext,
  Classical.choice, Quot.sound}. BV sorts refuse the
  export by name (`bv_decide` rests on a native axiom
  outside that gate), as do datatype/spec/quantifier/
  div-mod forms. Absent Lean is a named unchecked
  reason, never a pass.

`Checked` only when an evidence route fully verifies;
`Unchecked` when the verdict stands on the engine pair
with the reason named; `Failed` on any binding,
agreement, replay, or proof-step violation. Signoff
folds certificates in via `add_certificate`: checked
under pair policy is `Proven`, checked-single and
unchecked-pair are `Bounded` with the unchecked reasons
in the assumption ledger, failed is `Failed`. The
`ratchet-cert-check [--lean[=PROGRAM]] CERT.json [...]`
binary checks certificate files standalone (exit 0
checked, 1 unchecked, 2 failed/refused).

## SVA properties (`sva!`)

Primary surface is near-verbatim SVA for the single-clock
concurrent fragment, plus multi-clock/checker authoring
that spells natively only (below) — not IEEE 1800
syntax-equivalent (2026-12-27 syntax audit). Leaves are census names,
validated against the encoded component; unknown or
out-of-fragment leaves refuse by name, and every IEEE
construct outside the fragment refuses naming the
construct and the supported alternative (catalogue
below; differential table `tests/sva_refusals.rs`).

```rust
let props = ratchet::sva! {
    census(count, pop_accepted, reset, req, grant, busy, done);
    p1: assert property (@(posedge clk) pop_accepted |-> count > 0);
    p2: assert property (@(posedge clk) reset |=> count == 0);
    resp: assert property (@(posedge clk) req |-> s_eventually grant);
    fair: assume property (@(posedge clk) always s_eventually grant);
    hold: assert property (@(posedge clk) busy s_until done);
    weak: assert property (@(posedge clk) busy until done);
    g2: assert property (@(posedge clk) grant[->2:4]);
    g3: assert property (@(posedge clk) req |-> grant[->2]);
    th: assert property (@(posedge clk) busy throughout grant[->2 within 4]);
    resp2: assert property (@(posedge clk) disable iff (reset) req |-> ##[1:4] grant);
};
```

Bounded fragment: `|->` overlapping, `|=>` non-overlapping,
`##n`, `##[lo:hi]`, sequences, `[*n]`/`[*m:n]`/`[*0]`,
sequence `and`/`or`, `$past`,
sampled-value system functions (below), `disable iff`,
bounded until/eventually, in-block
`spec name(params) = <prop>;` declarations, bounded
`forall(i, lo..hi, pred)` unrolled. Assert = bad stays 0,
cover = SAT hit, assume = per-cycle legality.

Bounds are IEEE constant expressions, evaluated at macro
time: delay `##[1:LAT]`, repetition `[*1:LAT]`,
goto/non-consecutive, ranged `always [0:LAT]`,
`nexttime [LAT]`, quantifier ranges, and family indices
accept arithmetic/bitwise/shift/comparison/ternary
expressions over literals (decimal/hex/binary/octal and
based, e.g. `4'd6`), `$clog2`, and parameters declared
in-block — `parameter int LAT = 2;` /
`localparam HI = LAT * 3;` (later assignments may use
earlier ones) — or passed as sequence/property formal
actuals. The macro cannot see Rust const items or const
generics, so an undeclared identifier in a bound refuses
by name; division by zero, overflow, and x/z digits
refuse by name too. A parameter name also substitutes
in select/replication bounds inside arithmetic
predicates.

```rust
let cb = ratchet::sva! {
    census(req, grant, busy);
    parameter int LAT = 1 + 1;
    localparam HI = LAT * 3;
    resp: assert property (@(posedge clk) req |-> ##[1:HI] grant);
    run: cover property (@(posedge clk) busy[*LAT:HI - 2]);
};
```

Sampled-value system functions over an expression, exact
IEEE 1800 semantics: `$rose(e)`/`$fell(e)` test the
operand's least significant bit against the previous
cycle, `$stable(e)`/`$changed(e)` the full value (so
`$stable(count)` fails on `2 -> 3`, where nonzero-ness is
stable), `$onehot(e)`/`$onehot0(e)` exactly/at most one
bit set, and `$countones(e)` as an arithmetic term in a
comparison. The operand is an arbitrary expression, not
only a census leaf (`$onehot(grant & mask)`,
`$stable(count + 1)`, `$countones($past(grant))`),
evaluated self-determined at its own width: bound
routes (SMT, monitor, native SVA, `eval_with_widths`)
wrap it there (`$countones(count + count)` on a 4-bit
count is 3 at count 15, not the mathematical 4); the
unbound evaluator is exact for width-independent
operands and undecided for width-sensitive ones, never
a mathematical-width guess. History functions
(`$rose`/`$fell`/`$stable`/`$changed`) are undecided at
attempt cycle 0, like `$past`; bit functions decide
immediately. Combinator forms `rose(x)`, `stable(x)`,
`onehot(grant & mask)`, `countones(x) <= 1` and
`Prop::sysfn_expr(kind, expr)` lower to the identical
AST. A temporal-sequence operand, an unknown leaf in
the operand, and `$onehot`/`$countones` on an
Int-sorted operand refuse by name (no width; Bool/BV
operands are exact in evaluator, SMT, monitor, and
native SVA). The optional clock argument of
`$rose`/`$fell`/`$stable`/`$changed`/`$onehot`/
`$onehot0`/`$isunknown` must spell `@(posedge clk)`
exactly; `$countones` takes no clock argument (IEEE).

`$past(expr[, n[, enable[, @(posedge clk)]]])` and
`$sampled(expr)` (IEEE 1800 16.9.3), in boolean and
arithmetic position (`$past(count, 2) == 3`): depth `n`
is a constant expression 0..=128 (empty = 1; in-block
parameters substitute, `$past(req, LAT)`; `n = 0` is
`$sampled`),
fixed history exact on every route, undecided before
cycle `n`. `$sampled` is the identity in the cycle model
(census leaves are sampled at the tick). The `enable`
gating expression counts only ticks where it was true,
strictly before the evaluation cycle. SMT compilation
over a finite unroll is exact: the search ranges over
the unroll's cycles before the attempt (width capped
by name at 128), and attempts before `n` enabled
ticks — or whose scan meets an undecided enable —
are undecided in SMT and evaluator alike, never a
pass or a fail; boolean and arithmetic positions,
negation, implication, and sequence operands all
compile through the three-valued decided pair.
Monitor RTL is exact streaming state, not a history
search: each distinct enabled-past occurrence gets an
enabled-sample shift register of depth `n` (the operand
is sampled only on ticks where the enable is decided
true; an undecided enable tick clears the register,
matching the evaluator's scan), presented as a
synthetic value+valid leaf pair and history-shifted
like any leaf, so attempts at every offset see the
value as of their own cycle; fewer than `n` enabled
ticks, or an undecided sampled operand, is undecided
through the three-valued pair, never a pass or fail
(boolean and arithmetic positions, negation,
implication, sequence operands, nested enabled-past,
and `$past` inside operand/enable all included; an
undecided enabled-past action argument reads the
register's zero value, verdicts stay exact). Native
SVA spells it natively
(native `$past` returns `x` before `n` enabled ticks
in a 4-state tool, and Verilator 5.055 rejects the
enable argument, checked — native enable text is
for external formal tools). The clock argument must
spell `@(posedge clk)` exactly; any other clock, a
non-constant depth, and extra arguments refuse by
name. Combinators: `Prop::past_n(p, n)`,
`Prop::past_enabled(p, n, enable)`, `Prop::sampled(p)`.

```rust
let sys = ratchet::sva! {
    census(req, grant, count, busy);
    edge: assert property (@(posedge clk) $rose(req) |-> ##[1:4] busy);
    quiet: assert property (@(posedge clk) $fell(req) |=> $stable(count));
    arb: assert property (@(posedge clk) $onehot0(grant) && $countones(grant) <= 1);
    masked: assert property (@(posedge clk) $onehot(grant & count, @(posedge clk)));
    prev: assert property (@(posedge clk) $past(count, 2) == $sampled(count));
    gated: assert property (@(posedge clk) busy |-> $past(req, 1, busy));
};
```
SVA breadth (bounded): cycle-bounded goto
`a[->2 within 4]` (match ends at the 2nd `a` within 4
cycles; Ratchet spelling), non-consecutive
`a[=2 within 4]` (may end after the 2nd `a`, before a
3rd), `seq intersect seq`
(common match end), `e throughout seq` (`e` on every match
cycle), `inner within outer`, `first_match(seq)` (earliest
end only). Combinators: `goto(p, n, bound)` / `goto_within(p, n, bound)`,
`nonconsecutive(p, n, bound)` / `nonconsecutive_within(p, n, bound)`, `intersect(a, b)`,
`throughout(e, seq)`, `within(a, b)`, `first_match(seq)`.
Count 0, bound > 64, liveness/property-form sequence
operands, and temporal `throughout` expressions refuse by
name. Evaluator match ends, SMT monitor compilation, and
monitor RTL share the semantics; native SVA emission
expands bounded breadth to the deciding-cycle `$past`
formula (variable-length `intersect`, needed to cap a
goto end idiomatically, is Verilator-unsupported,
checked), truth-exact at attempt+window.

IEEE occurrence-range goto `a[->2:4]` (combinator
`goto_range(p, lo, hi)`) ends at the 2nd, 3rd, or 4th
`a` whenever they come; non-consecutive `a[=2:4]`
(`nonconsecutive_range(p, lo, hi)`) may end on any cycle
after the 2nd `a` while the count through the end is
at most 4 (end rule below). The colon form is the
IEEE count range, never a cycle bound (the cycle-bounded
form spells `[->n within bound]`, above). Ranges are
liveness like unbounded goto: three-valued evaluator,
monitor RTL / SMT refuse by name, native SVA spells
`[->lo:hi]` / `[=lo:hi]` natively over a boolean
operand, ranking discharge via `prove_goto_ranked` at
count `lo`. Empty range, lo 0, and hi > 64 refuse by
name.

Unbounded goto `a[->2]` / `a[->2:$]` (combinator
`goto_unbounded(p, n)`) is liveness: the match ends at
the n-th `a` whenever it comes. The evaluator is
three-valued (true once the n-th occurrence is seen,
undecided before, never false finitely); monitor RTL
and SMT compilation refuse by name (no finite window),
discharge is ranking (`prove_goto_ranked`, below) or
native SVA, which spells `[->n]` natively over a boolean
operand (a temporal operand refuses by name there; a
pending attempt does not fail at `$finish` — an SVA
sequence property is weak, matching the evaluator,
while the ranking discharge proves the match ends).
Unbounded non-consecutive `[=n]`/`[=n:$]` (combinators
`nonconsecutive_unbounded(p, n)` /
`nonconsecutive_at_least(p, n)`) is liveness like
unbounded goto. `intersect`/`throughout`/`within`/
`first_match`/`.triggered` over an unbounded/range
operand refuse by name (they need a bounded match end).
Non-consecutive repetition ends after the lo-th
occurrence, never on its cycle: `a[=2]` with `a` at
cycles 1 and 3 ends at cycle 4 or later (before a 3rd
`a`), where `a[->2]` ends at 3 (IEEE 1800;
Verilator-checked). The cycle-bounded
`[=n within bound]` and occurrence-range `[=lo:hi]`
forms share the same end rule.

Repetition completion: consecutive repetition
`p[*m:n]`, `p[*0]`, `p[*m:$]`, `p[*]`, `p[+]`
(combinators `repeat(p, n)`, `repeat_range(p, lo, hi)`,
`repeat_unbounded(p, lo)`; `[*]` is lo 0 unbounded,
`[+]` lo 1), unbounded delay concatenation
`a ##[*] b` / `a ##[+] b` / `a ##[m:$] b`
(`concat(a, n, b)`, `concat_range(a, lo, hi, b)`,
`concat_unbounded(a, lo, b)`), and sequence `and`/`or`
(`seq_and(a, b)` / `seq_or(a, b)`: both/either match
from a common start; `and` ends at the later operand
end, unlike `intersect`'s common end and unlike
boolean `&&`/`||`; `and`/`or` disambiguate by operand:
sequence operands are sequence `and`/`or`, property
operands are property `and`/`or`). Concatenation is left-associative with exact
match ends (`a ##1 b ##1 c` ends `c` two cycles after
`a`), repetition operands may be multi-cycle
(`(a ##1 b)[*2]`), and an implication consequent starts
at the antecedent match end (`(req ##1 ack) |-> grant`
requires `grant` at the `ack` cycle). Empty matches:
`p[*0]`/`p[*0:hi]` admit the empty match; `empty ##0 b`
and `a ##0 empty` never match, `empty ##n b` (n>0) is
`b` delayed n-1, `a ##n empty` (n>0) ends n-1 cycles
after `a`'s end. An empty-admitting antecedent,
`.triggered` operand, delay/`$past` operand, or
repetition operand refuses by name. Bounded forms are
exact in evaluator, SMT, monitor RTL, and native SVA
(deciding-cycle expansion, truth-exact at
attempt+window). Unbounded forms are liveness:
three-valued evaluator (pending is undecided; `a[+]`
with `a` false at the attempt decides false, `a[*]` is
true by the empty match), monitor RTL / SMT refuse by
name, native SVA spells `##[*]`/`##[+]`/`[=n]`/`[+]`
natively over boolean/native-sequence operands
(Verilator-differential; `[=n:$]` and `[*m:$]` spell
IEEE natively but Verilator rejects the `$` bound,
checked, and `[*]`/`[*0:hi]` have no native sequence
spelling in this route -- bounded `[*0:hi]` expands,
unbounded `[*]` refuses by name there), ranking
discharge via `prove_nonconsecutive_ranked` for `[=n]`
and the eventually legs for `##[*]`-shaped forms.
Repetition counts cap at 64, empty ranges refuse by
name.

```rust
let rep = ratchet::sva! {
    census(req, ack, grant, busy, done);
    opt: assert property (@(posedge clk) req ##1 ack[*0:1] ##1 done);
    run: cover property (@(posedge clk) busy[*2:4]);
    both: cover property (@(posedge clk) (req ##1 ack) and busy[*2]);
    resp: assert property (@(posedge clk) (req ##1 ack) |-> grant);
    eventually_done: assert property (@(posedge clk) req ##[*] done);
    two_grants: cover property (@(posedge clk) grant[=2]);
};
```

SVA tail: `$isunknown(x)` (any bit X/Z, IEEE 1800) and
sequence `.triggered` (true in the cycle a match ends,
matches attempted every cycle; IEEE 1800 16.13.6).
`$isunknown` boundary, named: the property model is
2-state (Bool/BV/Int leaves, no X/Z, no per-cycle
validity leaf), so the evaluator and SMT compilation
are constant-false and `!$isunknown(x)` is vacuous on
those routes; monitor RTL and native SVA spell
`$isunknown(x)` natively, live only in a 4-state tool
(Verilator folds X/Z to 2-state, checked, so it cannot
witness X). Combinator `isunknown(x)`; expression
arguments are exact like the other bit functions. `.triggered` spellings:
`handshake.triggered` (named sequence), `(a ##1
b).triggered`, `a[->2 within 4].triggered`,
`first_match(seq).triggered`, combinator
`triggered(seq)`. Attempts before cycle `window(seq)`
are undecided (pre-trace match starts may end there);
SMT compilation refuses them by name and
monitor/native disable them via past depth
`window(seq)` plus inner history. Native emission
expands `.triggered` to the boolean `$past` formula
over match starts (`.triggered` spelling is
Verilator-unsupported, checked), deciding at the
attempt cycle. Liveness/unbounded `.triggered`
operands refuse by name; `.matched` is the multi-clock
form (authoring/native-only, below).

```rust
let tail = ratchet::sva! {
    census(req, grant, count, busy);
    sequence handshake; req ##1 grant; endsequence
    done: cover property (@(posedge clk) handshake.triggered);
    known: assert property (@(posedge clk) !$isunknown(count));
    arb2: assert property (@(posedge clk) grant[->2 within 4].triggered |-> busy);
};
```

Cheap property operators (IEEE 1800 property_expr):
`not p`, sequence/property `p and q` / `p or q`
(match-end semantics: `and` ends at the later component
end, `or` at either), `p implies q`, `p iff q`,
`if (c) p else q` (else optional; `c` must be boolean —
a temporal condition refuses by name; no else is
vacuously true when `c` is false), `case (e) v1, v2: p;
default: q; endcase` (`e`/item values are arithmetic
expressions at the attempt cycle, first matching item
wins, no match and no default is true; division in
`e`/items, empty case, duplicate default, and missing
item `;` refuse by name), `nexttime [n] p` (weak: passes
if the trace ends before the n-th tick) / `s_nexttime
[n] p` (strong: fails then; inside a trace both are
`##n p`), and overlapping `p until_with q` /
`p s_until_with q` (`p` holds through the `q` cycle;
liveness like `until`, equivalent to `p until (p and
q)`, so ranking discharge is `prove_weak_until` /
`prove_strong_until_ranked` with that right side).
Combinators: `pnot(p)`, `pand(a, b)`, `por(a, b)`,
`implies(a, b)`, `iff(a, b)`, `pif(c, p[, q])`,
`nexttime([n,] p)`, `s_nexttime([n,] p)`,
`until_with(a, b)`, `s_until_with(a, b)`; `case` is
sva!-surface + AST only. Precedence: prefix
`not`/`nexttime`/`if`/`case` > `until` family > `and` >
`or` > `implies`/`iff` > `|->`/`|=>` (`and` tighter
than `implies` checked under Verilator); parenthesize
mixed forms when in doubt. Bounded forms are exact on
evaluator/SMT/monitor/native; `until_with` refuses
SMT/monitor by name (liveness). Native boundaries,
named: Verilator 5.055 rejects temporal property
`if`/`case` with a pass action, `nexttime`/`s_nexttime`
outright, and `until_with` in complex property
expressions (all checked 2026-12-27), so those native
texts are for external formal tools; `implies`/`iff`
are Verilator-differential. A census leaf named like an
operator (`not`, `and`) still parses as a leaf where it
cannot be the operator.

```rust
let ops = ratchet::sva! {
    census(req, grant, busy, done, mode);
    p1: assert property (@(posedge clk) req implies grant);
    p2: assert property (@(posedge clk) if (req) ##[1:4] grant else not busy);
    p3: assert property (@(posedge clk) case (mode) 1: grant; 2, 3: busy; default: not req; endcase);
    p4: assert property (@(posedge clk) busy until_with done);
    p5: assert property (@(posedge clk) req |-> nexttime [2] grant);
    p6: assert property (@(posedge clk) req and busy or done iff grant);
};
```

Abort, strength, and ranged operators: `accept_on (c) p`
/ `reject_on (c) p` / `sync_accept_on (c) p` /
`sync_reject_on (c) p` abort with a pass (accept) or fail
(reject) verdict if the boolean condition `c` holds at
any cycle from the attempt start through `p`'s deciding
cycle inclusive — abort wins at the deciding cycle, and
after the decision it does not retroactively change the
verdict (checked under Verilator). Async vs sync differ
only between ticks, which the cycle-row model does not
carry (named boundary): both evaluate `c` on cycle rows
in evaluator/SMT/monitor, native SVA spells the distinct
forms. `strong(seq)` / `weak(seq)`: the sequence must
match; a decided no-match fails both, unmatched at trace
end strong fails and weak passes. Ranged `always [m:n] p`
(weak) / `s_always [m:n] p` (strong: the n-th tick must
exist), `always [m:$] p`, `eventually [m:n] p` (weak:
passes if time ends first) / `s_eventually [m:n] p` /
`s_eventually [m:$] p`; IEEE-illegal `s_always [m:$]` and
`eventually [m:$]`, bare `s_always p` / `eventually p`,
and empty ranges refuse by name. Combinators:
`accept_on(c, p)` family, `strong_seq(seq)`,
`weak_seq(seq)`, `ranged_always(m, n, strong, p)` /
`ranged_eventually(m, n, strong, p)` (`n = -1` spells
`[m:$]`, `strong` is 0/1). Bounded forms are exact on
evaluator/SMT/monitor/native (weak/strong agree inside
the unroll); unbounded ranged, liveness abort bodies,
and `strong`/`weak` over a liveness sequence refuse
SMT/monitor by name (native/evaluator routes). Native
boundaries, named: Verilator 5.055 rejects `strong(...)`
and `eventually [..]` / `s_eventually [..]` (checked), so
those native texts are for external formal tools; abort
or strong/weak over a deciding-cycle expansion body
refuses native by name (monitor/SMT/evaluator exact).

```rust
let abort_ranged = ratchet::sva! {
    census(reset, req, grant, busy);
    a1: assert property (@(posedge clk) accept_on (reset) req ##1 grant);
    a2: assert property (@(posedge clk) sync_reject_on (reset) busy);
    a3: assert property (@(posedge clk) weak(req ##1 grant));
    a4: assert property (@(posedge clk) s_always [1:3] grant);
    a5: assert property (@(posedge clk) eventually [0:4] grant);
};
```

Followed-by (IEEE 1800 16.12.9): `seq #-# p` starts
the property `p` at a `seq` match end, `seq #=# p`
the cycle after. It is the existential dual of
implication — true iff some match end has `p` holding
there; no `seq` match is false, never vacuous
(equivalently `not (seq |-> not p)`, where implication
requires `p` at every match end). The left operand
must be a sequence (a property-form or empty-match
left operand refuses by name); the right operand is
any property, and the operators are right-associative
with `|->`/`|=>` (`a |-> b #-# c |-> d` is
`a |-> (b #-# (c |-> d))`). Combinators
`followed_by(seq, p)` / `followed_by_next(seq, p)`.
Bounded forms are exact on evaluator/SMT/monitor and
native emission is the deciding-cycle expansion
(Verilator 5.055 rejects a sequence antecedent of
followed-by, checked); a liveness sequence or
property refuses SMT/monitor by name and native
spells `seq #-# p` / `seq #=# p` for external formal
tools. A disable/abort over a bounded followed-by
refuses native by name (deciding-cycle expansion
body; monitor/SMT/evaluator exact).

```rust
let followed = ratchet::sva! {
    census(req, grant, busy, done);
    f1: assert property (@(posedge clk) req ##1 grant #-# busy);
    f2: assert property (@(posedge clk) req #=# grant);
    f3: cover property (@(posedge clk) req |-> grant #-# busy |-> done);
};
```

Statement forms: `restrict property` (formal-only
directive: ignored in simulation evaluation — never a
violation, no action block — and a legality constraint
like `assume` in SMT, monitor, and native `restrict`),
`cover sequence (@(posedge clk) seq)` (hit at sequence
match end; property-form operands and `disable iff`
refuse by name), immediate `assert/assume/cover (expr)`
and deferred `assert #0 (expr)` / `assert final (expr)`
(boolean window-0 expression only, attempted every
cycle in the declarative block; temporal expressions,
sequence references, and `.triggered` refuse by name),
action blocks (pass and/or `else` fail statement
lists: display tasks `$display/$write/$strobe` and
radix variants, severity calls
`$info/$warning/$error/$fatal`, and `$finish/$stop`,
with format-string arguments evaluated at the
deciding cycle — `%d %b %h %x %o %c %s %t`, `%%`,
string and `$time/$realtime` arguments — multiple
statements under `begin .. end` (optional label),
and `if`/`case` guards flattened onto the statements
they control, first-match for overlapping case
items; assignments, user task calls, loops,
fork/join, and continuous `$monitor` refuse by name;
cover takes a pass action only, deferred immediate a
single unguarded call per side), and
`expect (@(posedge clk) prop)` (single blocking
attempt at cycle 0, pass/fail action at the deciding
cycle). `NamedProp::action_events` executes action
blocks concretely over a trace at exact deciding
cycles, rendering format arguments there
(`ActionEvent::rendered`; `$time` renders the
deciding cycle, `$fatal`/`$finish` end the event
stream; disable-aborted attempts execute nothing);
`bind_named_prop` binds action-argument leaves too;
`NamedProp::first_violation` is kind-aware
(cover/restrict never violate in simulation). Monitor
action execution is opt-in under
`RATCHET_MONITOR_ACTION`; native SVA spells the real
action blocks. Boundaries, named: Verilator 5.055
rejects `expect` and cannot parse deferred pass+else
action blocks (both checked), so those native texts
are for external tools and evaluator/monitor are the
differential routes; bounded cover-sequence native
emission uses the deciding-cycle `$past` formula (hit
at attempt+window, the monitor convention) because SVA
sequence `and` operand start semantics differ from
the evaluator match-end semantics (checked).

```rust
let stmt = ratchet::sva! {
    census(req, grant, reset);
    r1: restrict property (@(posedge clk) req |-> ##[1:4] grant);
    cs: cover sequence (@(posedge clk) req ##1 grant) $display("hit");
    ia: assert (req || grant) $info("ok") else $error("bad");
    d0: assert #0 (req || reset) else $warning("d0");
    ap: assert property (@(posedge clk) req |-> ##1 grant)
        begin $info("pass"); end else begin $error("fail"); end
    ex: expect (@(posedge clk) req ##[1:3] grant) $display("expass") else $error("exfail");
};
```

Expression breadth (IEEE 1800 expressions in arithmetic
predicates): bitwise `& | ^ ~`, reduction
`&x |x ^x ~&x ~|x ~^x`, shifts `<< >> >>>` (`<<<` is
`<<`; `>>>` is arithmetic only under a signed context —
a cast or signed sized literal — and logical otherwise,
as in SV), ternary `c ? a : b` (boolean condition,
expression branches), bit/part/indexed-part selects
`x[i]`, `x[hi:lo]`, `x[i +: w]`, `x[i -: w]` (part bounds
and indexed width constant; an indexed select below bit
0 reads the out-of-range bits as zero), and sized/unsized
based literals `4'b1010`, `8'hff`, `4'sb1111`, `'b1010`
(width 1..=128, value truncated to the width, x/z digits
refused by name; unsized is 32-bit). Precedence is SV,
not Rust: equality binds tighter than `&`, so
`count & 2 == 2` is `count & (2 == 2)` — parenthesize
`(count & 2) == 2` for the other reading. Bare `x[3]`
stays the const family index, not a bit select; spell a
bit select `x[3:3]`, `x[i]`, or `(x)[3]`. Width
semantics are IEEE-true at a binding: a comparison
sizes both sides to the wider operand and truncates
there (`count + count == 4'd14` holds at count 15 on a
4-bit leaf), an unsized constant is 32-bit signed (so
`count + 1 == 0` does not wrap at the leaf width, and
`count == 20` is false, never `count == 4`), signedness
holds only when every operand is signed (one unsigned
operand makes the expression unsigned and zero-extends:
`count == 4'sb1111` holds at count 15, `count > -1` is
false), shifts take the left operand's size with a
self-determined shift amount, a bare arithmetic
expression is self-determined (`count + count` as a
boolean wraps at 4 bits), and select/concat/reduction
operands are self-determined. SMT compilation, monitor
RTL, and native SVA apply the sizing from the census /
bound leaves automatically; the concrete evaluator
takes it through `eval_with_widths` /
`check_trace_with_widths` (unbound `eval` has no leaf
widths in its trace rows, so bare `~x`, `&x`/`~&x`,
signed-sized-vs-leaf, and bare-leaf concat stay
undecided there, never a wrong pass). Int-sorted
(count-like) leaves keep mathematical arithmetic at
every route: the census carries no SV width for them.
Concatenation `{a, b}` and replication `{n{a}}` are
width-carrying: operand widths sum (leaf width at the
binding, static width for sized literals/selects/casts),
and an unsized constant operand refuses by name (IEEE).
Streaming concatenation `{>>[slice]{..}}` /
`{<<[slice]{..}}` packs the operand bits MSB-first;
`<<` reverses the order of `slice`-bit blocks sliced
from the right (the leftmost block may be short, no
padding — `{<<4{6'b110101}}` is `6'b010111`), the
default slice is 1 bit (bare `{<<{x}}` bit-reverses),
and `>>` ignores the slice. The slice size is a
constant expression (in-block `parameter` included) or
a simple type (`byte`/`shortint`/`int`/`longint`/...);
zero/negative slice, a non-constant slice, and the
`with [..]` dynamic-array clause refuse by name.
Native SVA spells the streaming form under a size
cast (streaming in an implicitly cast context is
illegal, IEEE 1800 11.4.14); monitor RTL expands the
block reversal. The evaluator is exact
when every operand width is static or bound, and
undecided for a bare-leaf operand unbound. `e inside {v, [lo:hi]}`
desugars to the equality/range disjunction (native
emission spells the expansion; a pattern item
`4'b10xx` matches don't-care bits). Case equality
`===`/`!==` is `==`/`!=` in this 2-state model (named
boundary, like `$isunknown`); wildcard equality
`==?`/`!=?` takes a pattern literal with x/z/? digits
on one side and desugars to the masked comparison — a
known pattern MSB also pins the bits above the pattern
width to zero, a wildcard MSB leaves them free. A
pattern literal outside `==?`/`!=?`/`inside` refuses by
name.

```rust
let expr = ratchet::sva! {
    census(req, grant, count, i, mask);
    e1: assert property (@(posedge clk) (count & mask) == 4'b0010);
    e2: cover property (@(posedge clk) (req ? count[3:2] : count[i +: 2]) == 2'b10);
    e3: assert property (@(posedge clk) ((count << 1) & 8'h10) != 0 |-> ^count);
    e4: assert property (@(posedge clk) &count |-> count == 4'hf);
    e5: cover property (@(posedge clk) {count[3:2], mask[1:0]} == 4'b1010);
    e6: assert property (@(posedge clk) count inside {0, [3:5], 8, 10, 15});
    e7: cover property (@(posedge clk) count ==? 4'b10??);
        e8: assert property (@(posedge clk) count + count == 4'd14 |-> count == 4'd7 || count == 4'd15);
    e9: cover property (@(posedge clk) {<<4{count, mask}} == {mask, count});
};
```

Sequence/property ports, instances, local variables,
and match items (IEEE 1800 16.12/16.13):
`sequence name(formals); [locals] body; endsequence`
and `property name(formals); [locals] body;
endproperty` at sva! block level, instantiated as
`name(actuals)`, `name(.formal(actual))`, or bare
`name` when every formal has a default. Formals are
`sequence s`, `property p`, typed data (`int bound`),
or untyped, each with an optional `= default` actual;
an empty positional actual also takes the default.
Expansion is formal substitution (compound actuals
parenthesized) followed by the ordinary parse, so the
AST is identical to the inline spelling on every route
(evaluator/SMT/monitor/native); a data default can
spell a delay bound (`##[1:bound]`). Local variables
declare at the declaration head (`local int x;`,
`int x = expr;`) and capture in a match item
`(seq, x = expr)`; a use lowers to
`$past(expr, delta)` arithmetic (monitor reads
history, native spells `$past`). Variable-length
capture/use is supported: a capture at a
variable-length match end used a fixed number of
cycles later lowers by delta cancellation
(`(req ##[1:3] ack, x = data) ##1 out == x`, goto
and sequence-or ends alike), and a use after a
bounded variable delay `##[m:n]` or bounded
repetition `[*m:n]` with a live capture expands
into one fixed-offset alternative per length,
combined with `or` in positive (existential)
position and `and` in negative position
(implication antecedent, parenthesized `not`), so
every antecedent match still triggers its
consequent; expansion is capped at 256
alternatives. Named refusals: directional
(`input`/`output`/`ref`) and `local` formals,
packed/unpacked-dimension formals and locals,
missing/extra/duplicate actuals, unknown named
formal, recursive declarations (depth cap 16),
capture of an undeclared local, match-item
subroutine calls, a use whose delta crosses an
unbounded or non-branchable variable construct
(unbounded delay/repetition, goto/non-consecutive
end, sequence and/or/intersect composite, ranged
always/eventually), branching under
`first_match`/`always`/`until` antecedent/`iff`/a
repetition or goto operand/a bare `not`/`always`
(alternative expansion is not equivalent there),
and a capture inside a zero-admitting repetition
(the capture may never happen). End labels
(`endsequence : name`) must match.

```rust
let ports = ratchet::sva! {
    census(req, grant, data, out_data);
    sequence hs(sequence a, sequence b = grant);
        a ##1 b;
    endsequence
    property pipe;
        local int x;
        (req, x = data) |-> ##2 (out_data == x);
    endproperty
    property pipe_var;
        local int x;
        (req, x = data) |-> ##[1:3] (out_data == x);
    endproperty
    p1: assert property (@(posedge clk) hs(req));
    p2: assert property (@(posedge clk) pipe);
    p3: cover property (@(posedge clk) hs(req, grant).triggered);
    p4: assert property (@(posedge clk) pipe_var);
};
```

Pure helper functions (IEEE 1800 13.4, restricted):
`function [automatic] [return-type] name [(formals)];
[local declarations / assignments] return expr;
endfunction [: name]` at sva! block level, called as
`name(actuals)` in boolean or arithmetic position.
Formals are `input [type] name` (a bare name inherits
the previous type; the non-ANSI header `name;` with
`input` declarations in the body also spells). Types
are bit/logic/reg/wire (optionally signed/unsigned and
packed `[hi:lo]`), byte, shortint, int/integer,
longint, and time; an omitted return type is 1-bit
logic. Typed formals, locals, and the return value
truncate in their assignment context, so
`function logic [3:0] low(...)` returns the low four
bits and an `int` return is signed. Expansion is token
substitution (the in-block spec mechanism), so the AST
is identical to the inline expression on every route
(evaluator/SMT/monitor/native) and helpers may call
earlier helpers/specs. The pure fragment refuses by
name: output/inout/ref formals, formal defaults,
static functions/locals, void returns, statements
beyond local declarations/assignments/one final return
(if/case/loops/task calls), timing or temporal
operators, global leaf reads (sampled values enter
through formals), undeclared identifiers/calls, and
recursion (depth cap 16). An uninitialized local
starts at zero (IEEE x is outside the 2-state model);
assign before use.

```rust
let funcs = ratchet::sva! {
    census(req, count, cap);
    function automatic int room(input int count, input int cap);
        return cap - count;
    endfunction
    function bit full(input int count, input int cap);
        return count >= cap;
    endfunction
    f1: assert property (@(posedge clk) req |-> room(count, cap) > 0);
    f2: cover property (@(posedge clk) full(count, cap));
};
```

`let` declarations, clocking blocks, and defaults
(IEEE 1800 11.12/14.12/16.15): `let name[(formals)] =
expression;` at sva! block level, with the same
formals as sequence/property ports (typed/untyped/
`sequence`/`property`, defaults, named/empty actuals,
bare reference when every formal has a default).
Expansion is formal substitution + ordinary parse, so
the AST is identical to the inline spelling in
boolean/sequence/property and arithmetic position
(`let total = count + 1;` then `total == 3`); a let is
an expression, so `.triggered` on a let refuses by
name, as do recursive lets and shadowing an existing
binding. `clocking [name] @(posedge sig); endclocking`
and `default clocking [name] @(posedge sig);
endclocking` declare a clocking event (`posedge` /
`negedge` / `edge` / bare signal): a named block
spells `@name` / `@(name)` in the clock position, and
after a default clocking a concurrent statement may
omit the clock entirely (explicit clock stays legal).
A clocking event other than `@(posedge clk)` is
multi-clock authoring (next paragraph). `default disable iff <expr>;` (bare or
parenthesized) applies to later concurrent statements
with no explicit `disable iff` — an explicit disable
overrides the default, it does not merge with it
(Verilator-checked); cover sequence takes the default
too. Only one default clocking and one default
disable per block (IEEE), second declarations refuse
by name. Clocking block items (input/output skews,
signal lists) refuse by name: the single tick has no
skew/sampling model.

```rust
let let_clocking = ratchet::sva! {
    census(req, grant, count, reset);
    let ready = req && grant;
    let room(n = 4) = count < n;
    default clocking cb @(posedge clk); endclocking
    default disable iff (reset);
    p1: assert property (ready |-> ##1 grant);
    p2: assert property (@cb room(2) |-> grant);
    p3: assert property (disable iff (!reset) req |-> grant);
};
```

Multi-clock and checker authoring (IEEE 1800
16.12/16.13.6/17) is native-SVA only: the model has
a single tick `@(posedge clk)`, so there is no
multi-clock semantics to evaluate, prove, or monitor
— evaluator (`eval_checked` / `check_trace_checked`),
SMT compilation, and monitor RTL refuse these forms
by name, and plain `eval` returns undecided, never a
pass. Authoring surface: statement clocks
`assert property (@(posedge clk2) ...)`, nested
clocking events `req |-> @(negedge clk2) grant` /
`req ##1 @(posedge clk2) grant`, clocking blocks and
default clocking on other clocks, `seq.matched`, and
checker declarations `checker name [(input formals)];
statements endchecker [: name]` (formals are census
ports for the body, with optional default actuals
`b = grant`), and checker instantiation
`chk u1 (.a(req), .b(grant)), u2 (reset, req);`
(positional / named / empty = default actuals;
port connections may be omitted when every formal
has a default). Instantiation expands the body by
formal substitution in the declaration scope,
identical to the inline spelling on every route —
a single-clock instance evaluates, proves, and
monitors like the inline statements, statement
names prefixed `instance.` (nested instantiation,
a checker instantiating an earlier checker,
expands the same way, prefix per level; a clock
formal actual substitutes the clock signal, so a
multi-clock instance stays native-only). A checker
never instantiated in the block keeps the
declaration packaging (statements flatten wrapped
in `Prop::InChecker`); an instantiated checker's
packaging is suppressed, since the instance is
what executes and emitting both would double every
statement natively. Combinators: `Prop::clocked(edge,
signal, p)`, `Prop::matched(seq)`,
`Prop::in_checker(name, p)`; `@(posedge clk)` spelled
anywhere is the identity and keeps every route.
Native emission is the only route: extra clock
signals become input ports connected by name in
`bind`, checker statements group into one `checker`
declaration (`emit_native_checker`, grouped by
`append_native_sva`), and the checker/statement-clock
spelling is Verilator-differential. Nested clocking
events and `.matched` are Verilator-5.055 unsupported
(checked) — external formal-tool text. Nested
checker declarations, recursive checker
instantiation, unnamed checker instantiation,
checker parameter overrides and array instance
ranges, output/inout/ref or packed-dimension
checker formals, clocking-event expressions, and a
`$past` history guard under a non-single-tick
statement clock refuse by name.

```rust
let multiclock = ratchet::sva! {
    census(req, grant, reset);
    clocking cb @(posedge clk2); endclocking
    p1: assert property (@cb req |-> @(posedge clk) grant);
    sequence hs; req ##1 grant; endsequence
    p2: assert property (@(posedge clk2) hs.matched |-> grant);
    checker chk(input logic clk2, req, grant);
        p3: assert property (@(posedge clk2) req |-> grant);
        p4: cover property (@(posedge clk) grant);
    endchecker : chk
};
let checker_inst = ratchet::sva! {
    census(req, grant, reset, busy);
    checker hs(input logic a, b = grant, input c);
        p_resp: assert property (@(posedge clk) disable iff (c) a |-> ##1 b);
    endchecker
    hs u1 (.a(req), .c(reset));
    hs u2 (busy, req, reset);
};
```

Named-refusal catalogue (outside the fragment, refused
by name at macro time, never silently dropped):
statement forms — directional/`local` formals,
match-item subroutine calls, local use across an
unbounded/non-branchable variable-length construct,
variable-length branching under
first_match/always/until/iff or a repetition/goto
operand, capture inside a zero-admitting
repetition, recursive/shadowing `let`,
`.triggered` on a let, second default clocking /
default disable, clocking block items, nested
checker declarations, recursive/unnamed checker
instantiation, checker parameter overrides and
array instance ranges,
directional/packed-dimension/unused checker formals,
`bind` in the surface, `$asserton`-family control tasks,
temporal immediate expressions, cover `else` actions,
restrict action blocks, action assignments/user task
calls/loops/fork-join/continuous `$monitor`, deferred
multiple/guarded action statements, unsupported
action format conversions;
clocking — omitted clock with no default clocking
declared, undeclared `@name` clocking events,
clocking-event expressions, sequence event control
`@(seq)`, clocking event in infix position (spell a
nested clock as a sequence prefix); sequence
operators — `[*+]` (not IEEE; use `[*]`/`[+]`),
`.ended`, `.matched`/`.triggered` on a bare leaf,
undeclared parameter bounds (declare
`parameter`/`localparam` in-block); property operators —
IEEE-illegal `s_always [m:$]` /
`eventually [m:$]`, bare `s_always p` / `eventually p`,
nested `disable iff` in the sva! surface;
system functions — non-`@(posedge clk)` sampled-value
clock arguments, `$countones` clock/extra arguments,
temporal-sequence sampled-value operands,
non-constant `$past` depth,
`$global_clock`, `$inferred_clock`/`$inferred_disable`,
unknown `$name` functions/tasks; expression breadth —
streaming `with [..]` array-range clause and
zero/negative/non-constant slice size, unsized constant
concat operands, pattern literals outside
`==?`/`!=?`/`inside`, bitwise
operators in sequence/property position (`seq & p`;
expression position only), undeclared function calls
and impure function forms (pure helper section above),
string literals, sized literals
with x/z digits or width outside 1..=128, part-select
bounds that are not constant, and indexed-part width
that is not constant. Cast spellings that do not
tokenize as Rust macro input (`int'(x)`) fail at Rust
lexing before the macro runs; casts spell `(x as u8)`. A census leaf
named like a keyword (`eventually`, `and`) shadows the
refusal table and still parses as a leaf.

`disable iff (c) p` (combinator `disable_if(c, p)`) is
true asynchronous abort, IEEE 1800 semantics: if the
boolean condition `c` holds at any cycle from the attempt
start through the cycle `p` decides (inclusive), the
attempt is aborted — evaluator undecided (never a pass,
never a cover hit), SMT/monitor neither bad nor hit,
native SVA spells the actual `disable iff`. A disable
after `p` has decided does not retroactively abort it.
An implication body decides as soon as every antecedent
match-end offset is resolved (no match, or the consequent
already true there) — a goto antecedent whose count can
no longer be reached within its bound decides vacuous
before the bound expires, on every route.
The condition must be a boolean (window-0) expression; a
temporal/liveness/nested-disable condition refuses by
name. SMT `compile_at` is the not-false form (aborted
attempts do not fail assert/assume); `compile_hit_at` is
the decided-true cover-hit form. Native route boundaries,
named: nested disable refuses (IEEE disable is a
property_spec form; evaluator/SMT/monitor support the
nested combinator), and a disable over a deciding-cycle
expansion body (bounded until with boolean sides, bounded
goto/non-consecutive/intersect/throughout/within/
first_match, bounded repetition/concatenation/sequence
and-or, bounded sequence implication, bounded
followed-by) refuses because
that SVA attempt stays
pending until attempt+window — monitor/SMT/evaluator are
exact for those bodies. SMT/monitor disable expansion
caps the body window at 128, named; evaluator/native
have no cap.

Emission routes: monitor RTL (portable, yosys/SymbiYosys
form, differentially gated) and native SVA checker modules
+ `bind` (preferred external-tool form, opt-in, DUT text
byte-identical prefix; Verilator-differential).

Vacuity / antecedent reachability (`crate::vacuity`): a
proven implication whose antecedent never matches says
nothing about the consequent. Obligations are extracted
automatically — `|->`/`|=>`/`implies` antecedents,
`if`/`case`/`iff` branches, `disable iff` and abort-family
bodies deciding without abort, until left operand and
release, and a `cover` statement's own hit — each spelled
as a cover property (`vacuity_covers` names them
`<name>.vacuity.<path>` for monitor/native emission).
Nested antecedents are contextual: an antecedent inside a
consequent must be reached after the outer antecedent
matches (`seq #-# inner`), under its branch condition, and
without disable/abort first, so a flat antecedent hit
outside its context does not mask vacuity. Followed-by
carries no antecedent obligation (no match is false,
never vacuous). `check_vacuity(ts, named, depth)`
discharges every leg by bounded search over legal traces,
pair-required; `check_vacuity_block` runs a whole `sva!`
block modulo its other `assume`/`restrict` statements,
and an unsatisfiable assumption set is named separately
from unreachable antecedents. `Reachable` witnesses are
replay-verified concretely (attempt cycle and leaf rows
in the leg); `UnreachableWithinBound` is a bounded
verdict only, never an unbounded unreachability proof.
Liveness antecedents, multi-clock/checker packaging, and
covers whose window exceeds the depth refuse by name in
that leg while sibling legs still discharge.
`trace_vacuity` counts cover hits over concrete rows
(zero hits is vacuous on that trace).

```rust
let reports = check_vacuity_block(&ts, &props, 8)?;
assert!(reports.iter().all(|r| r.non_vacuous()));
let covers = vacuity_covers(&props[1]);
```

Formal mutation score (`crate::mutation`): property
quality measured by single-point design mutation.
`generate_mutants` mutates the init, step, next-state,
and output expressions of a transition system one point
at a time -- operator replacement (`bvadd`->`bvsub`,
`and`->`or`, comparison inversion), operand swap,
constant perturbation, condition negation,
negation/operand removal, variable stuck-at-zero, and
whole-site stuck-at-zero/one -- deterministically,
syntactically deduplicated per site, with stable ids
`<site>:<name>:<path>:<kind>:<detail>`. Legality
constraints, leaves, and obligations are not mutated:
constraints are the environment, leaves are what the
properties speak about. `check_mutation_score(ts, props,
depth)` discharges every mutant by bounded search for an
assertion violation, pair-required, modulo the block's
`assume`/`restrict` statements (covers are named as
ignored, never kill criteria; encoder obligations join
the criteria only under `include_obligations`). SAT
kills the mutant, with the killing assertion and attempt
named when the witness replays concretely; UNSAT is
survival within the bound. Survivors are classified by a
bounded equivalence miter against the original (shared
inputs; leaves, outputs, and state compared): no
observable divergence within the bound is
equivalent-within-bound and leaves the adjusted-score
denominator `killed / (killed + survived)`, while a
diverging survivor is observable property weakness (or
too small a bound). `raw_score` excludes nothing. A
baseline that already violates an assertion within the
bound refuses by name -- kill attribution would be
meaningless -- as do a block with no kill criterion and
liveness or over-wide criteria. Options cap the mutant
count (the report names the generated total and
truncation), filter kinds/sites, and can disable survivor
classification. `MutationOptions::order` (default 1)
generates higher-order mutants instead: combinations of
2 or 3 first-order mutations at distinct sites
(same-site combinations excluded, named; kind/site
filters apply to constituents; legs carry `order` and
constituent ids). Generation counts the full
combination census but constructs only up to
`max_mutants`. Every verdict is bounded: survival and
equivalence are within-depth statements, never unbounded
mutation adequacy.

```rust
let report = check_mutation_score(&ts, &props, 8)?;
assert!(report.killed() > 0);
println!("{}", report.summary());
```

`check_mutation_score_unbounded(ts, props)` discharges
the same classification over all lengths: assertion
attempts become latched events of a history-monitor
augmentation and IC3 proves the kill latch unreachable
or refutes it with a replayed counterexample prefix;
survivors split by an unbounded divergence product into
survived (proven property weakness) and equivalent
(proven no divergence at any cycle, out of the adjusted
denominator). IC3 caps and solver Unknowns report
unknown with the reason named, never survival. Liveness
criteria refuse (ranking/Büchi discharge liveness), as
do `expect` criteria (a cycle-0 attempt is finite; the
bounded score discharges it exactly). The baseline must
prove clean over all lengths for a non-provisional
score. Signoff `add_mutation_unbounded` maps killed to
Bounded, survived to Failed, and equivalent to a
proven-equivalence exclusion.

```rust
let report = check_mutation_score_unbounded(&ts, &props)?;
assert!(report.killed() > 0);
println!("{}", report.summary());
```

Formal fault injection (`crate::fault`): fault-tolerance
signoff, the runtime-fault dual of mutation score -- the
design is correct and the fault is in the running
hardware. `generate_faults` injects, per bit of every
Bool/BV state register and input, transient bit-flips
(single-event upsets: the bit reads flipped for exactly
the injection cycle) and permanent stuck-at-zero/one
(state forced in init and every next-state, input forced
at every read), deterministically with stable ids
`<site>:<name>[<bit>]:<kind>[@<cycle>]`. Int and datatype
signals have no bit census and are listed as excluded
with reasons, never silently skipped.
`check_fault_campaign(ts, correctness, detection, depth)`
discharges every fault by bounded search, pair-required,
modulo the blocks' `assume`/`restrict` statements
(covers named as ignored). Correctness assertions must
hold; detection assertions are written as firing
conditions, and encoder obligations join detection under
`include_obligations` (default on -- they are the
design's own checkers). Each fault classifies as
silent-corruption (a legal trace violates correctness
with no detection firing on it), detected (correctness
violated only where detection fires, or detection fires
while correctness holds), tolerated (correctness holds,
no detection, but observable divergence from golden), or
masked (no observable divergence within the bound, by
equivalence miter). `coverage()` is
(masked + tolerated + detected) / classified. A baseline
that violates correctness or fires detection unfaulted
refuses by name, as do no correctness criterion, an
injection cycle outside the depth, and liveness or
over-wide criteria. Options cap the fault count (the
report names the generated total and truncation), filter
kinds/sites, choose injection cycles (default every
cycle of the depth), and can disable masked
classification. `FaultOptions::max_bits` (default 1)
widens generation to multi-bit faults: every subset of
up to that many bit sites of one kind, within or across
signals, injected simultaneously under one shared
injection cycle (legs carry every `bit_sites` entry;
ids join sites with `+`). Generation counts the full
subset census but constructs only up to `max_faults`;
widths outside 1..=4 refuse by name, as do mutant
orders outside 1..=3. Every verdict is bounded: masked and
tolerated are within-depth statements, never unbounded
fault tolerance.

```rust
let report = check_fault_campaign(&ts, &correctness, &detection, 4)?;
assert!(report.silent() > 0);
println!("{}", report.summary());
```

`check_fault_campaign_unbounded(ts, correctness,
detection)` discharges the classification over all
lengths by IC3 over the same history-monitor
augmentation. Transient faults with no named injection
cycles inject at any cycle (a nondeterministic selector
chooses the single flip cycle, or never;
`generate_faults_unbounded` exposes the fault set, ids
suffixed `@any`); named injection cycles keep the
fixed-cycle systems. Detection must fire no later than
any correctness violation (same cycle counts): the
bounded route also credits later detection within the
depth, but over all lengths that is liveness, so a
violation reached with no detection up to that cycle is
silent-corruption here. Masked/tolerated require
correctness proven at every cycle and detection proven
never to fire, then split by unbounded divergence from
golden. IC3 caps and solver Unknowns report unknown,
never a classification; liveness and `expect` criteria
refuse by name. Signoff `add_fault_unbounded` maps
masked/tolerated/detected to Proven and silent to
Failed.

```rust
let report = check_fault_campaign_unbounded(&ts, &correctness, &detection)?;
assert!(report.masked() > 0);
println!("{}", report.summary());
```

Both widenings compose with the bounded and unbounded
campaigns unchanged -- a multi-bit fault or higher-order
mutant is discharged and classified by the same legs,
so a pair fault that is silent where each single is
detected (or a pair mutant that survives where its
constituents are killed) is named in the same report:

```rust
let faults = generate_faults(&ts, &FaultOptions {
    max_bits: 2, max_faults: Some(64), ..Default::default()
});
assert!(faults.iter().any(|f| f.bit_sites.len() == 2));
let mutants = generate_mutants(&ts, &MutationOptions {
    order: 2, max_mutants: Some(64), ..Default::default()
});
assert!(mutants.iter().all(|m| m.order == 2));
```

## Full LTL (liveness)

`s_eventually p` (F), `always p` (G, nestable; SVA
`s_always` is bounded-range only, `s_always [m:n] p`),
`a s_until b` (strong U), `a until b` (weak W), unrestricted
nesting — `always s_eventually grant` is fairness.

Finite evaluator is three-valued: an undischarged strong
obligation is undecided, never pass; `G F p` never passes
finitely. Monitor RTL and SMT compilation refuse liveness
by name, naming discharge routes: ranking proof
(`prove_eventually_ranked`, `prove_strong_until_ranked`,
`prove_weak_until`, `prove_goto_ranked` for unbounded
goto `occurrence[->count]`, `prove_nonconsecutive_ranked`
for unbounded non-consecutive `occurrence[=count]` —
occurrence eventually from
every invariant state, invariant preserved, induction
over occurrences, rank a per-occurrence countdown that
may reset on occurrence ticks; one-tick obligations
pair-required, fairness assumptions named in the
verdict), Büchi product (below), or external
formal tool via native SVA.

Büchi product (`crate::buchi`) discharges general LTL
shape -- nested `G F`, response under contention,
fairness combinations ranking cannot shape. A tableau
automaton for `¬φ ∧ fairness` (one acceptance set per
`U` subformula, degeneralized into a phase counter;
a transition *wraps* when it completes a cycle through
every acceptance set) is producted with the transition
system: an accepting product run is exactly a legal
trace satisfying every fairness assumption and
violating `φ`. `prove_ltl_buchi` proves emptiness by
acceptance ranking: user invariant and rank tuple over
system state plus `__buchi_state`, tuple decreasing
lexicographically on wrapping transitions and
nonincreasing otherwise, every obligation pair-required,
fairness assumptions named in the verdict. The typical
rank is a product potential: constant before the
automaton commits to the counterexample shape, then
the progress countdown. `find_lasso_counterexample`
searches a bounded accepting lasso (prefix + loop);
a SAT model is concretely replayed before being
reported, and both-engines-UNSAT is reported as
no-lasso-within-bound, explicitly not a proof. Atoms
are one-tick boolean propositions; history forms
(`$past`, `$rose`, `.triggered`) and sequence forms
(goto, repetition, concatenation) refuse by name, as
do tableau closures over the named cap.

```rust
let fairness = vec![("fair: GF en".to_string(), gf_en)];
let aut = buchi_automaton(&prop, &fairness)?;
let proof = prove_ltl_buchi(&ts, &prop, &fairness, &inv, &ranks)?;
let lasso = find_lasso_counterexample(&ts, &prop, &fairness, 8)?;
```

Rank synthesis (`crate::rank`) removes the rank from
the user's proof burden for the linear shape. The
template is `rank = c0 + sum c_i * f_i` over basis
features derived from boundary state (Int variables,
BV variables by exact unsigned bit decomposition,
Bool indicators, Bool-gated numeric features for
phase-gated countdowns; user basis expressions such
as `count * count` can be added or substituted).
`RankOptions::nonlinear_basis` (opt-in, off by
default) adds quadratic monomials of the numeric
features -- squares, cross products, Bool-gated
squares -- for ranks no linear form spells, such as
an unbounded reload `x := y` under a `y` countdown
(rank `y*y + x`); it is opt-in because nonlinear
solver legs can report Unknown where linear ones
discharge, and the wider basis changes which simple
rank is found first. Büchi synthesis gates the
monomials per automaton state like every feature.
Lexicographic synthesis
(`synthesize_eventually_rank_lexicographic` /
`synthesize_buchi_rank_lexicographic`, tuple length
1..=8, longer refused by name) searches a tuple of
linear components over the same basis by the same
counterexample-guided loop: a decrease sample
constrains the coefficient matrix by the
lexicographic condition itself (earlier components
equal up to the first that strictly decreases, later
components free to reset upward). That covers nested
countdowns whose inner reload is unbounded -- `x`
decrements, at `x == 0 < y` the outer `y` decrements
and `x` reloads to the new `y` -- where no scalar
linear rank exists at any weight (the reload defeats
every fixed weight ratio; only a quadratic form or
the tuple `(y, x)` works). Discharge is pair-required
through `prove_eventually_ranked_lexicographic`
(every component bounded below off-goal, tuple
strictly decreasing lexicographically on non-goal
ticks; an empty tuple is a named not-proven leg) or
`prove_ltl_buchi`'s tuple legs (strict lex decrease
on wrapping transitions, lex nonincrease otherwise).
`NoRankWithinTemplate` is the same bounded-template
statement, now over tuples of the requested length.
Coefficients are bounded and the bound escalates, so
simple ranks are found before weighted
(lexicographic-by-weight) ones. Search is
counterexample-guided: each candidate is checked
against the negated rank obligations, a SAT model is
a concrete transition the candidate mishandles, and
its feature values become a linear constraint on the
coefficients. Samples are validated concretely
before they constrain the search. A surviving
candidate is minimized (constant lowered, coefficients
stepped toward zero) and discharged by the existing
pair-required provers, invariant legs included -- the
search is never its own proof.
`synthesize_buchi_rank` synthesizes a piecewise-linear
product potential (features gated per automaton
state, so constant-before-commitment /
countdown-after is inside the template); only the
invariant remains user-supplied there (invariant
synthesis below removes that too).
`NoRankWithinTemplate` means the accumulated samples
prove no coefficient vector inside the configured
bounds works -- a statement about the template, not
the property; widen bounds, enable `nonlinear_basis`,
or add basis features. Caps and solver Unknowns
report `Unknown` with the reason named. Boundaries:
BV features are unsigned (signed countdowns need a
user basis feature), datatype state and BV width
over 64 contribute no automatic feature and BV width
over 16 no automatic nonlinear feature (noted in
the report), Bool-gated cross products and degree
over 2 are user-basis territory, and basis
expressions with spec applications, quantifiers, or
division/modulo refuse by name.

```rust
let synth = synthesize_eventually_rank(
    &ts, &inv, &goal, &fair, Some("fair: en"),
    &RankOptions::default(),
)?;
assert!(synth.proven(), "{}", synth.summary());
let synth = synthesize_buchi_rank(
    &ts, &prop, &fairness, &inv, &RankOptions::default(),
)?;
assert!(synth.proven(), "{}", synth.summary());
let nonlinear = RankOptions {
    nonlinear_basis: true,
    ..RankOptions::default()
};
let synth = synthesize_eventually_rank(
    &ts, &inv, &goal, &fair, Some("fair: en"), &nonlinear,
)?;
assert!(synth.proven(), "{}", synth.summary());
let synth = synthesize_eventually_rank_lexicographic(
    &ts, &inv, &goal, &fair, Some("fair: en"), 2,
    &RankOptions::default(),
)?;
assert!(synth.proven(), "{}", synth.summary());
let synth = synthesize_buchi_rank_lexicographic(
    &ts, &prop, &fairness, &inv, 2, &RankOptions::default(),
)?;
assert!(synth.proven(), "{}", synth.summary());
```

Invariant synthesis (`crate::inv_synth`) removes the
invariant itself for the two routes that still took
one: Büchi product and parametric safety. Houdini
predicate abstraction over an auto-derived candidate
pool -- atoms of bad/domain/auto-invariant/seed, Bool
variables, comparisons between numeric state/parameter
variables and against the constants the system spells,
and guarded implications `guard => comparison` (Bool
guards, and `__buchi_state == s` per automaton state,
for phase-conditional bounds) -- computes the greatest
inductive subset, model-guided, one query per round.
That subset is the strongest invariant the pool can
spell, so a failed final discharge reports
`NoInvariantWithinPool`: a statement about the pool,
not the property. Widen it with user `predicates` or a
`seed` invariant whose conjuncts join the pool (seed
material is a candidate, never assumed; a
non-inductive conjunct drops and the drop is counted).
The search is never its own proof:
`synthesize_parametric_invariant` discharges through
the parametric domain/base/safety/step legs, and
`synthesize_buchi_invariant` feeds the product
invariant to rank synthesis and the Büchi discharge,
so neither invariant nor rank is user-supplied there.
`InvariantSynthOptions::nonlinear_predicates`
(opt-in, off by default) appends polynomial
comparisons over Int variables -- sums/differences,
squares, cross products, and sums of squares, each
`<=` / `>=` a variable or a spelled constant -- for
conservation bounds such as `x + y <= N` that no
comparison candidate spells inductively; nonlinear
candidates are unguarded, append after the guarded
implications in priority order (sums against
variables first), and truncate at the pool cap with
a note, and BV variables contribute none (their
arithmetic wraps), also noted. Boundaries: without
the opt-in the pool is comparisons and guarded
comparisons; with it, degree at most 2 against a
variable or constant -- a polynomial against another
polynomial, higher degree, or a guarded polynomial
needs a user predicate or seed conjunct; datatype
state, quantifiers, and spec applications in
candidates refuse by name; pool/query caps are
named.

```rust
let synth = synthesize_parametric_invariant(
    &sys, &bad, &InvariantSynthOptions::default(),
)?;
assert!(synth.proven(), "{}", synth.summary());
let synth = synthesize_buchi_invariant(
    &ts, &prop, &fairness, &InvariantSynthOptions::default(),
)?;
assert!(synth.proven(), "{}", synth.summary());
let nonlinear = InvariantSynthOptions {
    nonlinear_predicates: true,
    ..InvariantSynthOptions::default()
};
let synth = synthesize_parametric_invariant(&sys, &bad, &nonlinear)?;
assert!(synth.proven(), "{}", synth.summary());
```

## Safety by IC3/PDR (`crate::ic3`)

One-step induction needs an invariant that is already
inductive. When the safety statement is true but not
inductive -- an arbitrary state satisfying it can step
to a bad state, no reachable state can -- IC3/PDR
discovers the strengthening. `prove_safety_ic3(ts,
&bad)` takes a Bool `bad` over boundary state only and
maintains frames `F0 = init`, `F1, F2, ...`
over-approximating states reachable in at most `i`
ticks. A bad state in the frontier frame is blocked by
learning a clause (negation of a cube of state-equality
and predicate literals), generalized by MIC: literals
drop while the cube stays init-disjoint and inductive
relative to the previous frame. Clauses
propagate forward; two adjacent equal frames give a
candidate invariant, verified independently (init /
safety / step, pair-required) before `Proven` is
reported -- the search is never its own proof. A
counterexample trace is concretely replayed (init,
legality, next-state agreement, bad last) before it
counts. Caps (`max_frames` / `max_clauses` /
`max_queries`) and solver Unknowns report `Unknown`
with the reason named.

Predicate literals come from `Ic3Options::predicates`,
atoms extracted from `bad`/seed formulas, Bool state
variables, and -- by default -- auto-derived
relational predicates over the numeric state in the
cone of `bad`: pairwise order/equality in both
directions, unit-offset lags (`x + 1 <= y`,
`y <= x + 1`), constant bounds from constants the
cone mentions (and one step off them), signed BV
order, and pairwise sum bounds (`x + y <= c`).
Derivation is vocabulary only: learned clauses still
discharge init-disjointness and relative
inductiveness, and the invariant is still verified
independently, so a derived predicate costs queries
but never soundness. MIC generalization drops
literals in rank order (state equalities, atoms,
derived relational, user predicates last) in chunks,
so the larger vocabulary does not cost two queries
per irrelevant literal. `report.relational_predicates`
lists what was derived and `report.predicates` the
full vocabulary; truncation at
`max_relational_predicates` (default 32) is noted in
`seed_notes`, and `relational_predicates: false`
restores the equality/atom vocabulary. Supply
`predicates` for strengthenings outside the derived
vocabulary (nonlinear, wider coefficients, relations
over state outside the cone). Seed
material is never assumed: `seed_invariant` and each
`seed_clauses` entry must discharge init + preservation
or the call refuses by name; the encoder
`auto_invariant` is validated the same way and
rejected with a note (search continues without it)
when it does not discharge. Boundaries, named:
input/internal-dependent `bad` has no frame meaning
(encode a state flag or use BMC/`prove_safety`);
datatype state, spec applications, and quantifiers
refuse; a strengthening outside the derived
relational vocabulary may not converge and then
reports cap `Unknown`, not a verdict.

```rust
let report = prove_safety_ic3(&ts, &bad)?;
assert!(report.proven(), "{}", report.summary());
let invariant = report.invariant.expect("discovered invariant");
```

## CEGAR slicing automation (`crate::cegar`)

Cone slicing was hand-built per design; CEGAR
automates it. `prove_safety_cegar(ts, &bad)` tracks
only the state variables `bad` reads, cone-slices
the step to their next expressions, havocs untracked
state the slice reads as free inputs, and discharges
the abstraction by IC3. An abstract counterexample
is replayed concretely: bad on a legal prefix is a
real counterexample; otherwise the first divergence
guides refinement -- untracked variables whose
havoc value disagrees with concrete state become
tracked, and legality constraints the replay
violates enter the abstraction with their state
cone. Every refinement adds a tracked variable or a
constraint, so the loop terminates; the refinement
cap reports `Unknown` named. A proven abstract
invariant is re-verified on the concrete system
(init / safety / step, pair-required) before
`Proven` -- the abstraction search is never its own
proof. State outside the cone of influence
(`cone_of_influence`: next-state dependency closure
plus constraints guarding cone inputs) is never
tracked, and the report records the cone, the final
tracked set, and every iteration's slice and
refinement reason. Seed material, predicates, and a
used auto-invariant force-track their variables
(noted, never silently dropped to fit the slice);
`initial_tracked` widens the start set,
`max_refinements` caps the loop, and
`CegarOptions::ic3` carries predicates, seeds, IC3
caps, and solver policy. `slice_transition_system`
exposes the sliced abstraction directly. Boundaries
match IC3 (Bool state `bad`; datatype state, spec
applications, quantifiers refuse by name), plus:
step targets must not shadow state/input names, and
every state variable needs init and next-state
entries for concrete replay.

```rust
let report = prove_safety_cegar(&ts, &bad)?;
assert!(report.proven(), "{}", report.summary());
assert!(!report.tracked.iter().any(|n| n == "noise"));
```

## Parametric proofs, all N (`crate::parametric`)

A design family proved one instantiation at a time --
capacity 4, then 8, then 16 -- has no theorem about the
family. A `ParametricSystem` keeps named scalar
parameters (`Int` / `BV` / `Bool` values: capacity,
threshold, limit) symbolic in the init, step,
constraints, next-state, invariant, and bad
expressions, under a domain predicate over the
parameters alone (`1 <= N`, `N <= M`, `limit <= 200`).
The parameter is the same value at every cycle: tick
unrolling renames state, inputs, and step internals per
cycle and never renames a parameter.
`prove_safety_parametric(sys, &invariant, &bad)`
discharges, pair-required, the induction for every
parameter value in the domain at once: `domain`
(satisfiable -- an empty domain reports `VacuousDomain`,
never a vacuous proof), `base`
(`domain /\ init(N) => invariant(N)`), `safety`
(`domain /\ invariant(N) /\ tick(N) => !bad(N)`), and
`step` (`domain /\ invariant(N) /\ tick(N) /\ !bad(N)
=> invariant-next(N)`). A SAT leg is an induction
witness at a named parameter value, replayed concretely
against that instantiation before `NotProven` is
reported; it is not a reachable counterexample (a weak
invariant fails `safety` on a state no instantiation
reaches). `check_parametric_bmc(sys, depth, &bad)` is
the bounded companion: UNSAT proves no bad tick within
the depth for any parameter in the domain, SAT returns
a replayed counterexample naming the parameter values.
`sys.instantiate(&values)` substitutes concrete values
(refusing values outside the domain) to recover an
ordinary transition system for differential checking
and every existing per-instance route.

Boundaries, named: parameters are values in
expressions. A parameter that changes the shape of the
system is structural, not a parametric proof here: a
family length (the state census, a batch capacity that
unrolls slots) is the structural proof of the next
section, and a bit width (a sort) remains encoder
specialization, proved per instantiation. Quantifiers, spec
applications, and datatype applications in the
template, domain, invariant, or bad refuse by name.
The invariant is over boundary state and parameters;
`bad` may also read inputs and step internals.

```rust
let sys = ParametricSystem::new(ts, vec![Var {
    name: "N".into(), sort: Sort::Int,
}], Expr::uge(Expr::int_var("N"), Expr::int(1)))?;
let report = prove_safety_parametric(&sys, &invariant, &bad)?;
assert!(report.proven(), "{}", report.summary());
let inst = sys.instantiate(&BTreeMap::from([("N".to_string(), 4)]))?;
```

## Structural proofs, all family lengths (`crate::structural`)

Parametric proofs keep a scalar *value* symbolic. A
family *length* -- lanes, slots, entries unrolled
into the state census -- changes the shape of the
system, and proving 4, then 8, then 16 lanes is not a
theorem about the family. A `StructuralSystem` is a
replicated-cell family: a structural size parameter
`N` (an `Int` length, `N >= 0` by definition, further
restricted by a domain predicate), an optional second
structural size `M` making the family a grid of `N`
rows by `M` columns (second index `j`), optional
scalar value parameters beside them, shared scalar
state and inputs (control), per-cell family inputs,
and per-cell state fields. Cell templates (`init`,
`next`, legality constraints, invariant, bad) are
expressions over the cell indices `i` (and `j`), the
sizes, the parameters, the shared scalar
state/inputs, and the cell's own field and
family-input values. A cell may also read its
immediate neighbours -- `structural_prev("val", sort)`
/ `structural_next` along `i`, `structural_left` /
`structural_right` along `j` in a grid, for fields
and (outside the invariant) family inputs -- with
clamped boundary semantics: an edge cell reads itself
(`@prev` at `i = 0` is the cell's own value, `@next`
at `i = N - 1` likewise). Scalar and cell templates
may read aggregate reductions over the whole family:
`structural_sum(field)` (Int field),
`structural_count(field)`, `structural_any(field)`,
and `structural_all(field)` (Bool field).
`prove_safety_structural(sys, &prop)` discharges,
pair-required, one induction for every size in the
domain at once: `domain` (satisfiable -- empty
reports `VacuousDomain`), `base` (scalar init and
every cell's init imply the invariant), `safety`
(invariant and a legal tick imply no scalar bad and
no cell bad), and `step` (invariant, legal tick, and
no bad imply the invariant at the next boundary).
Negations are stated at a distinguished witness cell,
so a SAT leg names the sizes, the parameters, and the
witness cell's own, neighbour, and aggregate values,
replayed concretely against the templates before
`NotProven` is reported; it is an induction witness,
not a reachable counterexample.
`check_structural_bmc(sys, depth, &prop)` is the
bounded companion. `sys.instantiate(&values)` expands
concrete sizes into an ordinary transition system
(`field[i]` / `field[i,j]` state, per-cell inputs
likewise, neighbour reads substituted at the clamped
concrete neighbour, aggregates expanded to the
concrete reduction over the cells -- empty family:
sum/count 0, any false, all true; cell count capped
at 1024 for the expansion only), and
`sys.instantiated_property` expands the invariant/bad
pair with it, so the structural theorem
differential-checks against its instances. Signoff
adapters are `add_structural` / `add_structural_bmc`
(the latter `Bounded`, never folded into `Proven`).

The encoding is exact in both forms.
Index-independent cells (no template reads `i`, `j`, a
neighbour, or an aggregate, the replicated-lane common
case) discharge quantifier-free at the witness cell:
a family violation restricts to that cell, and a
witness-cell violation extends to a constant family
(a cell violation needs both sizes `>= 1`), so the
ground encoding is equisatisfiable with the
quantified one. Otherwise the family encodes as
SMT-LIB arrays indexed by `Int` (nested
`(Array Int (Array Int T))` for a grid) with per-cell
statements quantified over the index ranges,
neighbour reads as selects at the clamped index term
(quantified array theory, capability-gated by name).
`any` / `all` aggregates encode exactly as the
quantified exists / forall. `sum` / `count` do not
encode by recursive definition (measured: both
engines time out on `count <= N` through
`define-fun-rec`); they are uninterpreted functions
of the family array and the size(s), constrained only
by generated lemma asserts that are theorems of the
intended reduction -- count bounds, zero/full, subset
monotonicity; sum zero-array, conditional upper/lower
bounds (every cell `<= hi` implies `sum <= N * hi`,
with instances at the bound terms the templates
mention), pointwise-equal arrays give equal sums, and
delta bounds -- the cross-array lemmas as instances
between the family arrays at adjacent ticks, since
the forall-array forms are measured to make both
engines report Unknown on minimal aggregate SAT legs.
Every lemma is valid, so `Proven` is
sound; the abstraction is incomplete, so a SAT leg
whose witness depends on abstract aggregate values is
never `NotProven` on the abstract model alone.
Quantified-array SAT legs are also where engines are
incomplete (cvc5 reports Unknown on neighbour SAT
legs z3 decides), so a SAT leg that is not
pair-confirmed, or whose replay fails, or that reads
`sum` / `count` aggregates is confirmed concretely
before any `NotProven`: the leg is re-discharged
pair-required on the concrete instantiation at the
model's sizes and parameters (aggregates exact there,
confirmation capped at 256 cells), and only a
pair-confirmed concrete SAT reports `NotProven`, with
the witness rebuilt from the concrete model (the
model's size capped at 256 cells, then a small-size
instance search, since an abstract model may name a
huge family for a one-cell failure).
Otherwise the verdict is `Unknown`, named -- never a
false verdict either way.

Boundaries, named: neighbour reads reach offset 1
along an axis only; a wider offset, a diagonal
neighbour, or a neighbour read in `init`, the domain,
or scalar scope refuses by name, as do `@left` /
`@right` and the index `j` without a second
dimension. Aggregates reduce family *fields* only, in
scalar next / constraints / bad / invariant and cell
next / constraints / bad / invariant; an aggregate
over family inputs, of an unknown field, or at the
wrong field sort refuses by name. There are at most
two structural dimensions. A bit *width* that changes
a sort remains encoder specialization, proved per
instantiation -- family *shape* is structural here,
width is not. Quantifiers, spec applications, and
datatype applications in templates refuse by name.

```rust
let report = prove_safety_structural(&sys, &prop)?;
assert!(report.proven(), "{}", report.summary());
let inst = sys.instantiate(&BTreeMap::from([
    ("N".to_string(), 8),
    ("LIMIT".to_string(), 3),
]))?;
assert_eq!(inst.name, "slots[N=8, LIMIT=3]");
// Neighbour pipeline + aggregate invariant, same route:
let report = prove_safety_structural(&pipeline, &pipeline_prop)?;
assert!(report.proven(), "{}", report.summary());
```

## Protocol property packs (`crate::protocol`)

Ready/valid, AXI channel, credit, APB, and req/ack
rules, plus deadlock (`eventually_progress`),
bounded-latency (`latency_bound`), and throughput
(`throughput_at_least` / `throughput_at_most`)
templates, as named
`NamedProp` bundles over census leaves. A pack is data,
not a new discharge route: its asserts, assumptions,
and covers feed the evaluator, SMT BMC, monitor/native
SVA, vacuity, and mutation score exactly like
hand-written `sva!` statements, and statement names are
`<prefix>.<rule>` so a violation names the broken rule.
Liveness is never silently assumed: eventual-ready /
eventual-ack / eventual-progress enter as assumptions
only when explicitly requested (the fairness input to
Buchi/ranking), or as asserts when the design owes the
response. Covers for transfer/stall, full/empty,
read/write-complete, and handshake ship with each pack
so vacuity has antecedents to reach.

Boundaries, named: AXI "VALID must not wait for READY"
is a combinational-dependency rule, not observable from
cycle traces, and is not asserted; APB is the
single-completer setup/access form; credit counts
outstanding sends against a fixed capacity. Empty or
duplicate role bindings, zero capacity, latency
bounds over the 128-cycle window cap, and trivial
throughput bounds (at-least 0, at-least over the
window, at-most at or over the window) refuse by
name; merging packs with duplicate statement names
refuses.

```rust
let pack = ready_valid(&ReadyValid {
    prefix: "in".into(), valid: "in_valid".into(),
    ready: "in_ready".into(), data: Some("in_data".into()),
    reset: Some("reset".into()), ..Default::default()
})?;
pack.validate(&ts)?;
```

## Throughput bounds (`crate::throughput`)

Latency bounds one request's wait; throughput bounds
the rate. A `ThroughputBound` is a one-tick Bool
event (grant, transfer, completion), an optional
one-tick Bool demand that must hold on every cycle
of the window, and a count-per-window rate:
`at_least` is the sustained-service guarantee (at
least 1 completion in every 4-cycle window while
work is pending), `at_most` is the bandwidth cap
(no burst above the rate in any window; demand
`None` counts every window). A window bound is
stronger than a long-run average: it bounds burst
and starvation at the window scale, certifying a
sustained rate of `count / window` events per cycle.
Bounds build from `Expr`s or from census names
(`at_least_leaf` / `at_most_leaf`: leaf, output,
Bool state, or Bool input, ambiguity refused by
name), so a transfer event spells
`valid && ready` as an expression.

`prove_throughput(ts, &bound)` discharges all
lengths: a bounded witness search first (depth
`window + 16` by default) refutes most violations
and witnesses most demand windows in two solver
legs, and only a bound with no bounded witness
goes to IC3. The violating window is a finite formula
over the last `window` cycles, latched into state
by a history monitor and proved unreachable by IC3
(pair-required final verification), or refuted by a
counterexample replayed concretely with the
violating window named (start/end cycles, event
cycles inside). `check_throughput_bmc(ts, &bound,
depth)` is the bounded companion (depth must fit a
whole window), never folded into the unbounded
verdict. `bound.trace_violation(rows)` is the
concrete window predicate both routes replay
against. The protocol-pack spellings
`throughput_at_least` / `throughput_at_most` carry
the same predicate as data (demand at every offset
implies `event[->count within window - 1]`, resp.
forbids the `count + 1`-th event in the span) for
the evaluator / monitor / native SVA routes.

Vacuity is discharged, not assumed away: behind a
proven verdict a second leg asks whether a
demand-complete window is reachable at all under
the same assumptions. Proven unreachable reports
`Vacuous` (signoff `add_throughput` folds it
Unknown, never Proven -- a demand that never
completes a window certifies no service); a
reachable window is named in the notes; an Unknown
vacuity leg is named as such. Assumptions are
`assume`/`restrict` statements in
`ThroughputOptions`, named in the report; covers
are named as ignored; assert/expect statements
refuse by name.

```rust
let bound = ThroughputBound::at_least_leaf(
    &ts, "svc", "grant", Some("pending"), 1, 2)?;
let report = prove_throughput(&ts, &bound)?;
assert!(report.proven(), "{}", report.summary());
let bounded = check_throughput_bmc(&ts, &bound, 8)?;
```

Boundaries, named: the event fires at most once
per cycle (a multi-beat transfer is separate events
or a wider window), `window` caps at 128, trivial
bounds refuse by name instead of proving vacuously,
spec-application / quantified / datatype event or
demand expressions refuse, and long-run
average-rate (liminf) statements are not this route
-- a window bound at the scale of interest is the
checkable form, fairness-shaped averages belong to
ranking/Buchi. Signoff adapters are
`add_throughput` / `add_throughput_bmc` (bounded
folds `Bounded`, vacuous folds `Unknown`).

## Information flow / noninterference (`crate::info_flow`)

Self-composition: two copies run in lockstep, public
inputs equal every cycle, secret inputs and secret
initial state may differ, and every named observable
must agree every cycle. `check_info_flow(ts, policy,
depth)` searches for a leak within the bound;
`prove_info_flow_step(ts, policy)` proves the unwinding
step (equal public state + public inputs => observables
agree and public next-state agrees), which composes to
all lengths. Timing leaks are in scope exactly when the
timing signal (valid/ready/grant) is named observable.
Classification is a census: every input/state variable
is secret or public (explicit public lists must
partition; omitted means complement), observables
resolve to one output/leaf/state (`output:`/`leaf:`/
`state:` qualify ambiguity), and declassification is
named data -- a difference is permitted only on cycles
where its condition holds in both copies. Assumptions
are named in the report, a vacuous assumption set
refuses by name, and a candidate invariant is
discharged init+step before use. Leaks are
replay-verified concretely on both copies (observable,
cycle, both input traces); `taint_report` adds the
one-tick syntactic potential-flow list, explicit vs
implicit through `ite` conditions -- the SMT verdict
decides, taint only points.

```rust
let policy = InfoFlowPolicy::new(
    vec!["key_in".into()], vec!["grant".into()])
    .with_secret_state(vec!["key_q".into()]);
let report = prove_info_flow_step(&ts, &policy)?;
assert!(report.proven(), "{}", report.summary());
```

Boundaries, named: cycle-level observables only (no
sub-cycle/combinational timing, power, or other side
channels); datatype state and spec-application /
quantified assumption expressions refuse by name;
bounded verdicts are within-depth, only the unwinding
step is all-lengths.

## Floating point (`crate::float`)

IEEE 754 arithmetic as a formal surface, via the SMT-LIB
floating-point theory (`QF_FP`, or `QF_BVFP` when bit
patterns cross over). The encoder is bitvector/Int -- an
FP unit carries operands as `Bits` -- so "this pattern is
the correctly rounded quotient" is stated here:
`FpExpr`/`FpPred` over arbitrary formats (`FpFormat::F16/
BF16/F32/F64`, or `FpFormat::new(eb, sb)`, significand
including the hidden bit), all five rounding modes
(`Rne/Rna/Rtp/Rtn/Rtz`), add/sub/mul/div/fma/sqrt/rem/
round-to-integral/min/max/abs/neg, format and BV
conversions both ways (`from_bits` reinterprets a pattern,
`to_sbv_eq`/`to_ubv_eq` observe an integer result),
IEEE comparisons, and classification
(`is_nan/is_infinite/is_zero/is_normal/is_subnormal/
is_negative/is_positive`). `prove_fp(assumptions, goal)`
discharges the negation pair-required under the usual
solver configuration, capability gate, and proof cache;
assumptions are named in the report. z3/cvc5/bitwuzla
probe FP-capable; yices has no FP theory and refuses by
name at the gate. Custom formats are engine-dependent:
cvc5 default mode supports only binary32/binary64 (its
experimental fp-exp mode is not enabled) and bitwuzla
supports binary16/32/64/128, so a binary16 proof counts
on the z3+bitwuzla pair -- any two engines, named in the
report -- while bfloat16 is z3-only among the supported
engines and pair-required honestly reports `Unknown`
rather than counting a single leg.

```rust
let x = FpExpr::var("x", FpFormat::F32);
let goal = FpPred::smt_eq(
    FpExpr::add(RoundingMode::Rne, x.clone(), FpExpr::var("y", FpFormat::F32)),
    FpExpr::add(RoundingMode::Rne, FpExpr::var("y", FpFormat::F32), x));
let report = prove_fp(&[], &goal)?;
assert!(report.proven(), "{}", report.summary());
```

Two equalities, kept distinct: `FpPred::eq` is IEEE
`fp.eq` (NaN unequal to everything, `+0 == -0`);
`FpPred::smt_eq` is SMT `=` (NaN equal to NaN,
`+0 != -0`) -- commutativity above needs the SMT form.

Bit-level contracts (payload, signaling/quiet, canonical
NaN) live in the `bits_*` layer: BV expressions over the
pattern a unit carries -- `bits_sign`/`bits_exponent`/
`bits_fraction`/`bits_payload` fields,
`bits_is_snan`/`bits_is_qnan`/`bits_is_canonical_nan`
classification (quiet bit = top fraction bit, fixed and
named), `bits_quiet_nan` (sNaN quieted, sign/payload
preserved), `bits_abs`/`bits_neg`/`bits_copysign`,
`bits_pack`/`bits_make_nan`, and `nan_result_bits` under
an `FpNanPolicy` (`Canonical`, `PropagateFirst`,
`PropagateSecond`). `FpPred::bv` embeds these predicates
in an FP query; `FpPred::has_bits(value, pattern)`
observes a value's pattern, spelled
`(= ((_ to_fp eb sb) pattern) value)` -- exact and unique
for non-NaN, set-valued for NaN, where every NaN pattern
qualifies. That is the strongest observation SMT-LIB
supports (one NaN value, no FP-to-bits operator;
`fp.to_ieee_bv` is a z3 extension), so a deterministic
payload contract on an arithmetic result is `has_bits`
plus a `bits_*` equality on the carried pattern, assumed
and named in the report -- never a theorem of the FP
theory. Claiming exact canonical bits for `0/0` is
refuted by a replay-verified counterexample in the test
suite, on purpose.

```rust
let f = FpFormat::F32;
let p = Expr::bv_var("p", 32);
let quieted = bits_quiet_nan(f, p.clone())?;
let goal = FpPred::implies(
    FpPred::bv(bits_is_snan(f, p.clone())?),
    FpPred::and(vec![
        FpPred::bv(bits_is_qnan(f, quieted.clone())?),
        FpPred::bv(Expr::eq(
            bits_payload(f, quieted)?,
            bits_payload(f, p)?,
        )),
    ]),
);
let report = prove_fp(&[], &goal)?;
assert!(report.proven(), "{}", report.summary());
```

Boundaries, named: `fp.to_sbv`/`fp.to_ubv` of
NaN/infinity/out-of-range is unspecified, so range
assumptions are the caller's to state. Counterexamples
carry bit-pattern assignments and replay concretely
(`report.replay`) whenever the predicates are in the
evaluator fragment: binary32/64 RNE arithmetic plus
format-generic classification, comparison, min/max, and
the whole `bits_*` layer over patterns. Other rounding
modes and formats are solver-only; the evaluator refuses
them by name rather than approximating.

## Arrays (`crate::array`)

Unbounded memory as a formal surface, via the SMT-LIB
array theory (`QF_ABV` / `QF_ALIA` / `QF_AX`, mixed
`QF_AUFBVLIA`, `ALL` when quantified). The encoder
unrolls fixed-size arrays per element -- exact at a known
capacity, silent about every other address -- so "this
memory, at every address" is stated here: `ArrExpr` /
`ArrPred` over scalar index/element sorts (Bool / Int /
bitvector; elements may be nested arrays for banked
memories), `select` / `store` / `constant`, extensional
array equality, and quantified predicates over indices.
`prove_arr(assumptions, goal)` discharges the negation
pair-required under the usual solver configuration,
capability gate (array theory probed per engine), and
proof cache; assumptions are named in the report.

```rust
let mem = ArrSort::new(ScalarSort::Bv(8), ScalarSort::Bv(8));
let a = ArrExpr::var("a", mem);
let i = ScalarExpr::var("i", ScalarSort::Bv(8));
let goal = ArrPred::eq(
    ScalarExpr::select(
        ArrExpr::store(a, i.clone(), ScalarExpr::bv(7, 8)), i),
    ScalarExpr::bv(7, 8));
let report = prove_arr(&[], &goal)?;
assert!(report.proven(), "{}", report.summary());
```

Boundaries, named: no `map`/`lambda` (engine extensions
differ) -- elementwise transforms are quantified select
equations; structural parameters (a family length that
unrolls slots) remain encoder config specialization,
proved per instantiation -- this surface quantifies over
addresses, not shapes. Concrete evaluation is exact over
a finite-map value (default plus stored entries) and is
the differential oracle on finite domains; quantified
predicates refuse in the evaluator rather than sampling.
Counterexample models carry scalar assignments only
(array values have no portable model spelling), so replay
is `None` when a predicate needs an array value.

## Contracts

On `#[callee]` methods (corpus form, stdlib):

```rust
#[total]
#[requires(queue_has_room(self.count, N as u32))]
#[ensures(ok && post(self.push_req.valid())
    && post(self.hist) == self.hist + 1)]
```

Fragment: literals, arg/`ret`/`ok`, `self.` leaves incl.
pending `valid()`/`consumed()`, batch `len()`, family
per-index, casts, `!`/`-`, `&&`/`||`, comparisons,
`+`/`-`/`*`, guarded division (named nonzero obligation,
never assumed), spec calls. `old`/`post` are schedule-point
snapshots; `ok` is derived readiness. Composition: callee
`I ∧ auto-invariant ∧ called ∧ R ⇒ E`; caller discharges
arg-only `R`, assumes arg/ret/ok projection of `E`, state
conjuncts are named residue. Non-vacuity: cover +
ensures-non-trivial + requires-violable legs.

Specs: `#[spec]` predicate/value helpers (closed specs emit
SMT `define-fun`, captured-leaf specs expand);
`#[spec(recursive)]` emits `define-fun-rec`, and a
mutually recursive group of closed recursive specs emits
one `define-funs-rec` (every cycle member must be marked
recursive; captured-leaf recursive specs and division
obligations inside a mutual group refuse; engines that
accept define-fun-rec but not the mutual form are
capability-probed and refuse by name);
bounded `forall(i, 0..N, pred)` unrolls (cap 1024);
unbounded `forall(i, u32, pred)` / `exists(i, u32, pred)`
lower to real SMT quantifiers (`ALL` logic,
capability-probed) and Lean ∀/∃ in VC generation.

Spec inductive datatypes: `#[spec(datatype)]` on a tuple/unit
enum declares an SMT-LIB inductive datatype
(`declare-datatypes`, `ALL` logic, capability-probed per
engine; the sort name carries a definition hash so
same-named enums of different shape never collide).
`Box<T>` fields are transparent. Spec parameters/returns
may be datatype-typed, recursive specs may recurse over
datatypes (`define-fun-rec`), constructor expressions
(`List::Cons(h, Box::new(t))`), datatype equality, flat
constructor `match` (binder/wildcard fields, guards;
non-exhaustive, duplicate, and nested patterns refuse by
name), and unbounded quantification over a datatype
binder (`forall(xs, List, pred)`) are supported in
contracts. Selectors are total; match arms are
tester-guarded, so selector values outside their
constructor are never observed. Combinator form:
`DataTypeDef::construct/is_ctor/select` (sort-checked,
named refusals) plus `SpecPredicate::with_datatypes` /
`Contract::with_datatypes`; a query-level
`declare-datatypes` group may declare mutually recursive
datatypes (source enums declare in order: a field type
must be the enum itself or an earlier datatype). Lean
route: VC generation emits a Lean `inductive` with total
selector definitions ahead of the statement
(`vcgen::datatype_to_lean`, `VcConfig::datatype`;
`generate_vc` merges the contract's datatypes).
Boundaries: datatypes live in specs/contracts only —
transition state, property leaves/arithmetic, native SVA,
monitor, CRG, coverage bins, and counterexample FST
refuse datatype sorts by name; generic enums and
named-field variants refuse by name. A single SMT query
does not do induction: quantified recursive equations
unfold one step.

Datatype induction (SMT): `prove_forall_by_induction`
proves a universally quantified theorem by structural
induction on a named datatype binder — one obligation
per constructor, induction hypotheses for recursive
fields, each case discharged pair-required with the
recursive spec definitions unfolding one constructor
step. This proves theorems a single query leaves
Unknown, e.g. the append/length homomorphism
`forall(xs, List, forall(ys, List, len(append(xs, ys)) == len(xs) + len(ys)))`
inducting on `xs` (compile-verified guide example).
`prove_by_induction` takes the motive directly (put the
parameter quantifier inside the motive when the step
needs the hypothesis at other parameter values);
`prove_by_mutual_induction` takes one motive per sort
of a mutual group. Named parameter assumptions are
satisfiability-checked first (contradictory assumptions
report vacuous, never proven); a refuted case names the
constructor. Nested recursion through another datatype
(`Rose = Node(List<Rose>)`, monomorphic
`ListRose = Nil | Cons(Rose, ListRose)`) synthesizes a
lifted motive for each container sort reachable from a
motive sort that contains motive-sort elements: a
recursive definition conjoining, per constructor case,
the motive of every element field and the motive at
every embedding of the container value into a
motive-sort value (other embedding fields universally
quantified) — for `ListRose`, `Q(Nil) = P(Node(Nil))`
and `Q(Cons(r, xs)) = P(r) && Q(xs) && P(Node(Cons(r,
xs)))`. The lifted motives join the mutual induction
(the report names them in `nested`), so the `Node` case
assumes `Q(xs)` and the `Cons` case proves
`Q(Cons(r, xs))` from `P(r)` and `Q(xs)`
(compile-verified guide example).
`nested_induction_definitions` exposes the lifted
definitions for manual discharge of
`induction_obligations`. Boundaries: a container sort
with a user motive uses that motive instead (supply one
when a summary property, not the lifted form, is what
the step needs); a container sort containing no
motive-sort elements and an uninhabited container sort
contribute no lifted motive; an uninhabited motive
datatype (no base constructor), a motive-parameter sort
conflict, and an embedding-context explosion refuse by
name; the Lean route remains for proof-term theorems.

Dependent (refinement) types: `#[spec(invariant = "..")]`
on a one-field tuple struct declares a type whose values
carry an invariant — `Queue<const N: u32>(pub List)` with
invariant `"len(self) == N && N <= 1024"`, or a non-indexed
`NonEmpty(pub List)` with `"len(self) > 0"`. Spec
parameters/returns spell `Queue<n>`, `Queue<{n + 1}>`,
`Queue<3>`, `NonEmpty`; the base value is the
representation, so bodies use the parameter directly and
return a base value. The invariant is over `self` and the
index binder and may call `#[spec]` helpers / datatype
constructors; it must not capture call-site leaves. A base
value entering a refined parameter raises the invariant
as a proof obligation on the guard-obligation channel
(discharged in ensures, a caller obligation from
requires), unless it was produced by a spec returning
exactly that type and index (constant index arithmetic is
folded for the comparison) or the invariant is already
assumed from an enclosing refined parameter. Inside a
spec body the parameter invariants are assumed and encoded
`ite(invariants, body, default)`: an ill-typed argument
has no specified result, which is what forces the
call-site obligation. A refined return raises the
quantified well-typedness obligation `forall params,
param invariants => invariant(result)` at the spelled
index. Illegal states are therefore unrepresentable in a
discharged contract: `pop(n, q: Queue<{n + 1}>) -> Queue<n>`
cannot be called on an empty queue (the obligation
`len(Nil) == 1` is UNSAT), and `head(q: NonEmpty)` cannot
be called on `Nil`. Index arithmetic is bitvector
arithmetic and wraps, so an indexed invariant should
bound its index (as `N <= 1024` above, with the index
argument itself a refined `Small` type) or the successor
obligation is false at the wrap point. Combinator form:
`InvariantType::new(name, base, index, invariant)` +
`obligation(value, index)` (sort/free-variable checked).
Lean route: `vcgen::refined_to_lean` emits the subtype
`def Queue (N : BitVec 32) := { self : List__.. // .. }`,
whose values carry the invariant proof. Boundaries:
dependent types live in specs/contracts only — property
predicates refuse refined specs by name (no obligation
channel there), recursive specs refuse refined
parameters/returns (no obligation at a recursive call),
captured-leaf specs refuse refined returns, generic
(type-parameter) and named-field dependent types refuse
by name, and there is no dependent quantification binder
(`forall` over the base type plus the invariant predicate
spells it). This is a refinement/indexed surface over the
existing sorts, not a dependent type theory: indices are
integer expressions over spec parameters, and proof terms
are the discharged obligations (SMT) / subtype proofs
(Lean), not terms in the spec language.

Ghost state: `#[ghost(default = 0)]` field, updates only via
`ghost!(self.hist = ...)`; excluded from SV/FST/KDB
(byte-identical asserted); model read/write outside
`ghost!` errors by name.

Totality: `#[never_panics]` fault-freedom under
requires+invariant; `#[total]` adds bounded-loop census
(data-dependent loops refuse); `#[total(variant = expr)]`
adds decrease + bounded-below obligation pair-required —
loop-bound must still discharge, a variant never licenses
silent truncation.

Loop invariants: `loop_invariant!(pred);` as a leading
statement of a `while`/`loop`/range-`for` body (iterator-`for` refuses by name) (formal-only,
expands to nothing in simulator/SV) emits entry +
preservation obligations, class `loop-invariant`,
discharged pair-required as their own contract leg;
`proven()` requires them, census records the invariant.
Non-leading, outside-loop, and non-bool forms refuse by
name. Assumption cut: entry+preservation legs discharge
first, pair-required; only then are the per-iteration
head facts (`iter_cond => pred`) asserted as assumptions
in the ensures / div-guard / never-panics / variant legs
(summary names `loop-invariant-cut`). An unproven
invariant assumes nothing. The transition encoding and
`ts.obligations` stay uncut, so C1/C3 discharge is
unchanged; loop-bound still must discharge. Ensures /
div-guard cuts additionally require no caller sites, so a
cut proved using a site contract never imports that
dependency into the ensures leg.
`#[axiom]` is opt-in, listed
unconditionally, never counts proven; corpus use is none,
scan-asserted.

## Lean route

`lean_spec("RatchetFormalLean.BypassQueue.QueueInvariant", 4, post_state)`
in requires/ensures references a named Lean spec
(`pre_state`/`post_state` snapshot leaves, predicate position
only; `sva!` refuses it by name). Identity is
`<qualified>@<body-hash>`; hash mutation invalidates by name.
VC form: `I(pre) ∧ R ∧ called ∧ step = post ⇒ E`. SMT form
is generated from the same Lean definition where in
fragment, else SMT refuses by name while Lean discharges.
Corpus: 60/60 gated, hypothesis-free schedule invariance,
scanner/census/type-resolution/body-renaming re-derived in
Lean exact by `decide` (remaining inputs named in
FORMAL_TIER3_ELAB.md).

## Constrained random + coverage

```rust
let mut r = Randomizer::new(99);
r.add_var(RandVar::bv_range("x", 8, 0, 7).randc());
let v = r.randomize().expect("randc");
```

rand/randc (permutation cycling, oversized domain refused),
soft constraints, solve-before, dist; transaction mode for
temporal assumes (per-cycle temporal assume refuses by
name). Coverage:

```rust
let mut g = Covergroup::new("bypass_cg");
g.add_point(Coverpoint::new("count_cp", "count")
    .bins_split("cnt", 0, 4, 5)
    .illegal_bin(Bin::range("overflow", 5, 255)))?;
g.add_cross(Cross::new("enq_x_count", &["enq_cp", "count_cp"]))?;
```

Illegal bins are checked before ignore bins; overlapping
regular bins and duplicate labels/values refuse by name.
Cover-directed campaigns close bins by construction.

Temporal coverpoints add sequence bins — bounded SVA
sequences attempted every sampled cycle, counted once
per attempt at the deciding (first-match) cycle:

```rust
let mut g = Covergroup::new("handshake_cg");
g.add_point(Coverpoint::new("state_cp", "state")
    .bin(Bin::value("idle", 0))
    .bin(Bin::value("busy", 1)))?;
g.add_temporal_point(TemporalCoverpoint::new("handshake_tp")
    .bin(SequenceBin::latency("grant_1", "req", "grant", 1, 1))
    .bin(SequenceBin::latency("grant_2_3", "req", "grant", 2, 3))
    .bin(SequenceBin::transition("state_walk", "state", &[0, 1]))
    .illegal_bin(SequenceBin::transition("state_skip", "state", &[1, 0, 1])))?;
g.add_temporal_cross(TemporalCross::new(
    "grant_x_state", "handshake_tp", "state_cp"))?;
g.sample_trace(&rows)?;
g.begin_run(); // next independent trace: no attempt spans
```

`SequenceBin::transition` is the SV transition bin
(`0 => 1 => 2`, optionally with a delay range between
values), `latency` is `start ##[lo:hi] end`, and
`SequenceBin::new(name, description, prop)` takes any
bounded sequence `Prop` (e.g. from `sva!` `cover
sequence`); the description spells the sequence and is
its merge identity. Property forms (implication,
disable iff, strong/weak), liveness/unbounded sequences,
empty-match sequences, and windows over 128 cycles
refuse by name. Several sequence bins may hit on one
cycle; an illegal sequence hit is a named failure and
takes precedence over regular hits deciding that cycle;
ignore sequence bins are outside the goal and never
counted. A temporal cross combination
`[sequence_bin, value_bin]` hits when the sequence
matches and the value coverpoint classified into
`value_bin` on the attempt-start cycle. Sampling is
streaming (`sample` per cycle retains bounded history
and in-flight attempts); `begin_run()` drops history
between independent traces, and disabling collection
breaks continuity so no sequence spans the gap.
Temporal bins join report totals/weights, the
`ratchet.coverage/1` JSON (`temporal_coverpoints` /
`temporal_crosses`, additive; older exports without
them merge only with temporal-free runs), UCIS export
(sequence definition in `userAttr`), run merge, and
coverage closure (bounded discharge first: reachable
with a replay-verified witness; otherwise unbounded
temporal unreachability by invariant + window — a
discharged candidate invariant, named or
Houdini-synthesized over boundary state, plus one
window unroll from any invariant state showing no
attempt hit, covering all lengths; a bounded UNSAT
whose invariant routes fail stays
unreachable-within-bound and never closes).
Cover-directed campaigns plan multi-cycle stimulus
toward uncovered temporal bins/crosses: bounded-unroll
planning from the current state
(`plan_temporal_target`, replay-verified plan;
`run_cover_directed_with_horizon` sets the horizon,
default 16), executing the plan and sampling every
cycle; no plan within the horizon falls back to a
plain cycle and retries. Soft constraints/dist shape
proposals and do not bind plans; hard constraints,
legality, and assume properties bind every planned
tick. `uncovered_temporal_targets()` exposes the
targets (temporal-cross value bin in `value`).

Collection is a runtime option, on by default
(`g.set_enabled(false)` / `Covergroup::new(..).with_enabled(false)`,
`g.enabled()` reads it). While off, `sample`/`sample_trace`
return immediately — no leaf lookup, classify, counts, or
illegal-bin check — and `run_cover_directed` degrades to a
plain campaign for the same cycles (no targeting). Toggling
never clears counts already collected; re-enabling resumes
from them. Rows seen while off are never retro-counted.

`g.report()` carries per-bin hit counts (`point_details`:
every bin incl. zero-count, ignore/illegal bins;
`cross_details`: every regular combination with its count)
next to the hit/total summary. Every level — group,
coverpoint, bin, cross, combination — carries its full
hierarchical `path` (e.g. `["cg","x_cp","lo"]`,
combinations `["cg","x_x_y","lo","off"]`) and a stable
`id`: percent-encoded path components joined by `/`
(`cg/x_cp/lo`; a `/` or space inside a name encodes, so ids
never alias a different path, and the same definition
yields the same ids every run). `g.export_json()` /
`report.to_json()` serialize schema `ratchet.coverage/1`
(id/path/name, enabled, samples, illegal_hits,
totals/percents, per-bin and per-combination counts; bin
lo/hi as decimal strings so u128 bounds stay exact), and
`g.export_json_to(path)` writes it to a file.

`g.export_ucis_xml()` / `report.to_ucis_xml()` emit the
same report as UCIS 1.0 XML interchange (Accellera Unified
Coverage Interoperability Standard), functional-coverage
subset: namespace-qualified root (`xmlns="UCIS"`, with the
schema-required `writtenTime`), one `sourceFiles` element
per source file and one `historyNodes` element (the schema
types are the singular records, repeated — no wrappers),
one `instanceCoverages` (with its required `id`) /
`covergroupCoverage` with a single `cgInstance` (type data,
`per_instance="false"` for a type report; an instance
report names its design instance in `instanceCoverages`
with `per_instance="true"`, below; a group with no
coverpoints emits no `cgInstance`, whose schema type
requires one),
coverpoints (regular, then temporal — the schema orders
every coverpoint before every cross) with every bin
(`alias` is the bin name — the schema allows no `name`/`key`
on a bin — `type="bins"`/`"ignore"`/`"illegal"`, exact
decimal `range from/to`, `contents coverageCount` incl.
zeros, `auto_bin_max="0"` so consumers do not auto-bin; the
sampled leaf rides `exprString`), crosses with `crossExpr`
per point and one `crossBin` per regular combination (bin
indices into each point's regular bins) plus ignore/illegal
combinations (indices -1, count 0), and weights as
`options weight`. Ratchet-only data with no UCIS home
(stable hierarchical id, enabled, samples, illegal_hits)
rides `userAttr`; `g.export_ucis_xml_to(path)` writes it
to a file.

Both UCIS exports validate against the UCIS 1.0 schema.
Accellera prints the schema in section 9.14 of the
standard but publishes no schema file; the vendored
`crates/ratchet-formal/src/ucis-1.0.xsd` (Apache-2.0,
notices in its header) is the machine-readable copy of
that schema, and `validate_ucis_xml(&xml)` parses it and
validates a document against it — namespace, required
attributes, content-model order/occurrence, and simple
types (including the `userAttr` type enumeration and
`xs:dateTime`) — refusing violations by name. It
implements the XSD subset the UCIS schema uses, not
general XSD. Code-coverage sections are emitted
separately by the code-coverage collector below.

Multiple runs of the same covergroup consolidate into one
full test-run report: samples/illegal_hits and every
per-bin/per-combination count sum, hit/total/percents
recompute from counts, `enabled` is true when any run had
collection on. Definition mismatch (group id, leaf,
weight, bin/combo sets or bounds), wrong schema, or
malformed JSON refuses by name — never a partial merge.
In-process: `merge_coverage_json(&[&run_a, &run_b])` (or
`merge_reports` over `CoverReport`s;
`merge_coverage_ucis_xml` for the consolidated UCIS
XML). As a separate provided tool:

```sh
ratchet-coverage-merge -o merged.json run-a.json run-b.json
ratchet-coverage-merge run-a.json run-b.json > merged.json
cat run-a.json | ratchet-coverage-merge - run-b.json
ratchet-coverage-merge --format ucis -o merged.xml run-a.json run-b.json
```

(`cargo run -p ratchet-formal --bin ratchet-coverage-merge
-- ...` from a checkout; `-` reads stdin, no `-o` writes
stdout, `--format json|ucis` selects the consolidated
output format (default JSON; inputs stay JSON of the one
schema they carry), refusals exit 2 with the
named reason on stderr.)

Per-instance covergroups instantiate one definition per
design instance, each with its own counts, temporal
history, runtime enable, weight, and goal (SV
`option.per_instance` / `type_option.merge_instances` /
instance `option.weight` / `option.goal`):

```rust
let mut c = PerInstanceCovergroups::new(
    template.with_per_instance(true).with_merge_instances(true))?;
c.add_instance("top.u0")?;
c.add_instance_with("top.u1", 2, 90)?; // weight 2, goal 90
c.sample_prefixed(&hierarchy_row)?; // top.u0.count, top.u1.count, ...
let report = c.report();
report.get_coverage();              // merged type percent
report.get_inst_coverage("top.u0"); // instance percent
let json = c.export_json();         // ratchet.coverage-instances/1
let ucis = c.export_ucis_xml();     // one instanceCoverages per instance
```

`sample(instance, local_row)` / `sample_trace` sample one
instance from its local leaves; `sample_prefixed` samples
every instance from one hierarchy row whose leaves are
prefixed by instance path, so temporal attempts never
span instances and an illegal hit names its instance.
Instance report paths/ids carry the instance first
(`["top.u0","fifo_cg","count_cp","lo"]`,
`top.u0/fifo_cg/count_cp/lo`), never aliasing type ids.
`per_instance=false` exposes only the merged type report
(instance coverage reads as the type); `merge_instances=
false` keeps no merged counts and type coverage is the
instance-weighted average of instance coverages; both
false, duplicate/empty instances, zero weight, and goal
outside 1..=100 refuse by name. The merged type report is
exactly the counts of one type collector over all
instance rows. JSON schema `ratchet.coverage-instances/1`
carries the per-instance `ratchet.coverage/1` reports plus
the merged report (or null); run consolidation
(`merge_per_instance_coverage_json` /
`merge_per_instance_reports`, and the merge tool above,
which dispatches on the input schema) unions instances by
path — an instance in several runs sums, a new instance
joins — and refuses a tampered merged section whose
counts do not equal the instance merge. UCIS emits one
`instanceCoverages` per design instance with its
`cgInstance` options spelled. Signoff
`add_per_instance_coverage` is Proven only when every
reported instance meets its own goal and the merged type
meets the type goal: merged-full with a partial instance
is Failed, never hidden by the merge. Closure and
directed targets run per instance (`c.instance(path)`,
leg ids/labels instance-prefixed;
`uncovered_targets_prefixed` / `validate_prefixed` spell
hierarchy leaves).

```rust
g.set_enabled(false);          // collection off
g.sample(&row)?;               // no-op: nothing counted
g.set_enabled(true);           // resume, counts preserved
let json = g.export_json();    // ratchet.coverage/1
g.export_json_to("coverage.json")?;
let ucis = g.export_ucis_xml(); // UCIS 1.0 XML interchange
ratchet_formal::validate_ucis_xml(&ucis)?; // vendored schema
g.export_ucis_xml_to("coverage.xml")?;
```

Coverage closure proof classifies every regular bin/cross
combination and every illegal bin/combination against a
transition system, for the bins cover-directed generation
cannot close by construction:

```rust
let report = check_coverage_closure(&ts, &g, 8)?;
println!("{}", report.summary());
assert!(report.closable()); // reachable legs still to sample
assert!(!report.closed());
```

Each leg is `Hit` (already sampled), `Reachable` (unhit,
legal witness trace within the depth, pair-required SAT
with the witness replayed concretely; `witness.rows` feeds
`sample_trace` to actually close it), `ProvenUnreachable`
(no legal trace at any length, discharged by a one-tick /
user-invariant / auto-invariant / direct-induction proof
or by IC3/PDR for state-only targets; temporal legs by
the invariant+window route above, route names
`temporal-*`),
`UnreachableWithinBound` (no witness within the depth and
no unbounded proof -- explicitly not closure), `Unknown`,
or `Refused` by name (datatype leaf, out-of-domain bin,
unsupported leaf expression). `report.closed()` requires
every regular leg hit or proven unreachable and every
illegal leg proven unreachable, with no illegal hit ever
sampled; reachable-but-unhit is `closable()`, not closed,
and a reachable illegal leg is never closable. Ignore
bins/combinations are outside the goal and counted as
excluded, never discharged.

Target expressions spell sampling classification exactly,
including precedence: a regular bin counts only when no
illegal bin (checked first) and no ignore bin (checked
second) of the same coverpoint contains the value, and a
cross combination only when every point classifies into
its bin. `check_coverage_closure_with` takes
`ClosureOptions`: depth (1..=128), one-tick assumptions
asserted every tick on top of legality constraints (the
verdict is modulo exactly those plus `ts.assumptions`; an
assumption set with no legal trace of the depth refuses
by name -- vacuous assumptions never close coverage), a
candidate invariant (discharged, never assumed;
auto-invariant likewise, rejected with a note when it
does not discharge), `synthesize_temporal_invariant`
(Houdini candidate synthesis for temporal legs, on by
default), IC3 caps/predicates, and the solver
configuration governing every leg.

Code coverage (`crate::code_coverage`) is the structural
complement of covergroups: the census is derived from the
transition system itself, never hand-listed. Statement =
one point per SSA step / next-state / output assignment;
branch = both arms of every
`ite` in a design expression, counted only when reached
(an `ite` in an untaken arm is not reached that tick);
path = one point per syntactic control-flow path through
each branching site (step / next-state / output
assignment), a path being the ordered `ite` arm
decisions one evaluation reaches, spelled
`root=then,root.2=else` over the branch node paths --
independent `ite`s in one expression multiply into
combination paths branch coverage cannot distinguish,
while straight-line sites get no path points (their
statement point is the single path). The path census is
syntactic: decision combinations no evaluation can take
census and stay uncovered, so uncovered means
unobserved, never proven unreachable.
`report.uncovered_paths()` and
`report.path_points(site)` name them. Census caps:
`path_max_per_site` (default 256) and `path_max_total`
(default 32768) in `CodeCoverageOptions`; a site over
either cap is excluded by name in `excluded`, never
partially censused, and `path_coverage: false` turns
the category off. Whole-tick paths (product over sites)
and multi-tick paths are not this category;
condition = true/false outcome of every `and`/`or`/
`implies` operand under the same reachability rule;
mcdc = unique-cause MC/DC independence of every such
operand (hit when two sampled evaluations of the same
decision differ only in that operand and the outcome
flips; the count is distinct independence pattern pairs
observed, `mcdc_witnesses()` names the first pair per
point, and reports carry the pattern sets so merging
runs recomputes pairs over the union exactly);
mcdc-masking = masking MC/DC independence of every
atomic condition occurrence in a maximal boolean
decision tree (hit when two sampled evaluations differ
in that condition and in outcome and the condition is
decisive in both -- flipping only it flips the outcome
each time -- so other conditions may differ where
masked, which covers coupled conditions such as
`x > 0` and `x <= 0` in one decision that unique-cause
cannot; count, `mcdc_masking_witnesses()`, pattern
carriage with the decision-tree structure, and merge
recomputation mirror mcdc); toggle = per-bit
0->1 / 1->0 of state/input/output signals between
consecutive sampled ticks; FSM = visited values and taken
transitions of Bool / narrow-bitvector state
(`fsm_max_width`, default 4, explicit `fsm_vars`
selection refuses Int/datatype/too-wide by name);
assertion = pass/fail of every encoder obligation class
per tick (SVA attempt coverage is the vacuity checker).
Int/datatype signals have no finite toggle/FSM census and
are listed in `excluded` with reasons, never silently
dropped. Spec-application, datatype, and quantified
design expressions refuse by name at census time.

```rust
let mut cc = CodeCoverage::new(ts)?;
cc.sample_trace(&input_rows)?;
let report = cc.report();
report.category(CodeCoverageKind::Branch); // (hit, total)
report.category(CodeCoverageKind::Path);   // (hit, total)
report.uncovered();                        // never-hit points
report.uncovered_paths();                  // never-hit paths
let json = report.to_json();               // ratchet.code-coverage/1
let ucis = report.to_ucis_xml();           // UCIS code-coverage sections
```

Source-span attribution: the encoder records, per SSA
assignment, the statement/expression it was lowered from
(`Encoded::source_map`, parallel to `ts.step` /
`ts.next_state` / `ts.outputs`; synthetic encoder
assignments outside any source statement carry no span,
never a fabricated line). Build the collector with
`CodeCoverage::from_encoded(&enc)` (or `with_source_map`)
and statement/branch/path/condition points carry `span`
(source index into `EncodeConfig::source_names`, 1-based
lines); `report.source_lines()` rolls statement points up
per source line and `report.uncovered_lines()` lists the
never-hit lines. JSON points carry `span` plus a `lines`
rollup; UCIS `sourceFiles` names the labeled sources and
spanned bins carry a `ratchet_span` userAttr. A collector
built without a map (hand-built transition system) lists
the missing source-line mapping in `excluded`, and a
drifted map (span vectors not parallel to the transition
system) refuses by name at census time. Toggle/FSM/
assertion points are signal-level and carry no span.

```rust
let mut cc = CodeCoverage::from_encoded(&enc)?;
cc.sample_trace(&input_rows)?;
let report = cc.report();
report.source_lines();      // per-line hit/total rollup
report.uncovered_lines();   // lines never sampled
```

Collection is a runtime option like covergroups (default
on; off counts nothing and clears toggle continuity so a
gap never fabricates a transition; `begin_run` resets
continuity between runs). `sample_tick(state, inputs)`
returns next state/outputs exactly as `eval_tick`;
missing or out-of-range values refuse by name. Runs over
the identical census consolidate with
`merge_code_coverage_reports` (mismatch refuses by name).
UCIS export emits the schema sections in schema order:
`toggleCoverage` (one `toggleObject` per signal,
`toggleBit` per bit, `toggle` per direction),
`blockCoverage` (`statement` per statement point),
`conditionCoverage` (`expr` per condition / MC/DC
independence point, distinguished by `ratchet_id`),
`branchCoverage` (one `statement` per `ite` site,
`branch` per arm; path points ride a second
`branchCoverage` section with `statementType="path"`,
one `statement` per site and one `branch` per path,
because the UCIS 1.0 schema has no path-coverage
section -- `ratchet_id` keeps the stable point id),
`fsmCoverage` (one `fsm` per
variable, `state` / `stateTransition`), and
`assertionCoverage` (one `assertion` per obligation
class with `passBin`/`failBin`), every point count
including zeros; spanned points put file/line in the
schema `id` element. It validates against the vendored
schema exactly like the functional export.

## Register-mapped two-design equivalence (SV<->SV)

C3 refinement proves generated SV against the formal
reference of the same Ratchet source. To prove a ported
design equivalent to its original -- internal registers,
not just IO ports -- `ratchet_formal::reg_equiv` takes
both SV designs plus a correspondence map: register
pairs (whole registers, bit slices, or constants) keyed
by origin name, optional equality condition (payload
only while valid), shared inputs with per-design
connection expressions, output pairs, and ledgered
exclusions for unmapped state (dead unselected bits,
debug counters) with reasons.

Both netlists are censused over the whole hierarchy:
elaboration from the top module follows instantiations
of modules defined in the same SV text, and every
register (statement-start nonblocking target, declared
width) is keyed by its instance path
(`u_child.u_leaf.count_q`; top-module registers are
unqualified). Map expressions spell that path, with an
optional bit slice. Every register bit must be mapped
or ledgered, or emission refuses by name -- unmapped
state is the soundness hole, never silent. Registers
are observed through observation ports injected into
the miter copies and threaded through every
instantiation; the emitted miter uses no hierarchical
references (the yosys AST frontend implicitly declares
those as undef wires).

Proof is simultaneous induction per register slice:
assume every non-asserted pair equal at past cycles
(prove mode) plus aligned reset and equal inputs, assert
the slice pair; BMC base per slice assumes nothing and
establishes the pair from reset. `check_slice_coverage`
gates that every pair plus `io` is asserted in some
slice. Discharge per slice is sby prove + BMC via
`refine::sby_config`, pair-required any two independent
engines, with a mutant FAIL control per design pair.
Spike pair: CounterCL vs the original cc_counter-form
SV (accumulator split into `q`/`ext` slices, pending
slot conditional, sticky bit ledgered), all slices
proven z3+cvc5 in `tests/reg_equiv.rs`.

Applied to the ported stdlib pairs in
`tests/reg_equiv_stdlib.rs`: nine more pairs proven
every slice plus `io` z3+cvc5 with a mutant-original
FAIL control each -- DeltaCounterCL (cc_delta_counter
form), WrapCounterCL (Chisel Counter form),
SpillRegisterCL, StreamRegisterCL,
FallThroughRegisterCL, PipeValidCL, PipeReadyCL,
DelayCL (elastic original forms under the ready/valid
interface mapping, data masked while invalid), and
PrimLfsrCL (prim_lfsr Galois form). Originals are
hand-authored original-form SV from the documented
upstream semantics in the stdlib headers; upstream RTL
is not vendored, so each theorem is ported SV ==
original-form SV under the stated mapping, exactly as
written. The same file censuses all 60 corpus entries
in a ledger: 9 proven there, 2 proven earlier
(CounterCL, BufferValidReadyCL), 49 ledgered with
reasons (authored designs with no ported original,
ported designs with no original-form SV authored yet,
and the P-class arbiters, whose pending request slots
persist ungranted and have no original register
counterpart under free inputs). The ledger test fails
if a corpus entry is added without a ledger row.

```rust
let map = RegEquivMap {
    inputs: vec![("en".into(), 1), ("d".into(), 8)],
    registers: vec![
        RegPair::new("q", "count_q[7:0]", "q_q", 8),
        RegPair::new("ext", "count_q[8]", "ext_q", 1),
    ],
    exclude_b: vec![("sticky_q".into(), "dead unselected bit".into())],
    ..Default::default()
};
let miter = emit_reg_equiv_miter(&orig, &ported, &map, Some("q"))?;
check_slice_coverage(&map, &["q", "ext", "io"])?;
```

The map need not be hand-maintained. The SV translator
auto-annotates: `RegManifest::from_emitted` turns the
emitter leaf-binding table into a sidecar manifest
(schema `ratchet.reg-manifest/1` JSON) keyed by origin
leaf, with the equality condition derived from the leaf
class (slot payload only while valid, batch entry only
below `len`, Poison payload only while init). The
original design carries a hand-authored manifest with
the same origins (sized constants where it has no
counterpart register, `excluded_origins` with reasons
where the port has dead state). `map_from_manifests`
pairs origins into the correspondence map; unmatched
origins, width mismatches, plain-uninit pairing, and
condition typos refuse by name. `check_census` is the
drift gate: manifest against SV, every register bit
annotated or ledgered and every annotation present at
its declared width, so a renamed/added/removed/resized
register or a stale manifest fails loudly instead of
silently weakening the theorem. The gate runs over all 60 stdlib corpus designs in
`tests/reg_manifest.rs`.

Hierarchy designs annotate whole:
`RegManifest::from_emitted_design` keys origins by
instance-path leaf (`pipe_valid.out.valid`; the top
component's own leaves are unprefixed), qualifies each
register expression with the SV instance path
(`pipe_valid.out_payload_q`, top core `core.<reg>`),
and records every instance, so the drift gate also
catches renamed/removed instances and module swaps.
The JSON schema is `ratchet.reg-manifest/2` when
instances are recorded (`/1` stays the flat form). The
original side carries the same origins with its own
instance paths. Proven pair: `BufferValidReadyCL` vs a
hand-written two-stage original hierarchy, all slices
plus `io` z3+cvc5, mutant FAIL; a nested/repeated
instance pair against a flat design is proven in the
same test file. Externalized instances and
`expose_versions` emissions refuse by name.

```rust
let ported_manifest = RegManifest::from_emitted(&emitted);
ported_manifest.check_census(&emitted.sv)?;
let json = ported_manifest.to_json(); // ratchet.reg-manifest/1
let original_manifest = RegManifest::from_json(&original_json)?;
original_manifest.check_census(&original_sv)?;
let map = map_from_manifests(&original_manifest, &ported_manifest, template)?;
// Hierarchy form (schema /2):
let design_manifest = RegManifest::from_emitted_design(&emitted_design)?;
design_manifest.check_census(&emitted_design.sv)?;
let design_json = design_manifest.to_json(); // ratchet.reg-manifest/2
```

Hard cases are map data. Split/merged state spells
concatenations on either side (`{hi_q, lo_q}` against a
whole register, either direction, many-to-many;
replication of constants included; bits may re-observe
across pairs, census coverage is at-least-once).
Encoding relations replace equality with a template
over `$a`/`$b` at independent widths (one-hot vs
binary, Gray vs binary); the relation as written is
the clause, so it must pin the encoding. Retiming
phase offsets lag a pair (and the `io` slice via
`io_phase`) by bounded whole clock cycles, positive
meaning b holds a's value from that many cycles ago;
the clause guards until enough post-reset cycles have
elapsed and spells the delayed side with `$past` in
the clocked block. Memories (unpacked arrays written
by statement-start nonblocking assignment) census at
total packed width, highest index in the high bits,
and observe flattened, so one memory pairs against
banked memories or packed registers by concatenation;
a memory with no censused write, a multi-dimensional
array, or an array initializer refuses by name.
Unreset state pairs only with `init_assumed`: initial
equality is then an explicit hypothesis, assumed in
the BMC base too and named in the miter notes.
Relation, phase, and `init_assumed` are hand-map
fields; manifest annotations may be concatenations
or whole memories. All four hard cases prove per
slice z3+cvc5 with mutant controls in
`tests/reg_equiv_hard.rs`.

```rust
RegPair::new("acc", "acc_q", "{hi_q, lo_q}", 9)       // split/merged
RegPair::new("state", "bin_q", "onehot_q", 2)
    .relation(4, "$b == (4'b0001 << $a)")             // encoding
RegPair::new("q", "q_q", "q_q", 8).phase(1)           // b lags a 1 cycle
RegPair::new("mem", "mem", "{bank1, bank0}", 16)
    .init_assumed()                                   // unreset memory
// map.io_phase = 1;                                  // io slice lags too
```

Boundaries: cycle-level under aligned edge reset and
equal inputs; multi-clock and mid-cycle/async behavior
are outside, phase offsets are whole cycles under the
shared clock. Census recognizes statement-start
nonblocking targets and instantiations of modules
defined in the same SV text; generate-region
instantiations, instance arrays, recursive
instantiation, blackbox modules, bind statements, and
non-ANSI port headers refuse by name rather than
passing silently. Hard-case expressions compose with
hierarchy: concatenation components and memories may
spell qualified instance paths.

## Counterexample waveforms (FST)

A SAT verdict's solver model replays concretely into an FST
waveform for WHAT/GTKWave instead of raw assignments:

```rust
let (path, trace) = ts.write_counterexample_fst_in_dir(
    "cex_out", "counter.inc", &model, depth, Some(&bad))?;
assert_eq!(trace.violation_cycle, Some(3));
// path == cex_out/counter_counter_inc_count_limit_cycle3.fst
```

Replay starts from the model's cycle-0 boundary state when
present (induction-step models), else the encoded init (BMC
models), and drives witness inputs through the transition
system, so state/inputs/outputs/leaves are the values the
system itself computes. Signals sit under the component
scope in `state`/`inputs`/`outputs`/`leaves`/`obligations`
subscopes, with `clk` toggling at half-cycle times (1 ns
timescale, posedge at odd times, same convention as the
simulator trace), a `violation` marker asserted for the
whole first violating cycle (the given `bad`, or the first
obligation class to fire when `bad` is `None`),
per-obligation-class flags, and a `legal` flag for stimulus
legality. The final row is the boundary state after the
last tick with inputs/outputs held.

The caller chooses only the directory (created if
missing); the file is auto-named
`<component>_<contract>_<class>_cycle<cycle>.fst`, where
class is the obligation class(es) violated at the first
violating cycle and every segment is sanitized to
`[A-Za-z0-9_]`. An existing file is never overwritten —
collisions take `_2`, `_3`, ... suffixes. For several
failing contracts at once,
`write_counterexamples_fst_in_dir(dir, &[CexFstQuery { .. }, ..])`
writes one auto-named file per query, in order, with the
same collision rule inside the batch.
`write_counterexample_fst(model, depth, bad, path)` remains
for an exact caller-chosen file name.
`counterexample_replay_mismatches` checks every assignment
the solver actually made against the replay; a mismatch
means the model is not a trace of this system (wrong depth
or stale encoding) and the waveform would mislead.

Solver witnesses are rarely minimal: idle cycles, junk
inputs, and cycles after the violation ride along.
`minimize_counterexample(model, depth, bad)` delta-debugs
the witness by concrete replay (no solver calls): truncate
after the first violation, remove whole cycles in chunks
then singly, and simplify input values toward zero,
accepting a move only when replay still fires the same
violation — same obligation classes at the first violating
cycle, legal prefix preserved when the original was legal.
A model-supplied cycle-0 state is replaced by the encoded
init only wholesale and only when the violation survives
(then the witness is reachable from init); it is never
edited piecemeal. The result carries the minimized trace,
a model map feedable to the FST APIs, and statistics;
`complete` means 1-minimal for the enabled moves (no single
cycle removal or input simplification preserves the
violation — a local minimum, not global minimality), and
budget exhaustion (`CexMinimizeOptions::max_trials`)
reports `complete == false` instead of claiming it. A
model that does not replay to a violation refuses by name.
`write_minimized_counterexample_fst_in_dir` minimizes and
writes the auto-named FST in one call:

```rust
let min = ts.minimize_counterexample(&model, depth, Some(&bad));
assert!(min.complete);
assert_eq!(min.trace.violation_cycle, Some(3));
```

## Probe layers

`#[probe(layer = "debug", expr = ...)]` fields are
observation only for design code: formal encoding strips
every probe layer from the transition system (no
state/input/output/obligation; strip-asserted
differentially; the shape ledger records
`probe-field`/`probe-rw`/`probe-state` plus
`probe-layer:<layer>`). The
stripped fields are listed, not silently dropped:

```rust
for p in &encoded.probe_layers {
    // p.field, p.layer, p.rw, p.state
}
```

A stateful probe (`#[probe(state, layer, default)]`
`ProbeState<T>` accumulator, written through `probe!(..)`)
strips the same way — updates included, shape
`probe-state-update` — but gets no derived leaf: there is
no expression to derive one from, and reading it in a
contract/assertion refuses by name. Formal history is
`#[ghost]`, whose updates are encoded.

A **read probe can be read in assertions** (probe-in-
assertion): its `expr = ...` becomes a derived property
leaf over boundary state (the settled state at the cycle
boundary; runtime trace rows present the same snapshot),
listed in `encoded.probe_leaves`. Contracts read it as
`self.<probe>` (pre) / `post(self.<probe>)`, SVA and the
concrete evaluator read the leaf by name, and native
SVA/monitor binding expands the expression inline over
the bound state leaves — the probe itself is not emitted
to SV, so no probe signal needs to exist there. In a
hierarchy, a subcomponent contract still spells it
`self.<probe>` / `post(self.<probe>)`; census resolution
maps it to the flattened instance probe, whose boundary
leaf is `<instance>.<probe>` (probe-of-probe included).
Plain config fields read by the probe expression resolve
the same way as in transition-system lowering: an exact
flattened config value (`leaf__base`) wins over the shared
unqualified value (`base`).
The probe expression must be in the contract fragment (state leaves,
config consts, arithmetic incl. `wrapping_add/sub/mul`,
specs); composite probe types refuse by name. An `rw`
probe has no derived leaf: force/release is a testbench
action, proofs are stated under strip + no-force, and
reading an `rw` probe in a contract/assertion refuses by
name. Reading or forcing any probe in checked design code
still refuses by name.

Layer names are flat identifiers
(`[A-Za-z0-9_-]+`); a missing or non-flat layer refuses by
name at encode time, matching the derive layer. SV emission
policy is per layer (`ProbePolicy::Strip` default,
byte-identical SV; `Ports`/`Bind` observe), keyed on the
same layer name this ledger records.

## Signoff bundle (`crate::signoff`)

One consolidated artifact instead of verdicts scattered
across reports and prose: every obligation with class,
verdict, engine legs and proof-cache provenance; the
assumption / axiom / fairness / declassification /
exclusion ledger with owners and the obligations each
entry conditions; and the Unknown / failed / refused
census. Adapters fold existing reports in
(`add_ic3`/`add_cegar`/`add_parametric`/`add_structural`/`add_throughput`/`add_info_flow`/
`add_fp`/`add_closure`/`add_vacuity`/`add_mutation`/
`add_fault`/`add_coverage`/`add_contract`/`add_certificate`/
`add_impact_selection`), ledgering the
assumptions those reports name automatically. Bounded-only
verdicts (mutation kill, fault class, bounded
noninterference) and axiom-assumed ensures stay distinct
from `Proven`, never folded in.

Status rollup: `Blocked` (any failed/Unknown/refused
obligation, refused ledger entry, invalid or empty
bundle), `Conditional` (signoff-ready modulo named ledger
entries, exclusions, or bounded verdicts), `Clean` (all
proven, ledger empty or fully discharged).
`merge_signoff_bundles` consolidates runs: identical
entries merge, a conflicting verdict for one obligation
refuses by name. Duplicate obligations, ownerless ledger
entries, and reasonless exclusions refuse by name at
insertion; dangling ledger references fail `validate()`.

```rust
let mut bundle = SignoffBundle::new("release");
bundle.add_ic3("count-safety", &ic3_report);
bundle.add_exclusion("legacy-pair", "owner",
    "no original-form SV authored yet");
assert!(bundle.signoff_ready(), "{}", bundle.summary());
let json = bundle.to_json(); // schema ratchet.signoff/1
let render = bundle.render();
```

`render()` is the human artifact (status, census,
obligation and ledger tables, proof-cache stats when
`set_proof_cache` was called); `to_json()` /
`export_json_to` is the machine artifact. The bundle is
data: it records verdicts other routes discharged, it
does not discharge anything itself.

## Requirement traceability (`crate::requirements`)

Signoff says which obligations discharged; traceability
says which *requirements* those obligations verify. A
`RequirementSet` is the requirement side as data: stable
id, title, normative text, source reference, kind
(functional/safety/performance/interface/constraint),
optional decomposition parent, evidence links naming
signoff obligations with a role (`verifies`/`covers` can
carry a requirement to Verified; `supports` — mutation
score, fault campaign, a neighbouring proof — caps it at
Conditional on its own), and an optional waiver with
owner and reason. The set persists as JSON (schema
`ratchet.requirements/1`) next to the spec it traces;
wrong schema, unknown kind/role, duplicate ids/keys and
malformed JSON refuse by name.

`trace_requirements(set, bundle)` joins the set against a
signoff bundle and derives each requirement's status:
`Verified` (linked evidence all Proven, at least one
verifying-role link, no ledger condition naming a linked
obligation), `Conditional` (bounded/axiom-assumed
evidence, modulo named ledger conditions, or
supporting-role evidence only), `Partial` (decomposed
requirement with evidenced and unevidenced children),
`Failed`/`Unknown` (linked obligation failed or
undischarged), `Unverified` (no evidence), `Waived`
(explicit waiver; a parent waiver waives its subtree).
Parent status rolls up from children plus the parent's
own evidence when it has any. The reverse direction is
censused too: bundle obligations no requirement links to
are orphan evidence, listed by name. A link naming an
obligation the bundle does not contain refuses by name —
dangling evidence is exactly the ambiguity traceability
exists to remove.

```rust
let mut set = RequirementSet::new("counter");
set.add(Requirement::new(
    "REQ-1", "Count saturates",
    "count shall not exceed LIMIT", "spec §3.2")
    .kind(RequirementKind::Safety)
    .evidence(&[EvidenceLink::verifies("count-safety")]));
set.add(Requirement::new(
    "REQ-2", "Grant latency",
    "grant within 4 cycles of req", "spec §3.3")
    .evidence(&[EvidenceLink::covers("grant-cover")]));
let trace = trace_requirements(&set, &bundle)?;
assert!(trace.signoff_ready(), "{}", trace.summary());
let matrix = trace.render();       // trace matrix + gaps
let json = trace.to_json();        // ratchet.requirement-trace/1
trace.add_to_bundle(&mut bundle);  // gaps block signoff
```

Requirement text is a regression-impact input:
`impact_inputs()` digests each requirement's canonical
form (evidence links and waiver excluded — re-linking
does not change what the requirement says), and
`wire_impact(&mut extracted)` / `extract_impact(&bundle)`
wire every evidence obligation to the requirements it
verifies, so editing a requirement's text stales exactly
the verdicts discharged against the old text.

Boundary: the trace records and joins claims, it
discharges nothing. A `Verified` requirement is exactly
as strong as its linked obligations; that the linked
proof really is about that requirement is the author's
assertion, made explicit and auditable here instead of
implicit in prose. Orphan evidence does not block
traceability signoff (it may serve requirements outside
the set), but it is always listed.

## Regression impact selection (`crate::impact`)

The proof cache reuses a discharge of the *identical*
query; it cannot say which verdicts a design change
stales. A `RegressionManifest` records named inputs
(source files, specs, solver configuration, tool
versions — anything a verdict depends on, by content
digest via `ImpactInput::of_bytes`/`of_file`), obligations
depending on inputs directly or through other obligations,
and verdicts bound to the obligation fingerprint
(definition + transitive input digests) at discharge time.
`select(current_inputs)` diffs fresh digests against the
manifest and partitions obligations exactly: affected
(transitive input changed/removed, no recorded verdict, or
fingerprint drift — verdict stale, re-run, with named
reasons) versus carry-forward (byte-identical closure,
verdict stands). Added inputs no obligation references are
reported and select nothing until wired in explicitly.
Unknown dependencies, cycles, duplicates and wrong-schema
JSON refuse by name. The manifest persists as JSON
(schema `ratchet.regression-impact/1`) between CI runs;
after re-discharging the affected set, `advance` +
`record_verdict` move the baseline. Folding a selection
into a signoff bundle (`add_impact_selection`) enters
affected obligations as Unknown, so a stale verdict blocks
signoff instead of riding along.

```rust
let mut manifest = RegressionManifest::new("nightly");
manifest.add_input(ImpactInput::of_bytes("counter.rs", b"v1"));
manifest.add_input(ImpactInput::of_bytes("fifo.rs", b"v1"));
manifest.add_obligation(ImpactObligation::new(
    "counter-safety", "ic3", &["counter.rs"]));
manifest.add_obligation(ImpactObligation::new(
    "fifo-safety", "ic3", &["fifo.rs"]));
manifest.record_verdict("counter-safety", "proven")?;
manifest.record_verdict("fifo-safety", "proven")?;
let current = vec![
    ImpactInput::of_bytes("counter.rs", b"v2"),
    ImpactInput::of_bytes("fifo.rs", b"v1"),
];
let selection = manifest.select(&current)?;
assert_eq!(selection.affected_names(), vec!["counter-safety"]);
assert_eq!(selection.carry_forward, vec!["fifo-safety"]);
assert_eq!(selection.stale_verdicts, vec!["counter-safety"]);
```

Boundary: selection is only as complete as the declared
dependency graph — an input no obligation references
cannot stale anything, which is why added inputs are
reported rather than ignored. It selects re-runs; it does
not discharge them, and a carry-forward verdict is exactly
as strong as the discharge that recorded it.

### Auto-dependency extraction (`crate::impact_auto`)

Hand-wiring that graph is the soundness-flavoured tail,
so `impact_auto` derives it from artifacts that already
carry the dependency identity. `extract_encoded_impact`
wires every source text the encoder consumed (spanned
or not — census/spec/contract lowering reads them all)
plus an `encoded:<component>` digest of the artifact
itself, so an encoder or config change that moves the
transition system stales the verdict under identical
sources. `extract_query_impact` binds the exact SMT-LIB
text; `extract_solver_config_impact` binds engines,
program, args, the resolved solver binary's bytes,
policy, timeout and portfolio budget (proof-cache
provenance excluded, named). `extract_certificate_impact`
binds query hash, verdict/policy and per-leg
program/args/version/evidence hashes (elapsed/cache
excluded, named). `extract_signoff_impact` wires each
obligation to the ledger entries naming it and its
engine legs (versions live in solver-config/certificate
extraction, named). `extract_rust_file_impact` closes
over entry files: `mod` declarations including
`#[path]` and inline modules, literal
`include!`/`include_str!`/`include_bytes!` paths,
`self::`/`super::`/`crate::` use paths resolving to
files, and Cargo path/workspace dependencies.
Extractions compose with `union` +
`add_obligation_inputs` and merge into a manifest with
`merge_into`/`into_manifest`; a same-name input with a
different digest or obligation with a different
definition refuses by name and leaves the manifest
untouched — that is a baseline change for
`select`/`advance` to judge. Unresolvable boundaries
(external use roots, cfg-gated modules with no file,
unresolved solver programs) are named in the
extraction's `notes`, never silently dropped;
structural problems (mislabelled encoder source,
missing module/include file, ambiguous `foo.rs` +
`foo/mod.rs`, non-literal include path, ledger entry
naming a ghost obligation) refuse by name.

```rust
let extracted = extract_rust_file_impact(
    "counter-safety", "ic3", root, &["src/lib.rs"])?;
let mut manifest = extracted.into_manifest("nightly")?;
manifest.record_verdict("counter-safety", "proven")?;
// Next checkout: re-extract and diff.
let current = extract_rust_file_impact(
    "counter-safety", "ic3", root, &["src/lib.rs"])?;
let selection = manifest.select(&current.inputs)?;
```

### Dogfood: signoff in CI (`crate::dogfood`)

The three machineries above sign off this crate's own
design in CI, not only fixtures: the `formal-solvers`
job runs `ratchet-formal-signoff` after the formal
suite and uploads the artifacts (`formal-signoff`).
Each run discharges two obligations over the encoded
`PipeValidCL` corpus specialization fresh — IC3 safety
(output slot never consumed while invalid,
pair-required, auto-invariant seed off so IC3
discovers the lifecycle clause itself) and a
connectivity reachable-state witness (output slot
becomes valid within 8 cycles, so the safety property
is not vacuous over a dead design) — folds them into a
signoff bundle (corpus scope beyond this design is a
ledgered exclusion and the encoder assumptions are
ledgered by the adapters, so the bundle is
`Conditional` and the trace is `Conditional` modulo
those named assumptions — proven evidence, honestly
not `Verified`), traces the committed
`formal-signoff/requirements.json`
against it, and diffs auto-extracted impact inputs
(encoder sources, encoded-artifact digest, requirement
texts wired to their obligations) against the committed
baseline `formal-signoff/manifest.json`.

The gate is all three: bundle signoff-ready, trace
signoff-ready, and every obligation carry-forward
against the baseline. A source, encoder, or
requirement-text change that stales a verdict fails CI
naming the affected obligations and reasons until the
baseline is regenerated in the same change:

```bash
cargo run --release -p ratchet-formal \
  --bin ratchet-formal-signoff -- --update-baseline
cargo run --release -p ratchet-formal \
  --bin ratchet-formal-signoff -- --print-requirements \
  > formal-signoff/requirements.json
```

Discharge is never skipped on a carry-forward —
selection is the regression report and baseline gate,
not a proof cache — and a blocked bundle or trace
never re-baselines. Artifacts (`signoff.json`/`.txt`,
`requirement-trace.json`/`.txt`,
`impact-selection.txt`, advanced `manifest.json`) are
written on every completed run, ready or not, so a red
run still uploads what it discharged. Exit code: 0
ready, 1 not ready with failures named, 2 named
refusal (malformed requirements/baseline, dangling
evidence link, foreign baseline name).

Boundaries named: solver identity is not an impact
input in this bundle (program paths and binary bytes
differ between CI and a developer machine; CI pins the
solver suite and the bundle records the discharging
engine legs), and scope is the one design — the rest
of the corpus signs off through the formal suite,
ledgered as an exclusion rather than implied. The
canonical requirement set lives in
`dogfood_requirement_set()`; the committed JSON must
equal it exactly, gated by test.

## Connectivity / structural checks (`crate::connectivity`)

The formal-connectivity application pack over a
transition system and its census leaves:
`check_connectivity(ts, checks)` discharges, per
named check,

- **port connection** — `sink(t) == source(t-delay)`
  (delay 0 = same cycle; a pipeline register is
  delay 1), optionally inverted, optionally only
  while a named boolean condition holds (mux select
  / enable). Ticks before the source history exists
  are exempt by construction.
- **tie-off** — `sink == constant`, optionally
  conditional.
- **one-hot group** — exactly-one or at-most-one of
  a boolean signal set every tick (grants, decoder
  outputs, FSM state bits).
- **dead state** — a state variable never takes a
  named value on a reachable tick (unreachable FSM
  encoding); **reachable state** is the complement:
  a concretely replayed witness within a stated
  depth, where no witness within the bound is a
  bounded verdict, never a dead-state proof.

Connection / tie-off / one-hot / dead-state are
unbounded safety: the one-tick violation (over
state, inputs, and step internals — where a
mis-wired port shows) is latched into an augmented
system and proven unreachable by IC3 under the
agreement policy. A counterexample replays
concretely on the original system and names the
first violating cycle with endpoint values; a
latch counterexample that does not replay reports
`Unknown`, never `Failed`. Conditional checks
carry a vacuity guard: a condition proven
unreachable makes the check vacuous (`Unknown`,
named), never a silent proof.

Endpoints resolve by name against leaves, outputs,
state, and inputs; a name in several census
classes refuses unless qualified
(`leaf:`/`output:`/`state:`/`input:`). Width
mismatch, non-boolean condition/one-hot member,
identical sink/source, unknown names, datatype or
spec/quantifier endpoints, and delay over the cap
refuse by name. Multi-driver resolution, tri-state
/ wired logic, and sub-cycle connectivity are
outside the cycle model and not claimed.

`connectivity_census(ts)` is the no-solver
structural half: unconnected inputs, dead state
(read by nothing but its own next-state), undriven
state (no init/next), constant outputs, duplicate
drivers, unknown reads — findings named for
disposition, never dropped. Signoff:
`add_connectivity` (witnessed reachable-state is
definite `Proven`; no-witness is `Bounded`) and
`add_connectivity_census` (findings as ledger
exclusions).

```rust
let checks = vec![
    ConnectivityCheck::Connected {
        name: "pipe".into(), sink: "dout".into(),
        source: "din".into(), delay: 1,
        invert: false, when: None,
    },
    ConnectivityCheck::OneHot {
        name: "grants".into(),
        signals: vec!["grant0".into(), "grant1".into()],
        exactly: true,
    },
    ConnectivityCheck::DeadState {
        name: "mode3-dead".into(),
        state: "mode".into(), value: 3,
    },
];
let report = check_connectivity(&ts, &checks)?;
assert!(report.proven());
let census = connectivity_census(&ts);
assert!(census.clean());
```

## Refusals

Out-of-fragment is refused **by name**, never silently
approximated: unbound leaf, division obligation escaping a
binder, shadowing, non-recursive cycle member,
nested-temporal forms
outside the monitor fragment, liveness to monitor/SMT,
quantifier to SV emission, duplicate engine, incapable
engine for the query fragment, oversized randc domain,
declared-but-unconsumed variant. A refusal names the
construct and, where one exists, the discharge route that
does support it.

## Where verdicts live

FORMAL_C1/C2/C3/C4 (safety, contracts, refinement, schedule
invariance), FORMAL_CRG, FORMAL_COMPOSE, FORMAL_TIER3_*
(workflow, semantics, VCgen, translator, spec surface,
corpus, proofs, schedule, elaboration). Original tables are
never rewritten; updates are dated addenda.
