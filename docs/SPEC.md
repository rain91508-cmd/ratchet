# Ratchet — CL Modeling in Rust: Syntax & Semantics Spec (Draft v0.35)

v0.35 (2026-12-31): local closure calls + `Type::default()`
(§2): a `let f = |..| ..` binding called directly (body
checked at definition, touches charged per call site;
closure-as-value rejected), and derived-Default plain-data
construction `Req::default()` (driver verifies the impl is
derived, hand-written `impl Default` rejected by name).
SV/VPP, formal, and frontend lower both forms. Additive.

v0.34 (2026-12-29): probe payload values (§1):
`ProbeVal<T: Copy>` tags riding inside payload/state/
next/delta data (seqnums), write/propagate/transform-only
in checked code (`ProbeVal::new`, `wrapping_add`/
`wrapping_sub`), read only from the testbench via
`.probe_value()` (banned by name in checked code);
zero-width and excluded from SV/VPP, formal leaves, and
FST/KDB trace leaves. Additive.
v0.33 (2026-12-29): stateful probes (§1):
`#[probe(state, layer = "...", default = ..)]`
`ProbeState<T>` accumulators written only through
`probe!(self.x <op> expr)` in checked code, read only
from the testbench; layer toggle skips updates (RHS
included); excluded from SV (always strip, ports/bind
included), formal encoding, FST and KDB signals.
Additive.
v0.32 (2026-12-26): per-loop invariant
`loop_invariant!(pred);` (section 12): leading statement
of a loop body, formal-only (expands to nothing); entry
+ preservation obligations discharged pair-required as
their own contract leg; transition not strengthened.
Additive.
v0.31 (2026-12-25): termination variant
`#[total(variant = <expr>)]` (§12): per-iteration
decrease + bounded-below obligation for data-dependent
loops, discharged pair-required alongside the
bounded-unroll loop-bound obligation; helper form marks
loops only. Additive.
v0.28 (2026-12-25): const-path purity resolution (multi-segment /
associated const paths in checked bodies, driver-checked initializers)
v0.27 (2026-12-23): auto-synth bounded-unroll phase
(§13): opt-in (`AutoConfig::unroll`, default off)
recursion (direct and mutual, clone chain with a named
fault stub past the depth bound) and data-dependent
loops (`loop`, `while` without a const comparison bound,
runtime-range `for`) unroll to an acyclic / bounded-`for`
form under a bound resolved config -> annotation
(`#[autosynth_unroll(bound = ...)]`) -> construction
(fixed-array length) -> `requires` -> `invariant` ->
assert -> `ensures` -> bound facts. Bound-exceed faults
by name at the exceed point (runtime-range `for`
pre-checks the count on the original values); saturate
is opt-in per site, ledgered; formal discharge is a
named external obligation. Symbolic loop bounds stay
symbolic with a code-size cap assert; recursion bounds
need a literal (param values). Unbounded sites, bounds
over the code-size cap, and recursion through
latency/trait/caller/state effects are named errors.
Additive: existing models and the default transformer
behavior are unchanged.

v0.26 (2026-12-23): auto-synth auto-narrow phase (§13):
opt-in range analysis (interval with affine const-generic/
config bounds + known-bits mask; assignments, branch
refinement, counting loops, summary range facts from
`requires`/`ensures`/`invariant`/asserts/construct asserts)
narrows plain storage fields and annotated locals to
`Bits<W>` under the obligation ladder construction ->
formal -> runtime assert -> keep wide. Bound-exceed faults
by default with the pre-narrow check on the wide value
before truncation; saturate is opt-in per site, ledgered.
Arithmetic stays wide so `Bits<W>` wrap never diverges
silently from the plain-integer overflow pin. Symbolic
widths spell as a `W_<PARAM>` const generic plus a
construct capacity assert (`Bits<{clog2(PARAM)}>` is not
stable Rust); nested/port/unannotated sites are analyzed
with proven widths and keep wide with named reasons.
Additive: narrowing is opt-in, existing models and the
default transformer behavior are unchanged.

v0.25 (2026-12-23): auto-synth float phase (§13):
`f32`/`f64` -> `Bits<32>`/`Bits<64>` IEEE patterns with
syntactic type tracking (fields/args/returns/locals);
arithmetic, comparisons, casts, and
sqrt/abs/min/max/is_nan/is_infinite/is_finite/to_bits/
from_bits rewrite to registry-resolved stdlib helpers
(`fp_addmul`/`fp_divsqrt`/`fp_foundation` `pure::` calls)
at RNE (`rm = 0`), NaN canonicalization ledgered per site,
float->int preserving Rust saturating semantics (NaN -> 0;
delta vs RISC-V `fcvt` named per site). Registry holds
every combinational float op plus the iterative
`FpDivSqrtCL` latency contracts (F 28 / D 57 multicycle).
`#[latency]` bodies rewrite combinationally (sim exact)
and their arithmetic ops resolve at the annotated
contract: exact unit entry or opt-in comb+delay fallback
(warning ledgered), else named no-match — the
`FpuLatencyCL` div-10-pipelined / sqrt-20-multicycle
contracts have no exact unit. Additive: existing models
compile unchanged.

v0.24 (2026-12-23): auto-synth Phase 0+1 (§13):
tier-3 non-synth CL -> synth CL source-to-source
(`crates/ratchet-autosynth`): census tool, local desugars
(match guard, `?`, let-else, or/`@`/nested/range/slice
patterns, `usize`/`isize` exact carriers, `char` carrier +
validity obligation), substitution registry skeleton keyed
(op, types, latency, throughput) with opt-in comb+delay
fallback, original-vs-transformed equivalence harness.
Cycle-exact combinational except `#[latency]` sites;
bound-exceed faults with a pre-narrow check; contract
range facts carry over as narrowing obligations. Float
substitution, bounded unroll, and narrowing are later
phases; dynamic-size/general Rust is out of scope.
Additive: existing models compile unchanged.

v0.23 (2026-12-23): latency units (§3 latency): a pure
compute method annotated `#[latency(N, pipelined|multicycle)]`
inside `#[cl_impl]` becomes a ready/valid unit — accept
evaluates compute and enqueues the result, `resp_valid`
exactly N cycles later, held until `resp()`. Caller side is
a `#[caller] LatencyCaller<A, R>` field bound with
`bind_latency`. SV emission rewrites to queue/countdown
registers (accept/resp port groups); formal encoding is a
named exclusion. Additive: existing models compile unchanged.

v0.22 (2026-12-23): cfg struct retired [ruled 2026-12-23]:
parameterization is const generics passed individually plus
plain config fields for enum/table/value config; there is no cfg
record driving types or topology. `cfg.<field>` in type/default
position is a named macro error pointing at the const generic
parameter (`Bits<WIDTH>`, `[T; DEPTH]`). Runtime-value dispatch
to a const generic over a declared set (<= 32, outside-set named
fault, never silent widening) remains `ratchet::specialize!`.
This supersedes the v0.21 cfg type-position lift, removed before
any stdlib/Nova use; the example is `ParamRegFileCL`.

v0.20 (2026-12-23): formal Tier 2 totality class + axiom
surface (§12 formal contract surface): `#[never_panics]`
on `#[callee]`/`#[once]`/`#[commit]` actions (no fault
under requires + invariant, discharged as a contract
verdict leg), `#[total]` = never_panics + bounded-loop census, or
`#[total(variant = <expr>)]` termination variant
census (not a general termination prover; unbounded or
data-dependent loop in a total body refuses by name),
`#[axiom]` / `#[axiom(name = "...")]` callee contracts
(ensures assumed without discharge, opt-in only, every
dependent verdict lists the axiom). Corpus demonstration
marks queue enq/deq-class callees only; no corpus verdict
depends on an axiom. Additive: existing models compile
unchanged.

v0.19 (2026-12-23): formal Tier 2 ghost state + value
specs/guarded division (§12 formal contract surface):
`#[ghost(default = expr)]` history fields updated only
through `ghost!(self.<field> = expr)` (`+=`/`-=`/`*=`),
never read by model code, excluded from SV/FST/KDB,
encoded as extra boundary state leaves, callee-private in
contract composition; `#[spec]` integer value helpers in
contract/invariant/property/`sva!` arithmetic (closed =
define-fun, captured-leaf expands); division/modulo in
contract/spec predicates with const divisor or
guarded-nonzero denominator (named obligation), Rust
truncation semantics. Totality and axioms remain later
Tier 2 components. Additive: existing models compile
unchanged.
v0.18 (2026-12-23): probe force/release (§1, ruled Q7
follow-up): `#[probe(rw, layer = "...", target = self.<field>)]`
names one storage field (`#[state]`/`#[pending]` slot/`#[next]`,
or literal-index element); `ProbeHandle::force(v)` is a serial
testbench action between ticks, held and reapplied at tick
boundaries (state/pending after COMMIT before ONCE, `#[next]`
at end of ONCE), `release()` retains the last forced value, a
reset tick clears held forces; read-only/disabled-layer/
during-tick force are named errors. SV ports/bind observe the
target, force emits no SV input; formal excludes force
(proofs under no-force); FST/KDB name the target, no new
signal. Additive: existing models compile unchanged.
v0.17 (2026-12-23): API/impl split (§3, ruled Q1/Q2/Q3):
`#[cl_interface]` named contract traits with per-method summary
bounds (Q2), `implements = Ifc<T>` on `#[cl_impl]` (shim +
registration) or `#[cl_component]` (record only), elaboration
refinement check per declared method, contract-typed
`ContractCaller<IfcMethod<T>>` caller fields additive beside
signature `Caller<A, R>` (Q3), elaboration-time backend selection
only — post-elaboration InstanceChoice-style selection rejected
(Q1). SV resolves contract arg/ret from the declaration and emits
the chosen impl; formal encodes contract caller as Caller<Arg,Ret>;
snapshot records contracts. Additive: existing models compile
unchanged.
v0.16 (2026-12-23): probe layers (§1, ruled Q6–Q9): separate
computed probe fields `#[probe(layer = "...", expr = ...)]
name: Probe<T>` sampled end-of-tick, typed `ProbeHandle<T>` via
`Sim::probe`, flat layer registry + `Sim::set_layer` toggle,
checked-code read ban at macro/elaboration/driver layers, SV
policy strip (default) / ports / bind per layer at emission,
formal exclusion, snapshot/KDB layer naming. Force/release is a
follow-up (Q7). Additive: existing models compile unchanged.
v0.15 (2026-12-22): `Const<T>` elaboration-constant values in the
type (§1, ruled Q4/Q5): minting restricted to config (plain)
fields via the generated `cfg_<field>()` accessor, literals/const
generics via `const_lit!(...)`, and operations on `Const` values;
explicit one-way `.get()` extraction, no `Deref` (Q4); `Const`
fields as a field class deferred, config fields are the storage
(Q5). Topology sites take `Const<bool>`/`Const<usize>`
(`Sim::add_if`/`add_named_if`/`add_count`, `present_if`,
`bind_if`, §3); const reads are non-touching in derived summaries
(§4). Additive: existing models compile unchanged.
v0.14 (2026-12-22): parallel execution mode (TODO 3, user-ordered
toggleable): `Sim::set_parallel_threads(n)` / `set_parallel(bool)`,
default off, serial path unchanged when off; ONCE actions execute
in DAG-level batches of pairwise-independent, component-disjoint
actions, observably identical to serial (§6 "Parallel execution").

v0.13 (2026-12-22): topology is config **[both ruled (a),
2026-12-22]** (§3 "Topology is config", §11 item 1):
`Option<CompHandle<T>>` is design-time specialization — an absent
child and its binds do not exist, a caller site/bind targeting it
is an elaboration/emission error naming it, two configs are two
designs, no runtime tied-off semantics; conditional wiring in
`construct` is decided by an elaboration-constant condition only,
a non-constant condition guarding wiring is a spec-stated named
error (ruled spec, not a hole). Also records that the SV emitter
has landed since v0.12 (P1 single-component, P2 hierarchy, P3
polish, in `ratchet-sv`; §11 item 1) — v0.12's "No emitter yet
(P1)" was true when written and is corrected prospectively here,
not rewritten.
v0.12 (2026-12-22): CL→RTL generation unparked (§11 item 1, ruling
2026-12-22, D1–D10 in `docs/SV_EXPLORATION.md` §11): synthesizable
subset defined in that report, to be folded into a future §13; P0
(subset checker + layout) landed — `#[cl_component(synth)]` /
`#[cl_component(blackbox)]` markers, macro + driver subset checks,
elaboration closure, packed-layout API, mandatory div/mod cost
report. No emitter yet (P1).
v0.11 (2026-12-22): batch occupancy as control state **[ruling A]** —
`PendingBatch<T, N>` (§1): `len()` is guard-readable, derived `rdy`
includes capacity, entries stay payload (§3); push/drain/len-test
summary kinds and observable pairs (§4, §5: len-test and
entry-peek vs drain/clear); `.len` + entries tracing
(§9.1). Motivated by Nova's StorageManager, whose per-cycle caps and
free-capacity readiness could not be reflected in `rdy()` while
occupancy was payload.
v0.10 (2026-12-21): FST waveform tracing ruled and built (§9.1):
dump-everything by default, end-of-tick sampling, pending/next/
interface signal conventions, exclude filter, trace windows.
v0.9 (2026-12-21): the nine-item sweep ruled and landed (single
clock/sync reset §6; poison `uninit` §1; single-writer `#[next]`
§1; one `vis` class per family §3; no `#[reset = expr]` §1;
indexed widening kept §4; FL out of scope §10; formal direction
noted, plain-Rust base §12; MVP ordered, built, and green —
§12); helper purity enforced via macro-visible helpers (§2);
array-`Next` pairing, shape mismatch an error (§1); DelayPipe
slot count and `vis` form corrected to the implemented design
(§7); testbench pseudo-actions per interface, `tick_parts`
normative (§9); `up_count` caution (§4). Post-v0.8 audit:
associated functions only from `#[cl_pure]`-checked impls, and
`#[cl_pure]` carries the `&mut` single-field form (§2).
v0.8 (2026-12-21): audit pass over v0.7 — summaries distinguish
read kinds (valid-test / peek / consumed-test) and §5's
observable pairs are stated completely over them (§4, §5);
BypassQueueCL's marker enters `deq`'s guard (§7); DelayPipe
middle slots are `vis = pipe`, advance tail-to-head (§7);
component types are `cfg`-dependent, so `cfg`-sized arrays are
stateable (§1, §3); the may-set "guard refinement" escape is
deleted (there is none) and consume-before-set is repaired with
`try_consume` (§1, §3); smaller: per-lifecycle consume rule,
commit state-read restriction, guard `consumed()` tests, the
bypass refill bubble (§1, §3, §5, §6).
v0.7 (2026-12-21): pending slots split *valid* from *consumed* —
consume is a claim, not a clear; readers are order-free against
consume; at most one consume action per slot per component;
clearing deferred to end of COMMIT; `set` legal on a consumed
slot (§1, §3, §5, §6). Multi-`#[commit]` item dissolved (§11).
v0.6 (2026-12-21): audit pass over v0.5 plus two rulings — the
schedule DAG is *defined* as derived edges + `vis`-generated edges
+ accepted witnesses (§5); pending slots carry a visibility class
(`bypass`/`pipe`) declared at the setting callee or on the field,
generating the sequence edges automatically (§1, §3, §5);
consume-before-set requires dominance (§3, §4); §8 backpressure
gate moved to `up_process`; component storage is elaboration-time
fixed-size only — no dynamic containers (§1); interface arrays
and indexed callee families defined, summaries materialize at
`bind` as declared ⊇ derived (§3); `Next` clearing order and
`take()` rules (§1, §6).
v0.5 (2026-12-21): audit pass over v0.4 — per-slot lifecycle
sequencing replaces kind-level pending edges (§5); explicit guards
may read pending validity, and slots consumed before they are set
in a body are excluded from derived `rdy` (§3, §4); external calls
are pseudo-actions in the DAG (§5, §9); auto-commit precedes
`#[commit]`, explicit writes override (§1, §6); reset recurses and
consumes its cycle (§1, §6); call-restriction holes closed (§2, §4);
§8 output held in a pending slot until accepted. Unique call site
per method (§3): arbitration is explicit code, not scheduler
semantics.
v0.4 (2026-12-21): audit pass over v0.3 (derived summaries distinguish
set-writes from consume-writes; `rdy` read sets and call-site set
inheritance defined; `Next<T>` defined); `#[state]` defaults replace
the reset branch (§1, §6); pending assignment sugar (§1); call
restriction — interface or pure functions only (§2); the schedule is
*derived* from RAW dependencies and `order` constraints are optional
assertions that cannot change result or timing (§5); stdlib queues
redefined by behavior, not order edges (§7).
v0.3 (2026-12-21): `#[pending]` fields are `Pending<T>` slots with
set/valid/peek/consume semantics; callee `rdy` is derived from
pending validity (§1, §3); call forms `rdy()` / `call` / `try_call`
defined, calls return immediately and never block (§3).
v0.2 (2026-12-21): access sets are *derived* from typed bodies, not
declared in `#[once]` annotations (§4, §5, §11.1).

Purpose: **Ratchet** (named 2026-12-21 — it advances one tooth per
cycle and cannot slip backward; the design began as an
investigation of Anthropic's Rattle and is built on plain Rust,
§12) defines a syntax with the *feature set* of PyMTL3's CL level
(as used in the gem5 O3 CL models and codified in the author's
`pymtl3-modeling` skill), without replicating
PyMTL3's syntax. Where PyMTL3 leaves semantics undefined, this spec
defines them; every such divergence is marked **[defined]**.

Source feature inventory: `SKILL.md` (CL sections) and
`CL_MODELING_CHECKLIST.md` in that skill. Rule numbers R14–R37 below
refer to the checklist.

---

## 1. Component

A CL component is a Rust struct marked `#[cl_component]`, built by a
`construct` function. Parameterization is **const generics passed
individually** (`FifoCL::<32, 64>`, or generic propagation from the
parent, ending at the TB) for size/mode, plus **plain config
fields** (construct-time only, never written afterwards) for
enum/table/value config (`coeffs: [i32; K]`, `rdw: Rdw`). There is
no cfg record: a cfg struct driving types/topology is retired
[v0.22, ruled 2026-12-23], and `cfg.<field>` in type/default
position is a named macro error pointing at the const generic
parameter. Sizes are therefore fixed elaboration constants under
the fixed-size rule. A runtime value that must select a const
generic dispatches over a declared set:
`ratchet::specialize!(width in [4, 8, 13] => WIDTH { .. })` binds
the parameter per declared value (set capped at 32, compile-time
guard); a value outside the set is a named elaboration fault,
never silent widening. Each specialization is a distinct
monomorphized design; changing a parameter is a new elaboration,
there is no in-place resize. Topology
is config in the same sense **[ruled 2026-12-22]**: which child
instances exist and how they are wired is decided at elaboration
from const generics/plain config, never by a value computed during
simulation — §3 "Topology is config" states the two rulings
(optional children, conditional wiring) normatively.

```rust
#[cl_component]
pub struct QueueCL<T, const N: usize> {
    #[state]   data: [T; N] = uninit,
    #[state]   head: u32 = 0,
    #[state]   tail: u32 = 0,
    #[state]   count: u32 = 0,
    #[next]    count_next: Next<u32>,     // pair of `count`
    #[pending] pop_req: Pending<()>,
    #[pending] push_req: Pending<T>,
}

impl QueueCL<T, N> {
    pub fn construct() -> Self { .. }
}
```

Field classes replace PyMTL3's naming prefixes (`state_*`, `pending_*`,
`next_*`) with checked declarations:

| Class | PyMTL3 | Written by | Read by | Lifetime |
|---|---|---|---|---|
| `#[state]` | `state_*` | `#[commit]` only | callee methods, `#[once]`, `#[commit]` | across cycles |
| `#[pending]` | `pending_*` | callee methods, `#[once]` | callee methods, `#[once]`, `#[commit]` | until consumed/drained; consumed slots cleared at COMMIT, batches persist until drained |
| `#[next]` | `next_*` | `#[once]` only | `#[once]`, `#[commit]` | one cycle, committed at the edge |

### State defaults — there is no reset branch

Every `#[state]` field is declared with a default value, or with
`uninit` for state that has no hardware reset value (SRAM and
register-file contents; reading it before a write is a simulation
error — poison, the CL-honest form of X **[ruled 2026-12-21:
poison, not X-propagation — the value domain stays two-valued]**).
A model that reads a location which may be unwritten tracks
validity explicitly (a valid-bit array alongside the data — the
structure the hardware itself has when correctness depends on
it). Defaults are const expressions and may use
const generics / plain config fields (`#[state] pc: u64 = RESET_PC;`).

- The default **is** the reset value. A component starts in its
  default state; no reset cycle is needed to reach a known state.
  Config-dependent defaults are evaluated in `construct` from
  plain config fields, so the generated reset reapplies the
  captured values.
- If a reset signal is asserted, its behavior is **generated**:
  state := defaults, every `#[pending]` slot invalidated, every
  `#[next]` valid bit cleared — recursively, into every
  subcomponent. The reset **consumes the cycle**: ONCE does not
  run in a reset tick (§6). The designer writes no reset code,
  and `#[commit]` has no reset branch or reset parameter (§6).
  R17 (every state variable assigned in the reset branch) is
  discharged by construction — there is no branch to forget one in.
- Plain (unclassified) fields — subcomponents, `#[caller]` fields,
  configuration — are construct-time only: set in `construct`,
  never written afterwards. Their contents follow their own
  classes (a subcomponent's `#[state]` fields are that component's
  business, reached only through interfaces in action bodies —
  §3 interface-only access; plain configuration fields remain
  readable in actions).
- A field whose power-on value must differ from its reset value
  is deliberately inexpressible **[ruled 2026-12-21: no
  `#[reset = expr]` override in this version]** — power-on is
  reset, as a language limit. A model needing the distinction
  models it explicitly (a boot-value field consumed on the
  first cycle). The override can be added later without
  breaking models written under this rule.

### `Next<T>`

A `#[next]` field `x_next` paired with a `#[state]` field `x` has
type `Next<T>`: a value plus a valid bit. Pairing is by name and
shape: `x_next: Next<T>` pairs with `x: T`, including array state
(`regs_next: Next<[i64; 8]>` with `regs: [i64; 8]` — the
register-file writeback shape). An `x_next` whose `x` exists but
with a mismatched shape is an **elaboration error, never a silent
non-pairing [ruled 2026-12-21, after the MVP silently dropped
exactly this commit]**; an `x_next` with no `x` at all is a
standalone next field, read explicitly in `#[commit]`.

```rust
x_next = v;          // write: sets the value and the valid bit
x_next.valid()       // written this cycle?
x_next.peek()        // the value (requires valid)
x_next.take()        // the value, and clear the valid bit — a
                     // forwarding block uses this to suppress
                     // the auto-commit (§8). On an invalid
                     // field it is a hard error, as peek() is.
```

- Auto-commit: at the edge, `x := x_next` **iff `x_next.valid()`**.
  Auto-commit runs *before* `#[commit]` blocks, so an explicit
  commit write to `x` overrides the auto-committed value (§6);
  `take()` suppresses it entirely. An unwritten `#[next]` field
  leaves `x` unchanged (hold) — the valid bit is what
  distinguishes "not written" from "written with the held
  value," which PyMTL3 models by making `next_*` an `Option`.
- The valid bit is cleared at the **end** of COMMIT, after
  auto-commit and after `#[commit]` blocks (§6): a commit block
  reading `x_next` sees the value produced by last cycle's ONCE.
  A `#[next]` field has no default and needs none: its resting
  state is "not written."
- Single writer per cycle (checklist R14b) **[ruled 2026-12-21:
  no declared writer priority and no combine function]** — two
  `#[once]` blocks writing the same `#[next]` field is an
  elaboration error (§5), not an ordering question. An override
  shape (flush beats normal path) is written as an `if/else`
  inside the one writer block, where the priority is program
  order, visible at the site.

### Pending slots

A `#[pending]` field has type `Pending<T>` (`T: Copy`) — a single
slot with **two independent bits**, replacing PyMTL3's
`Option`/flag-variable idiom. *Valid* and *consumed* are separate
states: consumption is a claim, not a clear.

```rust
slot.set(v);        // requires !slot.valid() || slot.consumed()
slot.valid()        // -> bool: a value is present (set, not yet cleared)
slot.consumed()     // -> bool: the value has been claimed
slot.peek()         // -> &T: read (any number of readers, before
                    // or after consumption — same value)
slot.peek_mut()     // -> &mut T: payload update (requires valid
                    // and not consumed)
slot.consume()      // -> T: claim the value; sets consumed, does
                    // NOT clear valid. The slot is invalidated at
                    // the end of COMMIT (§6)
slot.try_consume()  // -> Option<T>: consume iff valid; on an
                    // invalid slot, no-op returning None. After
                    // it, the slot is invalid-or-consumed on
                    // every path (§3)
slot = v;           // assignment sugar for set(v); reading the slot
                    // in value position is sugar for peek()
```

Rules:

- **At most one consume action per slot, in the whole component.**
  The consume logic for a slot is standalone — exactly one action
  (a callee method, a `#[once]` block, or a `#[commit]` block)
  contains its `consume()`, checked at elaboration from the
  derived summaries (§4). Everyone else reads with `peek()`.
  Dropping a request in `#[commit]` is `consume()` and discard the
  result — explicit, never a silent clear.
- **Readers are order-free against consume.** Because consume
  does not clear valid, a reader sees the value whether it runs
  before or after the consumer, in ONCE or in COMMIT. This is
  what makes multi-block readers (and multi-`#[commit]`
  components, §11) safe without ordering machinery: "last
  consumer clears" is discharged by the consumed bit and the
  COMMIT clearing rule, not by read/consume ordering.
- **A second `consume()` of the same lifecycle, `peek()` /
  `consume()` on an invalid slot, `peek_mut()` on a consumed
  slot, and `set()` on a valid unconsumed slot are hard errors**
  (asserted in simulation; contract violations in the formal
  layer). Within the unique consumer action, consume → set →
  consume is legal: the set starts a new lifecycle, and the
  second consume claims that one. An unconsumed
  request can never be silently overwritten, and a missing
  request can never be silently read — the R20 bug class is
  unrepresentable, not just checked.
- **`set()` on a valid *consumed* slot is legal**: the new value
  replaces the claimed one and clears the consumed bit — a new
  lifecycle. Same-cycle forwarding chains (consume, then set)
  work through the consumed bit, not through invalidation.
- **Direct assignment is `set()`.** `slot = v` has identical
  semantics and classifies identically in the derived summary
  (a *set-write*, §4). Mutating the payload in place
  (`slot.peek_mut().x = v`) is a third, distinct operation: an
  in-place update that requires the slot valid and unconsumed,
  preserves both bits, and is recorded as a *payload-write* —
  neither a set-write nor a consume-write (§4). A payload-write
  must be sequenced before the slot's consume (§5): mutating a
  claimed value is a model bug.
- `invalidate()` — drop any value, no questions — is reserved to
  the generated reset (§1, §6). Model code never calls it.
- A value set in cycle N's ONCE phase and not consumed there is
  still valid for cycle N+1's COMMIT (§6); a consumed slot is
  invalidated at the end of COMMIT (§6), never mid-phase, so no
  reader in any phase observes a half-cleared state.
- Reset invalidates every `#[pending]` slot (§6).
- Latest-wins overwriting is deliberately inexpressible with
  `Pending<T>`; a value that is meant to be overwritten every cycle
  is a register, modeled as `#[next]`/`#[state]`.
- Flag-style pendings (PyMTL3's `pending_x_valid: bool` + separate
  data fields) are `Pending<()>` for a pure request, or one
  `Pending<Payload>` carrying the data — never a bool plus loose
  fields that can disagree with it.
- **Visibility class.** A slot may carry `vis = bypass | pipe`,
  declared on the setting callee method (§3) or on the field for
  internal slots. The class states whether the slot's readers in
  the same cycle see the new value (`bypass`) or the carried-over
  one (`pipe`), and the elaborator generates the corresponding
  sequence edges for every reader automatically (§5). Undeclared
  slots fall back to witness assertions or ambiguity rejection
  (§5).

### Pending batches — occupancy is control state **[ruling A, 2026-12-22]**

A `#[pending]` field may instead have type `PendingBatch<T, N>`
(`T: Copy`): a fixed-capacity FIFO of pending entries whose
**occupancy is control state**, like a slot's valid/consumed bits,
while the entries themselves are payload. This is the form for
buffered request batches with a per-cycle cap — several callees
append, one `#[commit]` applies — where readiness must reflect both
the cap and shared free capacity. While occupancy was payload, a
guard could not read it (§3), so `rdy()` could not reflect either
and a caller trusting `rdy()` could panic inside the call; ruling A
closes that by making the count control, not by letting guards read
payload generally (rejected: payload stays sealed) and not by a
capacity return value (`try_call` already is that, done right).

```rust
#[pending(vis = bypass)]
alloc_batch: PendingBatch<AllocReq, 2>,   // cap 2 per drain cycle

batch.push(v);       // append; push on a full batch is a hard error,
                     // like set() on a valid unconsumed slot
batch.len()          // -> usize: occupancy — CONTROL state,
                     // guard-readable (§3)
batch.is_empty()     // control tests, guard-readable
batch.is_full()
batch.capacity()     // -> usize: N
batch.as_slice()     // -> &[T]: live entries, oldest first — payload
batch.iter()         // payload; batch[i] likewise (panics i >= len)
batch.drain()        // claim all entries, oldest first, and empty;
                     // the iterator owns a copy, so #[commit] can
                     // apply entries while writing state:
                     //   for req in self.batch.drain() { .. }
                     // Draining an empty batch yields nothing.
batch.clear()        // discard all entries unread — the explicit
                     // drop, never a silent clear
```

Rules:

- **Lifecycle: persist until drained.** The batch generalizes the
  two-bit slot with the count replacing valid/consumed, and keeps
  the slot's lifetime rule: entries persist across cycles until the
  consumer drains or clears them. There is **no end-of-COMMIT
  clearing and no epoch flip**. A per-cycle batch is one whose
  consumer drains it in every `#[commit]` — the model's stated
  choice, not a second lifecycle rule the elaborator must police
  (a batch drained only when state says so, or accumulated over
  several cycles, is the same mechanism). Reset empties the batch
  and drops stale entries (§6, §9.1).
- **At most one drain/clear action per batch** (unique consumer,
  as for slots), checked at elaboration from the derived summaries
  (§4): drain/clear is the consume-write analogue. Everyone else
  reads entries with `as_slice()`/`iter()`/`batch[i]`. A callee
  that drains before pushing (refill, §3) is therefore the batch's
  consumer; it cannot coexist with a `#[commit]` drain.
- **Push is the set-write analogue** (§4): phase rules follow
  (push in callee/`#[once]`, never `#[commit]`; drain/clear in any
  phase the unique consumer lives in), the visibility class is
  declared on the field or the pushing callee as for slots, and
  each pushing callee has its one unique call site (§3). Several
  pushers into one batch are legal — push → push is a valid
  lifecycle, occupancy accumulating — provided their order is
  witnessed (§5), since entry order and `len()` readers observe it.
- **Occupancy reads are control reads** (§4): `len()`/`is_empty()`/
  `is_full()`/`capacity()` charge a *len-test*, the valid-test
  analogue, and are legal in guards with arithmetic over state and
  other batches' lengths (§3). Entry access charges a payload read
  and is rejected in guards, exactly as `peek()` is.
- Arrays and frozen vecs of batches (`[PendingBatch<T, N>; M]`,
  `Vec<PendingBatch<T, N>>`) follow the slot shapes; indexed access
  widens to the whole field (§4). Spell the type
  `PendingBatch<T, N>` directly — derivation is syntactic, and an
  alias hides the batch as it would hide a slot.

### Fixed-size storage — no dynamic containers

Every field of a component is a fixed-size structure whose size
is determined at elaboration, from const generics:
scalars, fixed arrays `[T; N]`, structs, tuples, enums. There are
no growable containers in component storage — no `Vec`, no hash
map, no Python-dict analogue. A bounded collection is a fixed
array plus an explicit `#[state]` count (the queue shape of §7);
an associative lookup is a fixed array searched explicitly, or a
declared structure — never an invisible CAM. Elaboration itself
(`construct`, the testbench) is ordinary code and may use `Vec`
and friends as scratch — an array accumulated in a `Vec` during
`construct` is frozen into a `[T; N]` field, `N` a const generic,
before `construct` returns; the restriction is on what a
constructed component *holds*. Message and payload types are struct-shaped —
named fields, fixed layout (PyMTL3's `@dataclass` rule R28);
a Python dataclass is the right mental model, a Python dict is
not a type here.

### Arbitrary-width bit vectors — `Bits<N>`

`Bits<const N: usize>` is the PyMTL3 `BitsN` equivalent: an
unsigned N-bit value, plain fixed-size data (`Copy`, inline
storage, no heap), usable as a `#[state]` field, a
`Pending<Bits<N>>` payload, a `Next<Bits<N>>` value, or a
temporary. Width is capped at 512 (`1 <= N <= 512`, const-asserted
in every constructor — a compile error beyond): stable Rust
cannot size backing storage by `N.div_ceil(64)` without
`generic_const_exprs`, so storage is a fixed `[u64; 8]`. Bits
above N in the backing words are always zero (masked after every
operation); equality, unsigned ordering, and hashing rely on it.

Semantics: arithmetic (`+`, `-`, `*`, unary `-`, and the
`wrapping_*` spellings) wraps modulo 2^N; bitwise `&`/`|`/`^`/`!`;
logical shifts, with shift `>= N` yielding zero; `get(i)` /
`set(i, v)` panic out of range, like array indexing;
`slice::<M>(lo)` extracts bits `[lo+M-1:lo]` (panics if
`lo+M > N`); `zext::<M>()` / `sext::<M>()` extend to `M >= N`
(compile error if `M < N`); `from_u64`/`from_u128` zero-extend
then mask, `to_u64`/`to_u128` truncate to the low bits,
`to_i128` sign-extends from bit N-1. Concatenation is
`hi.concat(lo)`: stable Rust cannot write the result type as
`Bits<{N+M}>`, so the result width `R` is a parameter inferred
from the target type (`let c: Bits<74> = a.concat(b);`) and
checked at compile time (`R == N + M` or a compile error).
State defaults use the associated constants —
`#[state(default = Bits::<37>::ZERO)]` — a path, not a call, so
the value-construction default rule (§2) is satisfied. `Bits`
constructors and methods are whitelisted in checked bodies (§2);
the driver storage walk passes `Bits<N>` in field, payload, and
temporary positions.

### Plain-integer arithmetic — overflow is pinned **[ruled 2026-12-22]**

Width is in the type (`u64`, `i32`, `Bits<N>`), and plain-integer
overflow semantics are pinned: `+`, `-`, `*`, unary `-`, and shift
overflow **fault** (panic) in every build profile. A model must
not change meaning between debug and release builds. Wrapping
arithmetic is spelled explicitly — `wrapping_*`, `saturating_*`,
`checked_*`, `overflowing_*`, or `Bits<N>` arithmetic (wrapping by
definition, above). The same rule covers the overflow-bearing
operations that reach MIR as calls rather than arithmetic ops:
signed-integer `abs` (faults at `MIN` with checks on, returns
`MIN` with them off) and integer `pow`, iterator `sum`/`product`
(plain-integer folds inheriting the caller's overflow-checks
setting), and primitive-integer `Add`/`Sub`/`Mul`/`Shl`/`Shr`/`Neg`
called through the trait are **not whitelisted spellings** in
checked bodies (§2) — spell `checked_abs`/`saturating_abs`/
`wrapping_abs`/`unsigned_abs`, `checked_pow` etc., and `fold` with
a checked closure. `debug_assert!` is likewise not whitelisted:
compiled out in release, it would flip the model's meaning with
build profile; spell `assert!`. Enforcement: the workspace
manifest pins `overflow-checks = true` for both profiles, model
crates carry the same pin in their workspace root manifest, and
the rustc driver check runs the release profile and rejects both
unchecked plain-integer MIR arithmetic and the call forms above
(including in macro-unchecked local trait/`Drop`/`Clone` impls it
recurses into), so a missing pin is caught mechanically rather
than by convention. Division/remainder by zero and `MIN / -1`
fault in every profile already; float arithmetic is IEEE-defined
in every profile (float `abs` included — it is unavailable in
checked bodies only because the method whitelist is name-based;
spell `if x < 0.0 { -x } else { x }`).

### Elaboration constants in the type — `Const<T>` **[ruled Q4/Q5, 2026-12-22]**

`Const<T: Copy>` is a value fixed at elaboration: a config value,
a const generic, a literal, or a computation over other `Const`
values. It makes "this value is an elaboration constant" stateable
in a signature and enforced by rustc — in particular at topology
sites (§3), where a data-dependent condition is then a type error
at the site instead of a late lowerer rejection.

**Minting is restricted.** There is no public constructor from a
plain `T` and no `From<T>`; a runtime value cannot become a
`Const<T>`. The minting channels are exactly:

- **Config fields**: plain fields are the config storage (§1,
  frozen after `construct` — plain writes in actions are phase
  violations), and a plain field gets a generated accessor
  `self.cfg_<field>() -> Const<T>`. Generation is unconditional
  for scalar/`Bits`/array/tuple/`Option` config types and for
  generic config parameters (deferring `where T: Copy` bound);
  a concrete named config type opts in with `#[const_cfg]` on the
  field — the macro cannot prove `Copy` for a named type, and an
  accessor mentioning `Const<T>` over a non-`Copy` plain field
  (embedded component, aliased handle) would be a
  definition-time error in existing models, since a concrete
  `where T: Copy` clause does not defer. Heap/wiring/storage
  fields — `Vec`, handles, caller interfaces, slots — never get
  an accessor, opt-in included (named error). The accessor is
  generated only for plain
  fields, so `self.cfg_<state>()` is rejected by name at compile
  time (field-class assertion) with elaboration and driver
  backstops. A public `Const::from_cfg(v)` was considered and
  rejected: as a plain function of `T` it would be a forgeable
  constructor, and the guarantee would rest on convention.
- **Literals, const generics, const items**: `const_lit!(expr)`
  evaluates `expr` in an inline `const` block, so rustc itself
  rejects a runtime value. `const_lit!(self.x)` is rejected by
  name in checked bodies, naming the accessor spelling.
  `Const::TRUE` / `Const::FALSE` are the bool literals.
- **Operations on `Const` values**: arithmetic (`+ - * / %`,
  unary `-`), bitwise (`& | ^ !`, bool logic included), shifts by
  a `Const` amount, and comparisons (`== != < <= > >=`, `Const`
  against `Const` only) yield `Const` values. Integer ops cover
  the plain integer types; `Const<Bits<N>>` ops wrap modulo 2^N
  and its views (`slice`/`zext`/`sext`/`concat`/`to_u64`) stay
  `Const`. Checked casts `as_usize()` / `as_u64()` / `as_i64()`
  fault by name out of range. A `#[cl_pure]` helper taking and
  returning `Const<T>` is automatically const-propagating.

**Extraction is explicit and one-way [Q4].** `.get()` yields the
plain `T`; there is no `Deref` and no way back. The noise is the
point: every const-to-runtime crossing is visible at its site.

**`Const` fields are deferred [Q5].** There is no `#[state] x:
Const<T>` frozen-state field class; config (plain) fields are the
storage, and `Const<T>` is the value type that flows from them.
(Holding a `Const<T>` value in a plain field is ordinary config
storage; its accessor returns it directly, and it traces as a
config leaf, §9.1.)

**Overflow pinning applies identically.** Plain-integer `Const`
arithmetic faults on overflow in every profile (implemented as
`checked_*` plus a named fault, so the semantics do not depend on
the consuming crate's profile pin); wrapping is spelled
`wrapping_*` / `saturating_*` / `checked_*` (`checked_*` returns
`Option<Const<T>>`), and `Const<Bits<N>>` arithmetic wraps by
definition, as `Bits<N>` does.

**Summary treatment: const reads are non-touching (§4).** A
`self.cfg_<field>()` read charges a *const read* in the derived
summary and nothing else — no schedule edge, no parallel
touch-set entry, no field-read charge — because the value is
fixed at elaboration. (Plain-field reads already resolved to
nothing; the const-read part makes the guarantee explicit and
checked: naming a non-plain field is a named error, never a
silent charge against simulation-time data.)

**Enforcement.** rustc types at topology sites and signatures;
the macro layer rejects spelled mints (`Const::from_cfg`,
`Const::from`, `Const::literal`, the hidden mint primitive) in
checked bodies by name; the rustc driver rejects a mint call in
checked code — including macro-unchecked local code it recurses
into (trait/`Clone`/`Drop` impls) — whose argument is neither a
compile-time constant nor a direct plain-field read, so a runtime
value cannot be laundered through unchecked code. SV lowering
folds `Const` values (config localparams, §11 item 1) and the
formal layer encodes them as the config constants they are; the
late named topology error (§3) remains as backstop for
un-annotated sites.

### Probe layers — declared observation points **[ruled Q6–Q9, 2026-12-22; force/release Q7 follow-up; stateful probes + probe payload 2026-12-29]**

A probe is a separate component field, in one of three
forms: computed (Q6, below), `rw` force/release (Q7), or
stateful accumulator (both below). Probe *payload* values
(`ProbeVal<T>`, last subsection) are the fourth form: not
a `#[probe]` field but a tag type riding inside ordinary
data. A computed probe:

```rust
#[probe(layer = "debug", expr = self.pc + self.base)]
pub pc_probe: Probe<u64>,
```

The expression is evaluated **end-of-tick** — after COMMIT +
ONCE settle, the same point waveform sampling uses (§9.1) — so
it reads settled state, final slot/next versions, and config
values. It must be total at that point (guard slot peeks with
`valid()`, as in an action). Sampling runs on reset ticks too,
after reset. A probe field is never a `cl_new` parameter; a
computed probe carries no default, `layer` and `expr` are
both required, the field type must be `Probe<T: Copy>`, and
a missing piece is a named macro error.

**`Probe<T>` is not `T`.** No arithmetic, no `Deref`, no
extraction in checked code: reading, writing, or method-calling
a probe field inside an action, callee, guard, or pure helper
is a named error at every enforcement layer — macro field-class
assertion for spelled touches, elaboration summary backstop,
and the rustc driver (type-based place walk, so alias-hidden
and nested forms reject; probe accessor calls reject likewise).
The generated evaluator is itself checked code, so a probe expr
may not read another probe, including itself. Observation can
therefore never feed design logic, change scheduling, or enter
a parallel touch set: probes are sinks with no summary charge.

**Layers are flat strings [Q9]** (ASCII alphanumeric, `_`,
`-`), collected in a design-level registry
(`Sim::layers()`, snapshot `layers`). Layers are enabled by
default; `Sim::set_layer(name, on)` toggles end-of-tick
sampling (computed/`rw`) and `probe!(..)` updates (stateful)
for the whole layer — disabling removes the
expression-evaluation/update cost and leaves handle values
stale/retained, not cleared. Naming an undeclared layer is a named error listing
the registry. There is no layer tree in v1.

**Testbench access** is a typed handle:
`sim.probe::<T>("fetch.pc_probe") -> ProbeHandle<T>`, path =
FST/snapshot scope path + field name; a missing path or type
mismatch is a named error listing the declared probes.
`handle.sample()` returns the last sampled value (`None`
before the first tick with the layer enabled; a stateful
probe always samples `Some(current)`). Obtaining or
sampling a handle never disturbs scheduling.

**SV policy is per layer at emission [Q8]**, never in the
component: `EmitConfig::probe_layer(layer, policy)` /
`DesignConfig::probe_layer`. `Strip` is the default — stripped
probes emit nothing and the SV is identical to the same
component without probes. A stateful probe always strips,
whatever the layer policy — there is no SV storage to
observe. `Ports` emits an observation output
port `probe_<field>` driven combinationally by the computed
expression over the settled field versions at the end of the
ONCE comb. `Bind` emits the same signal as an internal wire
plus a `<module>_probe_<layer>` bind module observing it.
Naming an undeclared layer in the policy is a named emission
error; ports/bind on a blackbox component is a named error
(the expression cannot lower over an external body). An `rw`
probe under ports/bind observes its target's settled payload
version (stale payload register while a slot/next is invalid
or Poison uninit, where the CL handle samples `None`); force
itself emits **no SV force input** — it is a CL-sim testbench
action with no synthesis meaning (named exclusion; an SV
testbench that needs it forces the target register
hierarchically). In
hierarchy emission the policy applies to every instance;
probe ports on a leaf module are left unconnected by the
wrapper (observation is opt-in at the boundary that wants it).

**Formal/FST/KDB.** Probes are excluded from the formal
transition system — no state variable; a computed probe
additionally becomes a derived property leaf
(probe-in-assertion), while `rw` and stateful probes get
no leaf and referencing one in a body, contract, or
property is a named refusal. `rw` force is
likewise not modeled as a formal input: proofs are stated
under no-force (named exclusion), and proofs do not cover
stateful-probe update faults (the update strips). Probe
fields are not FST
signals: the design signals they compute from trace as
themselves, and the probe value is observable via the handle;
a forced value traces under its target's own FST signal name
(`fetch.pc[63:0]`, slot valid/payload leaves), with no probe
signal added. The design snapshot exports probes (path, layer,
type, value leaves in §9.1 leaf layout, `rw` target path,
stateful `state` marker) and
the layer registry; the KDB listing names probe fields with
their layer, `rw` target, or `state` marker, while KDB
signals remain exactly the FST signal set.

**Force/release [Q7].** An `rw` probe names one storage
field instead of a computed expression:

```rust
#[probe(rw, layer = "debug", target = self.pc)]
pub pc_force: Probe<u64>,
```

A computed expression is not invertible, so `rw` + `expr` is a
named macro error, as are `target` without `rw` and `rw`
without `target`. The target must be a direct place —
`self.<field>` or `self.<field>[<literal index>]` — naming a
`#[state]` field (`T` or `Poison<T>`), a `#[pending]`
`Pending<T>` slot, or a `#[next]` `Next<T>` field whose
payload type is spelled exactly as the probe's `Probe<T>`
inner type. Plain (config) fields reject (config storage
feeds `Const`/topology), as do caller/probe fields,
`PendingBatch` (occupancy has no single-value force in v1),
unknown fields, and two `rw` probes targeting one storage
field in a component (one force owner). Sampling an `rw`
probe reads the target end-of-tick: `Some(value)` for state,
payload-while-valid for slot/next and value-while-init for
Poison, `None` while invalid/uninit.

`handle.force(v)` / `handle.release()` are serial testbench
actions **between ticks** (error injection; the RAL-backdoor
consumer). `force(v)` writes the target storage immediately —
the handle samples `v` at once — and the force is **held**:
reapplied at every tick boundary while held, after COMMIT and
before ONCE for state/pending targets (so auto-commit and
commit blocks cannot overwrite it before ONCE reads it; a
pending force sets valid+payload, bypassing the
set-on-valid-unconsumed fault, and re-injects each tick until
consumed-and-released) and at end of ONCE for `#[next]`
targets (overriding the design's next write, so the forced
value auto-commits). Re-forcing replaces the held value.
`release()` stops reapplying and leaves the target at its
last forced value — no restore; design writes proceed from
the next tick. A reset tick clears every held force (error
injection does not persist across reinitialization).
`handle.forced()` / `is_rw()` / `target()` query the held
state. Named errors: forcing or releasing a read-only probe,
forcing while the probe's layer is disabled, disabling a
layer with a held force (release first), and force/release
during a tick — inside an action, callee, guard, pure helper,
or tick closure (checked code cannot name the handle at all:
the macro/elaboration/driver read ban covers `force`/
`release` accessor calls). Force creates no schedule/RAW
edge and no parallel touch-set entry: application is serial
at the tick boundary, outside the DAG and parallel batches.
There is still no resolve direction (driving design data
from a probe value in checked code) — the read ban above is
exactly that exclusion; force is testbench-only.

**Stateful probes (accumulators).** A computed probe cannot
accumulate — perf/debug counters, peaks, and histograms need
state that only observation owns. A stateful probe is that
state, declared with a default instead of an expression:

```rust
#[probe(state, layer = "perf", default = 0)]
pub cycles: ProbeState<u64>,
#[probe(state, layer = "perf", default = 0)]
pub peak: ProbeState<u64>,
```

`state` + `default` are both required and exclusive:
`state` with `expr`/`rw`/`target`, and `default` without
`state`, are named macro errors; the field type must be
`ProbeState<T: Copy>` (a computed/`rw` probe spelled
`ProbeState<T>`, or a stateful probe spelled `Probe<T>`,
likewise refuses). The default is a pure expression checked
like a state default. The value starts at the default, and a
reset tick restores the default unconditionally — including
while the layer is disabled: reinitialization restarts the
accumulator, the toggle gates updates, not reset.

Design code is **write-only**, through the `probe!` macro
(the `ghost!` form, §12 Tier 2) at a schedule point —
`#[callee]`, `#[once]`, or `#[commit]`, under the enclosing
control flow:

```rust
probe!(self.cycles += 1);
probe!(self.peak = self.peak.max(v));
```

Ops are `=`, `+=`, `-=`, `*=`; any other form or op is a
named refusal, as is `probe!` in a pure helper, guard, or
latency compute. The RHS is pure (interface/slot effects,
macros, and assignments refuse by name, as in `ghost!`) and
may read state/pending/next/plain fields as sink reads; it
may spell the target field itself for the current value
(the max form above), but reading a computed probe, another
stateful probe, a ghost field, a caller, or a handle field
in the RHS refuses by name. Any other touch of the field in
checked code — read, write, method call, control read — is
the probe read ban above, at every enforcement layer (macro
field-class assertion, elaboration backstop, rustc driver;
the driver's one exemption is the update expansion's own
field projection, with accessor reads still rejecting).
Updates charge no schedule/RAW/parallel touch: the
accumulator is a sink, like a probe expression and ghost
state, so it can never feed design logic or scheduling.
Overflow follows the ordinary arithmetic semantics of the
update op (the §1 overflow pinning applies to the RHS and
the compound op alike; spell `wrapping_*`/`saturating_*`
in the `=` form where wrap/saturate is intended).

**Layer toggle skips updates whole.** With the layer
disabled, a `probe!(..)` update does not execute and its
RHS is not evaluated — disabling a perf layer removes the
accumulation cost entirely, not just the sampling. The
accumulated value is retained while disabled and updates
resume from it on re-enable.

**Testbench access** is the same handle plus borrow:
`sim.probe::<T>("perf.cycles")` with `handle.is_state()`,
`handle.sample()` always `Some(current)` (the accumulator
exists before the first tick), or
`handle_component.borrow().cycles.get()` (`.sample()` for
the `Option` form). `force`/`release` on a stateful probe
are named errors — it has no storage target; force the
underlying storage through an `rw` probe instead.

**Exclusions.** SV: always strip (above), `probe!(..)`
statements strip with the field, and emission is
byte-identical to the same component without the
accumulator and its updates, under every layer policy.
Formal: no state variable, no derived leaf, no obligation;
updates strip and reading the accumulator in a body,
contract, or property refuses by name — formal history is
`#[ghost]` (§12), whose updates are encoded. FST/KDB: no
signal; snapshot and KDB listing name it with the `state`
marker (above). The frontend compiled-simulation emitter
refuses `probe!(..)` by name rather than silently dropping
accumulation; the CL simulator is the execution path.


**Probe payload values (`ProbeVal<T>`).** A sequence number
or tag that must ride with data through pending slots,
caller arguments, next/delta payloads, and state — for
testbench correlation only — is a `ProbeVal<T: Copy>`
field inside the payload struct, or a state field itself:

```rust
pub struct TaggedEntry {
    pub data: u64,
    pub tag: ProbeVal<u64>,
}
#[state(default = ProbeVal::new(0))]
pub seq_ctr: ProbeVal<u64>,
#[state(default = [ProbeVal::new(0); 4])]
pub entry_seqnum: [ProbeVal<u64>; 4],
```

The inner value is private. Design (checked) code may
only **write, propagate, and transform** it:
`ProbeVal::new(v)` (also `From<T>` and `Default` when
`T: Default`), copy/move propagation through pending/
caller/next/delta/state, and transform-without-read
`wrapping_add`/`wrapping_sub` (integer `T`, returning
`ProbeVal<T>`) for seqnum offsets. There is no
`PartialEq`/`Ord`, arithmetic operator, `Deref`, or
`Display`, and `Debug` is opaque (`ProbeVal(..)`), so a
derived `Debug` on a containing struct cannot leak the
tag into design-visible formatting. The sole read is
`.probe_value()`, testbench/monitor code only: the name
is banned in checked bodies at the macro scan (actions,
callees, guards, `#[cl_pure]` helpers), in SV/VPP and
formal lowering, and in the rustc driver — a named
"probe payload" error at each layer. (The read is not
spelled `.get()` precisely so the ban can be by name
without breaking `Pending`/`Poison`/`Option` reads.)

**Exclusions.** `ProbeVal<T>` is zero-width everywhere
outside the CL simulator: it packs no bits in SV/VPP
(struct/tuple/array/enum payload layout, ports, and
registers omit it; construction, propagation, and
wrapping transforms lower to no-ops, and arithmetic,
comparison, cast, or branch use is a named error), it
creates no formal state variable or leaf (propagation
and transforms encode as empty leaves; `.probe_value()`
refuses by name), and it contributes no FST/KDB trace
leaf. The surrounding control still exists: a
`Next<ProbeVal<T>>`/`Pending<ProbeVal<T>>` keeps its
valid (and consumed) bits — only the payload is
excluded. Trace exclusion of a containing struct uses
its derived `ClTrace` flattening, as for any payload
type; without the derive the struct keeps the opaque
raw-image trace fallback.

## 2. Phase-typed `self` — the state discipline is a type rule

PyMTL3 enforces the layer discipline with an AST checker
(`cl_checker`, R14–R20). Here it is enforced by what `self` *is* in
each kind of function:

| Function kind | `self` view | May write | May read |
|---|---|---|---|
| `#[callee]` method | `CalleeSelf` | `#[pending]` | `#[state]`, `#[pending]` |
| `#[once]` block | `OnceSelf` | `#[pending]`, `#[next]` | `#[state]`, `#[pending]`, `#[next]` |
| `#[commit]` block | `CommitSelf` | `#[state]`, `#[pending]` (consume only) | all own fields |
| any other `fn` | — | nothing | `#[state]` (pure query) |

Consequences, by construction rather than by checker:

- R14 (each state variable written in exactly one place): a `#[state]`
  field can only be written inside `#[commit]`, and two `#[commit]`
  blocks writing the same field is a compile error.
- R19 (callee methods only buffer to `pending_*`): a callee method
  has no handle with which to write `#[state]`.
- R16/R18 (no interface calls in `@update_ff`): `CommitSelf` has no
  caller-interface fields (§3), so there is nothing to call.
- Cross-component state modification is impossible except through a
  callee method, i.e. through the pending buffer — the Pending Buffer
  pattern is the only pattern the types admit.

### Call restriction — no unexpected effects

A `#[once]`, `#[callee]`, or `#[commit]` body may only:

- access its own component's fields directly (every effect is a
  syntactic field path in the body itself),
- use the built-in slot operations of §1,
- call **caller interfaces** (`#[once]` bodies only; `#[callee]`
  bodies make no interface calls at all, and `CommitSelf` has none
  to call), whose effects enter through the interface's effect
  summary (§3, §4), or
- call **pure functions**: parameters by value or shared reference,
  result by return value, no mutation outside their own locals.
  A helper taking a *shared* reference to a field (`f(&self.req)`)
  charges that field's reads to the caller.
  The one relaxation: a helper taking `&mut` of a *single field*,
  called as `pure::f(&mut self.val_next)` — the field is named at
  the call site, so the effect is visible there, and the helper's
  own derived summary for that field (all six parts, §4) is
  charged to the caller. The field must be writable in the caller's
  phase: `&mut` of a `#[state]` field from a `#[once]` or
  `#[callee]` body is rejected, exactly as a direct write is (§2
  table).

Forbidden: helpers that take the whole phase view (or the whole
component) and write fields behind the call site, and mutable
globals/statics anywhere in component code. Those are effects that
neither the derived-set computation (§4) nor a reader can see at
the call site — "changing a variable unexpectedly." With this
restriction, derivation is a purely local computation over each
body plus interface summaries; there is no helper-shaped hole for
an undeclared dependency to hide in.

**Purity is enforced, not trusted [ruled 2026-12-21].** In
PyMTL3 a helper stops being pure invisibly — closure capture, a
module global, a mutated list argument — and surfaces as
schedule-order dependence. Here, a helper must be
**macro-visible**: either a method on the component (its body is
checked and its summary derived like any action's), or a function
inside a module annotated `#[cl_pure]`, where every function body
in the module is checked: no `static`, no thread-local, no
`unsafe`, no interior-mutability types (`RefCell`, `Cell`, `Rc`,
…) in signatures or locals. A `#[cl_pure]` function takes
parameters by value or shared reference, **or exactly one `&mut`
parameter** — the single-field form above: the call site names
the field (`pure::accumulate(&mut self.val_next, ...)`), the
helper's summary for that field is derived from its checked body
and charged to the caller, and the field must be writable in the
caller's phase. Call sites enforce the **path shape**: a
free-function call inside a body must be spelled `pure::foo(...)`
— any path with a `pure` segment before the final one — or be a
`self.` method. Associated functions (`Msg::decode`) are legal
only from a `#[cl_pure]`-checked impl (an impl block inside a
`#[cl_pure]` module, or itself annotated `#[cl_pure]`), spelled
with the `pure` path segment like any other checked helper
(`pure::Msg::decode(...)`); value constructors are exempt —
`Some`/`Ok`/`Err`, tuple variants (`Cursor::At(idx)`, qualified
`types::Deep::At(idx)`, `Self::At(idx)` in a `#[cl_pure]` impl),
and tuple structs (`Point(x, y)`) — so a payload enum is usable
in either spelling, tuple or struct variant, with payload
expressions checked like struct-literal fields. The exemption is
by spelling (capitalized final segment) at the macro layer; the
driver verifies the resolved target really is a constructor (see
the driver paragraph below), so a capitalized function spelled
like a variant does not launder an unchecked body. A capitalized
associated helper is therefore spelled snake_case
(`pure::Msg::decode`), the convention the constructor spelling
relies on. Any other call target is rejected.
Two further constructor-like forms are legal. A **local
closure** bound by `let f = |x| ..;` (or aliased `let g = f;`,
or called directly `(|x| ..)(v)`) may be called by name: the
body is purity-checked at the definition site (an impure body
rejects even if never called) and its touches charge at each
call site in program order, exactly as if inlined there —
captures of locals and `self` fields included, `FnMut`
mutation of a captured local included. Using the closure as a
value (passing, storing, returning, adapter argument) is
rejected by name: its effects would hide from the derived
summary; spell a `pure::` helper for a callable value.
**`Type::default()`** (zero arguments, any module prefix or
turbofish, primitive spellings, `<T as Default>::default()`)
is plain-data construction like a tuple variant: the derived
value (field defaults recursively, enum `#[default]` variant).
The macro layer admits the spelling; the driver verifies the
resolved impl is derived (or a core plain-data impl) and
rejects a hand-written `impl Default` by name, because
SV/VPP, formal, and frontend lower the derived value only —
a hand-written default with non-derived semantics spells a
`pure::` helper instead.
Payload and state types are plain data — no interior-mutability
fields — so a helper receiving values has no mutation channel
except the globals the module check forbids.

**Fully enforced, syntactically [ruled 2026-12-21: "I want the
pure functionality fully enforced"].** Every `pure::` call —
value-returning included — references the helper's summary
descriptor in generated code, and descriptors reference their own
callees' descriptors transitively, so an unannotated `mod pure`
fails to compile for every form; deliberate circumvention is
closed, not merely visible. The same body rules apply in CL
bodies, guards, component pure methods, and `#[cl_pure]` code:
method calls on plain values are restricted to a documented
whitelist of known-pure operations (arithmetic
`wrapping_*`/`saturating_*`/`checked_*`/`overflowing_*`,
`min`/`max`/`clamp`/`unsigned_abs`/`abs_diff` — not `abs`/`pow`/
`sum`/`product`, whose overflow semantics flip with build profile
(§1) — `len`/`is_empty`, `Option`/`Result`
queries, iterator adapters whose inline closures are checked by
the same rules; mutating container methods only on plain locals,
never on fields) — a payload-type method is an unchecked body
behind a receiver and is rejected. Macro invocations are
whitelisted by name (`assert!` family, `panic!` family — no
`format!`/`vec!`, which materialize heap temporaries, and
temporaries are fixed-size plain data, below) with arguments
checked as expressions; any other macro
can expand to arbitrary code and is rejected. Static/global
access is rejected: method access rooted at a SCREAMING path,
and value paths ending in a lowercase segment (`config::counter`
— a static/function value). A const-like path — ending in a
SCREAMING segment at any depth (`crate::foo::BAR`, `config::MAX`,
`std::f64::consts::PI`, `Self::MAX`, `Foo::<N>::MASK`,
`<Foo<N> as Trait>::MASK`), or in `Type::Variant`
(`types::Deep::Idle` through a module path) — is a value read,
as are field/index/reference accesses rooted at one
(`crate::foo::TABLE[1]`, `crate::foo::CFG.mask`); whether it
resolves to a const or a static is not macro-visible and is
decided by the driver (below), exactly as for a single-segment
SCREAMING name. State defaults keep the stricter syntactic rule
(single-segment, or `Type::Variant`/`Type::CONST`): defaults
evaluate in generated construct/reset code the driver does not
walk.
`#[cl_pure]` modules reject function re-exports
(`pub use std::fs::read;`) and glob imports — only type
re-exports — and reject macro definitions, trait/union/extern
items, and unchecked const initializers. Component fields reject
`dyn`/fn-pointer/`impl Trait`/raw-pointer types, state defaults
are restricted to value construction (no calls or macros in
generated construct/reset code), item declarations inside bodies
are rejected, interior-mutability type names are rejected
anywhere in a body, and unknown attributes on checked items are
rejected (an attribute macro could rewrite the item after
checking; `derive`/`doc`/`cfg`/`allow` and other inert attributes
are whitelisted). Async blocks, `.await`, and `yield` are
rejected. The `#[sched_seed]` permutation hook (§5) remains the
runtime net.

The **syntactic ceiling** — what no syntactic checker can close —
is closed by the rustc driver (`compiler/ratchet-driver`, Route 2
[ruled 2026-12-21: "I prefer route 2"], pinned
nightly-2026-12-22). The macros emit inert markers under
`--cfg ratchet_driver` (`ratchet_cl::component`,
`ratchet_cl::field_state` and siblings, `ratchet_cl::action_once`
and siblings, `ratchet_cl::pure`, `ratchet_cl::descriptor`); the
driver, run as a `RUSTC_WORKSPACE_WRAPPER`
(`compiler/check.sh`), checks after analysis: (1) **storage,
type-resolved** — every marked field's resolved type is walked
transitively (ADT fields, generic arguments, arrays, tuples);
`UnsafeCell` anywhere (the root of RefCell/Cell/Mutex/atomics),
heap-owning alloc types, `dyn`, fn pointers, raw pointers, and
references reject, including alias-hidden
(`type Hidden = RefCell<u64>`) and foreign-struct storage.
Ratchet runtime types are checked by payload arguments only;
`Vec` is allowed only as the frozen
`Vec<Pending|PendingBatch|Next|Caller<...>>` shape. (2) **behavior, MIR-level**
— MIR of every marked action/pure fn is walked, recursing through
the local call graph with trait impls resolved to concrete
instances, so impure `Add`/`==`/index/`Drop`/`Clone` impls and
inherent methods sharing a whitelisted name reject, naming the
impl; static and thread-local references, interior-mutability
operations, indirect calls, and calls to unmarked foreign
functions reject. Const paths are resolved here: a path
resolving to a static rejects naming it, and a const/associated
const whose initializer references a static or thread-local
rejects as an impure const initializer naming both — concrete
consts by evaluating and scanning the value's allocation
provenance, generic-dependent local consts by walking the
initializer MIR at the declaration (nested consts and const-fn
calls included). Recorded ceilings: a foreign generic const and
a generic trait associated const have no walkable initializer
at the use site (concrete instantiations are evaluated and
scanned); const evaluation cannot read mutable state, so a
static reference in the initializer is the only laundering
channel either ceiling can hide. Constructors lower to MIR aggregates, never
calls, so a call resolving to a capitalized function that is not
a marked `#[cl_pure]` helper rejects — the tuple-variant spelling
exempted above cannot answer to a function body
(`core`/`std`/`alloc` whitelisted except
cell/atomic/sync/fs/io/thread/env/process/net/transmute/
raw-pointer writes; Ratchet runtime operations whitelisted by
crate). (3) **temporaries, fixed-size** — every MIR local
declaration type in those same bodies (recursed callees and
closure bodies included, compiler-generated temporaries included)
is walked with the storage rules: an alias-hidden `RefCell` local,
a local struct containing a `Vec`, and a `Vec`/`String` temporary
reject naming the root action and the local type. Reference
locals are allowed without walking the referent — a reference is
itself fixed-size, field access compiles to reference
temporaries, and the referent is checked where it is
materialized (field, value local, or static, the last rejected
by (2)), so a reference cannot launder storage past the checks.
`core`/`std`/`alloc` ADTs (iterator adapters, `Option`/`Result`,
ranges) are checked by generic arguments only — their internals
contain raw pointers and are std's contract — except named
interior-mutability/heap types, which reject outright; user ADTs
(local or foreign) are walked field by field, generic arguments
included; closure captures are walked; `dyn`, raw pointers, and
unsized values reject. `Vec` has no sanctioned temporary shape.
(4) **interface-only access** (§3) — MIR places in checked bodies
may not project through a handle-containing field (alias-hidden
and plain-struct-nested included, foreign-crate components
detected via their `ClComponent` impls), hold a handle/component
value, or take/return wiring in a marked signature, and wiring
types in classified storage reject; construct/bind/testbench code
is unmarked and unchecked. (5) SCREAMING names and `Type::CONST`
are resolved: a static reference in checked MIR rejects, a const
does not. The
stable build is untouched — without the cfg the markers do not
exist — and the driver is an additional check pass, not a
replacement for the syntactic layer. Remaining unenforced even
with the driver: generic type parameters are checked where they
are instantiated into concrete component fields, not at every
monomorphization (likewise a generic helper's `T`-typed
temporaries are checked in generic form; the concrete type is
checked where materialized as a field or value local); unmarked foreign functions reject rather than
being checked in their own crate (run the driver on that crate
too, where its `#[cl_pure]` helpers are marked); `unsafe` code
inside whitelisted `core`/`std` functions is trusted as std's
contract.

## 3. Interfaces — `#[callee]` and caller fields

`CalleeIfcCL` (with `@non_blocking`) becomes a method whose `rdy`
is **derived, not hand-written**:

```
rdy(method) = (every #[pending] slot in the method's derived
               *set-write* set (§4) is currently invalid or
               consumed, excluding slots the body consumes
               before setting)
              ∧ (every batch the body pushes to has room for the
               body's pushes — `len() < N` for the usual one-push
               callee (§1 ruling A))
              ∧ (the method's explicit guard, if any)
```

The formula ranges over **set-writes only**. Derived summaries
distinguish set-writes from consume-writes (§4) and record, per
slot, whether the slot is **freed on every path** before each
set: either a `consume()` of it dominates every set *and* the
explicit guard implies the slot is valid at entry (a dominating
consume of an invalid slot faults, so dominance alone does not
make the method callable), or a `try_consume()` (§1) dominates
every set — after it the slot is invalid-or-consumed on every
path, no guard condition needed. Either form requires the body
to be the slot's unique consumer action (§1); a method that
consumes a slot whose consumer lives elsewhere is rejected by
that rule before `rdy` derivation ever sees it. A method that only *consumes*
a slot (an ack/accept method) is not required to find it
invalid — its readiness is the guard's business — and a method
that frees a slot on every path before setting it is callable
whenever the guard holds; its summary marks that slot
consume-before-set and the formula skips it. The set is a
may-set: a method that sets slot A *or* slot B depending on its
argument requires both invalid-or-consumed. Conservative and
safe, and there is **no escape**: a guard is ANDed with the
derived half, so it can only narrow readiness, never relax it.
A method that needs per-target readiness is split into one
method per target.

The derived half — the half PyMTL3 modelers write by hand, and get
wrong (R20: a guard that forgets to check pending-slot availability
silently loses requests) — is never written again. For a batch the
derived conjunct counts the body's push sites: room for that many
entries (`len() + pushes <= N`), minus the freed-on-every-path
analogue — pushes after a dominating `drain()`/`clear()` (top-level,
including a `for req in self.batch.drain()` header, which executes
once before the body) need only capacity, the drain having emptied
the batch on every path; pushes before the first dominating drain
still need room as found. A conditional drain dominates nothing.
Push sites are counted, not executions (§4's loop rule): a push in
a loop is one site, and the full-batch fault polices executions.
The explicit guard, written with `#[callee(rdy = ...)]`, ranges over
`#[state]`, **pending tests** (`slot.valid()` and
`slot.consumed()`), and **batch occupancy** (`batch.len()`,
`is_empty()`, `is_full()`, `capacity()` — control state, §1 ruling
A) — never payload values or batch entries. Readiness that is a
disjunction over state and pending exists and must be expressible,
e.g. a bypass queue's `deq`, ready when
`count > 0 || push_req.valid()`; and free-capacity readiness is
arithmetic over occupancy, e.g. an allocator whose reservations in
two batches count against free entries:

```rust
#[callee(rdy = self.free_count
               > self.alloc_batch.len() + self.insert_batch.len())]
pub fn alloc(&mut self, req: AllocReq) {
    self.alloc_batch.push(req);   // derived half adds alloc cap
}
```

(spelled with `>` so the guard itself cannot underflow; the
subtraction form `free_count - alloc.len() - insert.len() > 0` is
the same test where the invariant `free_count >= reservations` is
already established). Pending tests and len-tests in the guard join
`rdy`'s read set (§4) with their read kinds, so §5 orders them
against sets, pushes, consumes, and drains like any other read.
`try_call` semantics are unchanged: `rdy` false ⟺ `None`, no side
effects — now including at a batch cap and at free-capacity
exhaustion, which is the point of ruling A.

```rust
impl QueueCL<T, N> {
    #[callee(rdy = self.count < N as u32)]   // explicit guard;
    pub fn enq(&mut self, msg: T) {          // derived half adds:
        self.push_req.set(msg);              //   push_req invalid
    }

    #[callee(rdy = self.count > 0)]
    pub fn deq(&mut self) -> T {
        let v = self.data[self.head as usize];
        self.pop_req.set(());                // pop is buffered, not applied
        v
    }

    #[callee(rdy = self.count > 0)]
    pub fn peek(&self) -> T {               // pure: sets no pending,
        self.data[self.head as usize]        // pending half is `true`
    }
}
```

### Call forms and call semantics

A call through a caller interface (or from the testbench) **returns
immediately and never blocks**. It executes inline at the call site,
in the ONCE phase, in schedule order (§5, §6); a return value is
available to the caller's next statement in the same cycle. There is
no "return when ready": waiting is expressed by retrying in a later
cycle — the ready/valid handshake, not a blocking call. (Blocking
calls exist only at FL level, i.e. plain functions.)

Three forms, for the three things a caller needs to know:

| Form | Meaning |
|---|---|
| `ifc.rdy()` | Pure query: would a call now be accepted? No side effects. |
| `ifc.call(args)` | The transfer. **Requires** `rdy()` true at the call point; `call` evaluates `rdy()` at the call point in simulation and faults if it is false (in the formal layer, a proof obligation). Returns the method's return value. |
| `ifc.try_call(args)` | Atomic test-and-transfer: evaluates `rdy()` at the call point; if true, executes the method and returns `true` / `Some(retval)`; if false, **no side effects** and returns `false` / `None`. |

- The caller knows a call was made **from `try_call`'s return
  value**, locally — PyMTL3 has no equivalent: there, knowledge that
  a transfer happened is only the control flow of having reached
  `s.send(msg)` inside an `if s.send.rdy():` branch, and the test
  can go stale between the test and the call (an earlier call in
  the same block setting the same slot is the common case).
  `try_call` collapses test and transfer into one operation, which
  is what the hardware handshake does.
- `call` is for sites that have established readiness structurally
  (e.g. immediately after a `consume()` freed the slot, or under a
  `rdy()` test with no intervening call). `rdy()` alone is for
  selection: choosing among several *downstream* interfaces
  before committing to one — `try_call` commits, so selection
  must query first. (An arbiter does not poll requesters with
  `rdy()`; requesters call the arbiter's callee interfaces, and
  the arbiter tests its own pending slots' validity, §3 below.)
- Message types are ordinary Rust types: a `struct`/`enum`
  (PyMTL3's `@dataclass` rule R28), `Bits<N>` when the message is
  destined for an RTL boundary, `Option<T>` for optional fields.
  `Type=None` (arbitrary Python object) has no equivalent and is not
  needed: the type is the Rust type.

A `CallerIfcCL` is a field holding the callee interface of another
component. Connection is made in `construct` with `bind`, which
forwards calls and guards (PyMTL3's `//=` on interfaces):

```rust
pub struct Top {
    queue: QueueCL<Msg, 4>,
    #[caller] recv: Caller<EnqIfc<Msg>>,   // Top's own callee, forwarded
    #[caller] send: Caller<DeqIfc<Msg>>,   // calls out to a downstream callee
}

impl Top {
    pub fn construct() -> Self {
        let queue = QueueCL::construct();
        bind(recv, queue.enq);            // calls to Top.recv land in queue.enq
        ..
    }
}
```

A `Caller<I>` type carries interface `I`'s effect summary (the
`#[pending]`/`#[next]` fields a call may read/write); `bind` checks
it against the target method's derived set (§4). `bind` is
elaboration-time wiring: whether a bind exists at all is config
(§3 "Topology is config" — conditional wiring and optional
children), and a bind targeting an absent optional child is an
error naming that child, not a tied-off connection.

An **interface type** (`EnqIfc<T>`, `DeqIfc<T>`, …) is a named
declaration listing method signatures — names, argument and return
types, which methods carry guards, and each method's visibility
class (§1) for the slots it sets. A component provides an
interface by defining matching `#[callee]` methods; a `Caller<I>`
may be bound to any component providing `I`. The declaration is
the contract a caller is compiled against. Effect summaries
materialize at `bind`: an interface declaration can only carry an
abstract shape (it cannot name the target's `#[pending]` fields,
which are the target's own), so `bind` computes the target's
derived summary (§4) and checks **declared ⊇ derived** — the
declaration must cover everything the target may do; a target
whose derived summary exceeds the declaration is a `bind` error.
Scheduling then uses the derived summary (the tighter one).

### API/impl split — named interface contracts **[ruled Q1/Q2/Q3, 2026-12-22]**

An interface is a named trait declaring callee signatures plus a
**per-method summary bound** (Q2 — bounds are per method over the
derived summary parts, not a footprint class):

```rust
#[cl_interface]
pub trait QueueIfc<T> {
    #[callee(vis = bypass, sets = 1, consumes = 0, calls = 0, writes = 1)]
    fn enq(&mut self, msg: T);
    #[callee(sets = 2, consumes = 0, calls = 0)]
    fn deq(&mut self) -> T;
    #[callee(sets = 0, consumes = 0, calls = 0, writes = 0)]
    fn peek(&self) -> T;
}
```

Bound keys: `vis` (strongest visibility class allowed; `pipe`
rejects a bypass impl, `bypass` admits either), `sets`,
`consumes`, `payload`, `valid`, `peeks`, `consumed`, `control`,
`pushes`, `gets`, `takes`, `field_reads`, `field_writes`, `calls`,
and the totals `reads` / `writes`. Counts are over syntactic
summary entries (§4 may-set: setting slot A or slot B counts 2).
An omitted part is unbounded. The bound cannot name the impl's
fields — it bounds the *shape* of the effect, which is what a
caller compiled against the contract may rely on; scheduling still
uses the impl's derived summary (the tighter one), never the bound.

A component declares it implements the interface on its impl block,
`#[cl_impl(implements = QueueIfc<T>)]`: the macro generates the
trait-impl shim forwarding every `#[callee]` method (signatures
rustc-checked against the contract) and records the contracts at
registration. Elaboration then checks, for every declared
interface method, that the component has that `#[callee]` method
and its derived summary refines the bound — bound or not, whether
or not any caller is bound through the contract. A violation is a
named elaboration error (`bind: PipeQueueCL.enq summary exceeds
QueueIfc.enq contract (set-writes=2, contract allows 1)`). The
component-side spelling `#[cl_component(implements = QueueIfc<T>)]`
records the same contracts without generating the shim, for an
interface declaring a subset of the component's callees (trait
impl written manually); both spellings may appear.

The contract-typed caller field (Q3, additive — signature
`Caller<A, R>` is unchanged and ported models compile as before)
is `#[caller] enq: ContractCaller<QueueIfcEnq<T>>` (marker type per
method, aliased `queue_ifc::Enq<T>`). The marker fixes the
argument/return types and the bound; `bind_contract` checks the
method name and bound at bind time and elaboration re-checks
against the registered summary.

Selection is **elaboration-time only** (Q1): a plain config value in `construct`
picks the impl component (stdlib pattern: a `QueueBackend` enum),
and the elaborated design contains exactly the chosen impl — SV
emission emits the chosen impl only, resolving a contract caller's
arg/ret types from the interface declaration in the source set
(absent declaration is a named emission error, never a guessed
width). Post-elaboration selection (InstanceChoice-style define
choice among elaborated cases) is **rejected**: it would break
topology-is-config — the elaborated design would no longer be a
function of elaboration parameters alone, and schedule/formal/FST/KDB would become
per-case. Synthesis-time IP swap is served by blackbox + elaboration
selection. Formal encoding treats a contract caller as
`Caller<Arg, Ret>`; the bound is the assume/guarantee boundary
checked at elaboration, not re-proved. The design snapshot records
declared contracts per component and per bound caller field, so
KDB/docs can name the interface an instance implements.

### Interface-only subcomponent access **[ruled 2026-12-22]**

A component reaches its subcomponents **only through interfaces**.
In an action body (`#[callee]`, `#[once]`, `#[commit]`, a guard, or
a component pure method called from one), the only legal child
interaction is `call`/`try_call`/`rdy` through a `#[caller]` field
(indexed caller arrays included; a caller array's `len()` shape
read is elaboration-time shape, not access). Everything else that
touches a child is rejected, naming the field and the legal
alternative:

- reading, writing, cloning, indexing, or measuring a
  `CompHandle` field or handle container (`[CompHandle<T>; N]`,
  frozen `Vec<CompHandle<T>>`, `Option<CompHandle<T>>`), including
  `.borrow()`/`.borrow_mut()`/`.id()` on it;
- reaching a child by path through a plain struct that contains a
  handle or an embedded component (`self.wrap.child.…`), or
  reading an embedded component's fields directly;
- touching a `#[caller]` field other than through the call forms
  (clone, `.inner`, `.is_bound()`, passing it to a helper), and
  calling `call`/`try_call`/`rdy` through any field that is not a
  `#[caller]` field;
- laundering access through a helper: `pure::f(&mut self.child)`,
  `pure::f(&self.send)`, a checked helper taking or returning a
  handle/caller/method reference, a callee argument or return type
  carrying wiring, or naming `CompHandle`/`Caller`/`MethodRef`
  anywhere in an action signature, body, or guard. Wiring is
  construct-time only, never message payload: a handle/interface
  type in `#[state]`/`#[pending]`/`#[next]` storage, in a caller
  interface's argument/return type, or a plain (unregistered)
  `Caller` field is likewise rejected at the definition.

Why: a parent reading a child's field inside an action is an
undeclared cross-component dependency the derived schedule (§4, §5)
cannot see. Interface calls carry derived summaries, so every
dependency is in the schedule DAG.

Exemptions are exactly the construct-time and testbench forms:
construct/wiring code (`construct`, `bind` — including forwarding
a child's callee upward through the parent's own `#[caller]`
field — registration, trace naming via `sim.add_named`) may touch
handles; testbench code may `borrow()` component internals
directly for checking and observability (§9); and merely *holding*
handles in a component whose `#[cl_impl]` is empty (the top-level
composition shape) or whose actions never touch them is legal —
only action-body access is banned. There is no observability
exemption inside actions: a parent that needs a child's counter
adds a **query callee** on the child (a `#[callee]` that sets no
pending and returns the value) and calls it through a `#[caller]`
field, so the read is a scheduled interface call; the FST trace
(§9.1) covers dump-style observability.

Enforcement is layered, like purity (§2). The macro layer rejects
the spelled forms at compile time: `#[cl_component]` emits a
per-field class constant and `#[cl_impl]` emits a const assertion
per field-touch form (non-interface touch, shape read, call form)
in body and guard, plus syntactic rejection of wiring type names
in signatures/bodies/guards/helpers and of `.borrow()`-family
methods; for a generic component the assertion evaluates when the
method or its registration is instantiated. Elaboration is the
backstop for alias-hidden direct handle fields (the registration
probe sees the handle value whatever its type spelling, containers
probed elementwise) and for any summary that reaches elaboration
without the assertion evaluating: an action/callee/guard summary
touching a handle-containing field, or a `#[caller]` field other
than through the call forms or a shape read, is an elaboration
error. The rustc driver is the resolved-type backstop for what
neither can classify: alias-hidden handles, handles or components
nested inside plain structs (foreign-crate components included,
detected via their `ClComponent` impls), wiring in classified
storage, and wiring in marked action/pure signatures — checked
over MIR places in checked bodies, recursed local callees and
closures included. Construct/bind/testbench code is unmarked and
unchecked by all three layers, as ruled.

### Unique call site — arbitration is explicit

**Each callee method of each component instance has exactly one
calling action in the entire hierarchy**: one `#[once]` block, or
the testbench. Within that action the method may be called any
number of times (program order and per-call `rdy` govern, §3);
across actions, never. `bind` aliases collapse — a forwarded
callee inherits its forwarder's call site as its one site — and a
helper containing an interface call may itself be called from
only one action. Elaboration checks the call graph and rejects a
method with two calling actions, naming both.

Consequences:

- No interface is ever contended, so the schedule needs no
  arbitration semantics and §5's invariance has no exceptions.
  A method's effects enter exactly one action's derived summary.
- Where several requesters need one service, the designer inserts
  an explicit **arbiter component**: one callee interface per
  requester (each uniquely called by its requester), and one
  `#[once]` block that selects a requester and makes the single
  downstream call. The policy — fixed priority, round-robin (a
  `#[state]` field), weighted, grant-locking — is ordinary,
  visible, testable code, not a scheduler property. A stdlib
  `ArbiterCL` provides the common policies.
- In an `order` assertion (§5), `M(x)` denotes the unique action
  containing x's call site — well-defined only because of this
  rule.

### Interface arrays and indexed families

Const generics and plain config values are **elaboration-time
constants**: supplied when the program starts, frozen before the
first tick. Structure is built from them freely, and what cannot
happen is a structure that resizes from a value computed during
simulation.

- **Caller arrays**: `#[caller] send: [Caller<I>; N]`, bound
  in a `construct` loop (`bind(send[i], ports[i].enq)`). A call
  site may index an array with a *dynamic* index
  (`send[idx].try_call(..)`): all elements share one interface
  type and summary shape, so the site contributes that summary
  once, and per-slot sequencing applies per instance at run
  time. Unique call site is per method *per instance*; the one
  textual site serves all instances.
- **Indexed callee families**: one component may provide a
  family `recv[i]`, `i in 0..N` — an array of callee entries
  on one component, each a distinct method identity with its own
  unique call site and its own slots (`pending.req[i]`). `bind`
  takes a **bind-time index** (`bind(req[i], arb.recv_at(i))`);
  since the index is an elaboration constant at the binding,
  derivation keeps per-element precision (no §4 widening —
  widening applies to dynamic indices inside a body). This is
  what multi-port components and `ArbiterCL` (one `recv[i]` per
  requester) are built from. A family carries **one `vis` class
  for all entries [ruled 2026-12-21]** — a differently-timed
  port is a separate named method outside the family. Per-index
  classes (declared on the slot array, checked at `bind`,
  required uniform across dynamically indexed caller arrays)
  are a recorded future extension, not in this version.
- Arrays of components are the composition form of the same
  idea (`[QueueCL::construct(cfg); N]`, PyMTL3's
  `[CalleeIfcCL(..) for _ in range(n)]`).

### Topology is config **[both ruled (a), 2026-12-22]**

Which instances exist and how they are wired is part of the
configuration, decided at elaboration exactly as sizes are (§1):
`cfg` values and const generics are elaboration constants, and
the elaborated design — instance tree, binds, schedule — is a
function of them alone. Nothing about topology may depend on a
value computed during simulation, and no elaborated design
carries runtime machinery for a topology it does not have. Two
rulings state this for the two spellings that could suggest
otherwise:

- **`Option<CompHandle<T>>` is design-time specialization.**
  A child held in an `Option<CompHandle<T>>` field either exists
  in the elaborated design (`Some(handle)`, an ordinary child)
  or does not exist at all (`None`): the absent child, its
  binds, and its interfaces are simply not in the design — no
  instance, no ports, no tied-off ready/valid stub, no runtime
  presence bit. Presence is decided in `construct` from
  elaboration constants (a const generic, a `cfg` field, a const
  local), so two configs of one component — child present vs
  absent — are **two different designs**, elaborated, scheduled,
  and (under §11 item 1) emitted separately, exactly as two
  sizes of a `cfg`-sized array are. A caller site or `bind`
  whose target is the absent child is an **elaboration/emission
  error naming the absent child**: the site calls into a
  component this config does not contain, and the fix is in the
  config or the wiring (make the caller/bind conditional on the
  same elaboration constant, or instantiate the child), never a
  runtime tie-off that silently drops or stalls the call. A
  caller field that is merely unbound in a config is not this
  case — unbound means external (§3, §11 item 1), and it is the
  designer's `bind`, not the field's existence, that targets a
  child.
- **Conditional wiring takes an elaboration-constant condition
  only.** `bind`, instance creation (`sim.add`/`add_named`), and
  optional-child presence inside `construct` may be guarded by
  a condition the elaborator can evaluate — a const generic, a
  `cfg` value, a const local, or a constant expression over
  them — and only the taken branch is elaborated: instances
  created in the untaken branch do not exist, binds in the
  untaken branch do not exist. A condition that is **not** an
  elaboration constant guarding wiring is a **spec-stated named
  error** — the error names the site and states the
  elaboration-constant requirement. This is ruled spec, not an
  implementation hole: there is no semantics to fill in later,
  because a data-dependent topology has no elaborated design to
  schedule or emit. (The same applies to wiring under a
  data-dependent loop; loops over elaboration-constant ranges
  unroll, as caller-array binds already do.)
- **The `Const<T>` spelling (§1).** The topology helpers take the
  condition/count as `Const<bool>` / `Const<usize>`, so the
  elaboration-constant requirement is a rustc type rule at the
  site: `sim.add_if(cond, || Child::construct(..))` and
  `sim.add_named_if(name, cond, make)` create the optional child
  (the creating closure runs only in the present config; the
  result is the `Option<CompHandle<T>>` value), `present_if(cond,
  make)` is the same presence selection over an already-spelled
  creation, `bind_if(cond, || bind(..))` guards wiring, and
  `sim.add_count(count, |i| Child::construct(..))` replicates by
  an elaboration-constant count. Mint the condition from a config
  field (`top.cfg_enable()`, after `cl_new` has stored the config)
  or a const generic (`const_lit!(ENABLE != 0)`); the existing
  `if`-guarded spelling keeps working unchanged. Bind the
  condition to a local before `bind_if` when it is read through a
  handle borrow, so the borrow temporary does not live across the
  wiring closure.


### Latency units — `#[latency(N, pipelined|multicycle)]`

A pure compute method annotated with a latency contract
becomes a ready/valid unit; the annotation is the only
latency-changing surface, and only annotated sites change
latency. Unannotated code stays cycle-exact combinational.

```rust
#[cl_impl]
impl FpuCL {
    #[latency(10, pipelined)]   // accept every cycle, resp +10
    pub fn div(&self, a: f64, b: f64) -> f64 { a / b }
    #[latency(20, multicycle)]  // busy 20 cycles, one at a time
    pub fn sqrt(&self, a: f64) -> f64 { a.sqrt() }
}
```

Caller side is a `#[caller]` field of type
`LatencyCaller<A, R>` (multi-argument compute packs `A` as a
tuple), bound with `bind_latency(&mut caller, &comp,
FpuCL::div_ref())`:

- `rdy()` — accept ready: pipelined = queue not full
  (capacity `N + 1` including the held response), multicycle
  = idle (no request in flight, response consumed).
- `call(args)` / `try_call(args)` — accept; `call` faults
  when `rdy()` is false, `try_call` is atomic (`None`, no
  side effects). Compute is evaluated at the accept cycle
  against state as of accept; the result is enqueued.
- `resp_valid()` — true exactly `N` cycles after accept
  (accept cycle `t`, valid during `t + N`), in accept order
  for pipelined; held until consumed.
- `resp()` — consume the held response; faults when not
  `resp_valid()`. `try_resp()` is the atomic form.

Simulation advance is at the tick boundary (end of ONCE,
serial, outside the schedule DAG — the probe-force point),
so latency is exact regardless of schedule position. A
reset tick clears in-flight requests. Summary integration:
accept writes and resp reads/writes a synthetic queue-state
field (`__latency_<method>`), ordering issue/collect
actions; resp forms are not calling actions for
unique-call-site (the accept action owns the unit, collect
may be a different action). The method record and design
snapshot carry the `LatencyInfo` contract.

Named errors: latency `0`, missing/non-literal cycle count,
missing or unknown variant, `#[latency]` combined with
`#[callee]`/`#[once]`/`#[commit]`, `&mut self` compute,
unit return, compute body writing fields or touching
pending/next/caller storage, `#[latency]` outside
`#[cl_impl]`, `resp_valid()`/`resp()` bound to a
non-latency method (elaboration), resp before valid and
accept while not ready (simulation faults).

SV emission rewrites the unit to queue state (data/countdown
arrays, head/tail/count), accept/resp pending slots, and a
commit advance — DelayPipe-equivalent registers for
pipelined, busy counter for multicycle — with accept,
`<m>_resp_valid`, and `<m>_resp` ready/valid port groups;
latency-exact against CL. A non-synth compute body (float)
refuses by name by default: an exact-contract stdlib unit
(FpDivSqrtCL f32 28 / f64 57 cycles multicycle) is
substituted through the autosynth registry, and a contract
no stdlib unit meets emits a NON-SYNTHESIZABLE simulation
model (same cycle contract/function, Verilog real
arithmetic at accept, packed f64 ports/storage) only under
the explicit `EmitConfig::latency_sim_model(true)` opt-in,
flagged in the module header/note; the latency
queue/countdown itself emits exactly either way.
Formal encoding of the queue/countdown contract is a named
exclusion (no same-cycle approximation); compute contracts
(`#[requires]`/`#[ensures]`) remain pure-function contracts.

## 4. `#[once]` — the `@update_once` equivalent

```rust
#[once]
pub fn up_count(&mut self) {
    if self.push_req.valid() && !self.pop_req.valid() {
        self.count_next = self.count + 1;   // via the #[next] pair of count
    }
}
// derived summary: reads {pending.push_req, pending.pop_req},
//                  next-writes {next.count_next}
```

Caution **[added 2026-12-21, found by the MVP build]**: this
shape composes only when the slots it tests are `vis = bypass`.
Under `vis = pipe`, a reader of `push_req.valid()` is sequenced
*before* the setting action, so `up_count` sees the previous
cycle's validity and cannot count the same-cycle push. The
stdlib queues therefore maintain `count` in `#[commit]`, where
the consumed slots are visible directly; a `#[once]` count block
is for bypass-class hand-offs.

- A `#[once]` block runs **exactly once per cycle**, in the once phase
  (§6). It may call caller interfaces and callee methods of other
  components; the call executes inline at the call site.
- Pure combinational CL logic (PyMTL3's "CL pure-comb template") is a
  `#[once]` block, or simply a callee method with no `#[pending]`
  write. There is no `@update` at CL level.
- **Access sets are derived, not declared.** The elaborator computes
  each action's **derived summary** over `#[pending]`/`#[next]`
  fields from its typed body: field accesses through the phase-typed
  `self` view (§2) are static field paths, and the call restriction
  (§2) guarantees every effect is visible in the body or enters
  through an interface summary — so the sets are exact by
  construction, from a purely local computation. A summary has six
  parts: *reads*, *set-writes*, *consume-writes*, *payload-writes*
  (§1), *next-writes*, and *next-takes* (§1); and per pending slot
  it marks *consume-before-set* (§3) — the slot is freed on every
  path before each set. Batch operations charge the analogues
  (§1 ruling A): `push` a set-write (plus a per-site push count for
  the derived-`rdy` capacity conjunct, §3), `drain`/`clear` a
  consume-write, entry access a payload read. Reads are split
  **by kind** — *valid-tests*, *peeks* (payload reads),
  *consumed-tests*, and *len-tests* (batch occupancy, control
  reads) — because §5's observable pairs are stated over kinds: a
  consumed-test observes the consume, a peek observes a
  payload-write (and, on a batch, the drain/clear that empties
  the entries it reads), a valid-test observes neither, and a
  len-test observes both push and drain (occupancy changes under
  each, unlike validity under consume). The distinctions matter:
  derived `rdy` (§3) ranges over set-writes minus
  consume-before-set slots, while the schedule (§5) uses all six
  parts. Rules:
  - An indexed access (`pending.ops[tid]`) widens to the whole
    field. This is deliberately conservative: two blocks setting
    `pending.ops[tid]` at provably disjoint indices are rejected
    as two sets of one slot (§5), and two actions consuming
    disjoint elements are likewise rejected by the
    unique-consumer rule (§1) over the widened field.
    **[Ruled 2026-12-21: widening stays; no index reasoning in
    the elaborator.]** The sanctioned shape for per-thread (or
    per-port) pending state is an array of *components*, one per
    thread, each with its own slot fields — disjointness by
    construction, summaries exact per instance, as the indexed
    callee family (§3) already does on the interface side. A
    shared slot array remains legal where one action owns all
    elements. The rejection is the price of not tracking
    indices, and it is a rejection, never a mis-schedule;
    index-aware summaries can be added later without
    invalidating models written this way.
  - A single-field helper (`f(&mut self.val_next)`, §2) charges
    that field to the caller at the call site, in the parts the
    helper's own summary uses. A helper taking a shared reference
    to a field charges reads. Pure helpers contribute nothing.
  - Operations executed in a loop inside one body are one
    occurrence in the body's sequence (§5); how many times they
    execute is a run-time matter, policed by the valid-bit
    assertions (§1), not by the summary.
  - A **call site** inside a body contributes the callee interface's
    effect summary to the containing action's summary, plus — for
    `rdy()` and `try_call` — the guard's reads (below). `try_call`'s
    writes are may-writes: they happen only on acceptance. Call
    sites are not separate schedule entries; they execute inside
    the containing block's schedule slot (§5).
  - The read set of a `rdy` evaluation (`M(x.rdy)`, and the guard
    evaluation inside `try_call`) is the explicit guard's reads
    (state reads, pending-validity tests, and batch len-tests, §3)
    **union the validity and consumed state of every slot in x's
    set-write set, and the occupancy of every batch it pushes to**
    — the derived pending half of `rdy` (§3) is a real read, and
    §5 orders other actions against it.
  - A body that reaches `#[pending]`/`#[next]` storage through raw
    pointers or `unsafe`, bypassing the phase view, forfeits
    derivation: it is rejected, unless it carries a declared set
    backed by a formal-layer proof.
  - `reads = [...]` / `writes = [...]` may still be written on
    `#[once]` as an optional **assertion**, checked against the
    derived summary — documentation that cannot drift, never the
    source of truth.
  (PyMTL3 recovers these sets by AST analysis of signals, and they
  are *invisible* for the Python variables CL models actually use —
  the gap `PendingVarCheckPass` was written to close, by name-pattern
  inference. Derivation from typed field paths is the same idea made
  exact.)
- The one place a set is still *declared* is a `#[caller]` interface
  type (§3): the target method's body is not visible at the call
  site, so the interface carries its effect summary — with the same
  six parts — and `bind` checks that summary against the target's
  derived summary. Declaration at the interface boundary only,
  verified where the body is known.

## 5. The schedule is derived; `order` constraints are assertions

The ONCE-phase schedule is **constructed from the derived summaries
(§4), not written by the designer**. Per variable kind, the
dependency edges are:

- **`Pending<T>` slot** — the dependency is a **sequence**, not a
  set of kind-level edges. A slot's life is a state machine over
  its two bits (§1): invalid → set → valid → consume → valid +
  consumed → {cleared at COMMIT | set replaces it}. The concrete
  actions touching the slot in one ONCE phase must admit a
  **total order that is a valid path through that machine**,
  where every *observable* ordering is witnessed by intra-action
  program order, by derived edges from *other* variables, by
  the slot's **visibility class** (§1, §3), or by an `order`
  assertion (below). (Kind-level edges — `set → consume`,
  `consume → set` — cycle on exactly the same-cycle reuse they
  were meant to allow; a path constraint cannot be expressed as
  pairwise edges between operation kinds.) The observable
  pairs, stated completely over §4's read kinds, are: **set
  vs every reader kind and vs payload-write/consume** (which
  value, and which valid bit, is seen — settled by the `vis`
  class, whose generated edges cover all reader kinds:
  `bypass` sequences the setting action before every other
  action touching the slot, `pipe` sequences every *other*
  such action before the setting action — an action's own
  operations are governed by its program order, never by a
  self-edge); **payload-write vs peek, vs payload-write, and
  vs consume** (a mutation must be sequenced before the read
  or claim that observes it); and **consume vs consumed-test,
  vs `rdy` evaluation, and vs a later set** (the claim is
  observed by all three). On a slot, valid-tests and peeks are
  unobservable against consume and against each other, and
  need no witness: consume leaves valid and payload readable. A
  batch (§1 ruling A) runs the same machinery
  with push as set and drain/clear as consume, plus two pairs the
  slot does not have, both because drain/clear empties the batch
  where consume leaves the slot readable: **len-test vs
  drain/clear** is observable
  (draining changes occupancy, where consuming does not change
  validity) and **entry-peek vs drain/clear** is observable (an
  entry reader — `as_slice()`/`iter()`/`batch[i]` — sees the
  entries or nothing depending on order), and push vs len-test is
  observable by the set rule —
  so a `vis` class sequences the pusher against every `len()`
  reader (`bypass`: pusher first, reader sees the new occupancy;
  `pipe`: reader first, carried-over occupancy), and an
  unwitnessed pusher/len-reader pair is ambiguous and rejected.
  Push → push is a valid batch lifecycle (no consume-between
  rule); two pushers still need their order witnessed, by `vis`
  where it does not cycle or by an `order` assertion — the
  cross-reading-guards shape (alloc and insert each reading both
  batches' lengths) cycles under `vis = bypass` on both and is
  witnessed instead, as in Nova's `declare_schedule`. Two actions on one slot whose relative
  order is observable and witnessed by nothing are an
  elaboration error — the model is ambiguous, and ambiguity is
  rejected, not scheduled. Two sets with no consume sequenced
  between them are rejected by the same rule (the machine has
  no such path); two consume actions are rejected statically
  (§1). One consequence worth stating: under `bypass` the
  setting action precedes the consumer, and actions run once —
  so a bypass slot consumed in cycle N cannot be re-set until
  cycle N+1, even though `set` on a consumed slot is legal
  (§1); same-cycle refill is a `pipe`-direction pattern
  (setter sequenced after the consume). The bubble is correct
  behavior, not a defect. The unit of sequencing is the **action**:
  interleavings inside a block cannot witness another block's
  middle, so a pair of blocks whose operation-level
  interleaving would work but whose action-level order cycles
  is rejected — conservative, and intended.
- **`Next<T>` field** — `writer → {peek, valid-test} → take`:
  reading a `#[next]` field in the ONCE phase *means* "the new
  value"; wanting the old value is expressed by reading the
  paired `#[state]` field, so a `#[next]` read is unambiguously
  a RAW dependency. Single writer per cycle (§1) and at most one
  `take` per cycle: two writers, or two takes, are errors, not
  ordering questions.
- **`#[state]` field** — no edges: written only in COMMIT,
  read-only throughout ONCE.
- **Method call sites** contribute their interface summaries to
  the containing action (§4), so a RAW chain crossing a component
  boundary — block A calls `enq` (set-write), block B calls `deq`
  (peek) — derives the A → B edge through the summaries. A `rdy`
  evaluation is a read action with the read set of §4. External
  (testbench) calls are pseudo-actions in the same DAG, one per
  tick closure, with the union of their interfaces' summaries
  (§9) — they are ordered against internal blocks by the same
  derived edges, not by fiat.

Semantics **[defined, where PyMTL3 is silent]**:

1. The **schedule DAG** is the derived RAW edges (§4) **plus**
   `vis`-generated edges **plus** accepted witness assertions
   (below). The schedule is a topological order of that DAG over
   all `#[once]` blocks in the hierarchy (methods execute inside
   their call sites' blocks, §4; external calls are
   pseudo-actions). Actions the DAG leaves unordered are
   *independent* — disjoint effects, or read/read — so the cycle
   result is **invariant over all linear extensions** of the
   DAG, and the §5.4 permutation hook ranges over extensions of
   this DAG, witnesses included.
2. Ties are broken deterministically by (hierarchy path, block
   name, declaration order) — the fork's opt-in
   `PYMTL3_DETERMINISTIC_SCHED` as the only mode — but the
   tie-break serves only reproducibility of the schedule listing,
   never semantics. Accepted `order` assertions (below) are fed
   to the tie-break, so the produced schedule respects them;
   since they join only independent actions, this still changes
   no result and no timing.
3. **A cycle in the derived DAG is an elaboration error** naming
   the cycle: a combinational loop through `#[once]` blocks
   (PyMTL3's `UpblkCyclicError`, on the full derived graph rather
   than on hand-written constraints). The fix is structural —
   break the loop with a `Pending`/COMMIT boundary, i.e. a
   register, as in hardware.
4. A schedule-permutation test hook (`#[sched_seed = k]`, cf. the
   fork's `PYMTL3_SCHED_PERM_SEED`) may select any other linear
   extension for testing; by (1), conforming models are invariant
   under it by construction.

`order { }` blocks (PyMTL3's `add_constraints`) survive as
**optional assertions**, in the `M(x) < U(y)` / `U(x) < U(y)` /
`M(x) < M(y)` forms over the same names (`M(x)` denotes x's
unique calling action, §3). An entry is *checked against* the
derived DAG:

- implied by the derived edges → accepted (documentation that the
  elaborator verifies — its real use: flagging the day a refactor
  silently removes an intended dependency);
- joining two actions the DAG leaves unordered and independent →
  accepted, and vacuous: the assertion provably changes nothing,
  and is fed to the tie-break so the schedule respects it (§5.2);
- contradicting a derived edge → **rejected**.

One further role: **an assertion may witness a per-slot
sequence** (pending rule above) for a slot with no `vis` class.
A callee method's set and the callee component's consuming
`#[once]` block may have *no* other-variable edge between them —
yet `M(recv) < U(up_process)` is exactly PyMTL3's idiom for "the
request is processed this cycle, not carried over." Without a
witness the model is ambiguous and rejected; the assertion is
the designer's stated choice between the same-cycle and
carried-over readings, and it enters the schedule DAG as an
edge (point 1 above). It is checked for consistency with the
lifecycle machine and with every derived edge, and rejected if
it contradicts either. This does not break the rule that
assertions cannot change a result: where the graph already
fixes the result, an assertion changes nothing (above); where
it does not, there is no result to change — the model is
rejected without the assertion, and the assertion is a semantic
input of the same standing as a `Config` value. Where a `vis`
class fits, prefer it: the class states the latency once, at
the interface, and covers every present and future reader.

So: assertions never override a derived dependency, and no
model's result depends on the tie-break. `M == M` is dropped:
with a derived schedule there is no "same slot" to assert. Like
all constraints here, assertions express same-cycle dependencies
only — cross-cycle flow goes through `#[commit]` (checklist,
Constraint discipline).

## 6. Cycle semantics — one tick, three phases

```
tick():
  1. COMMIT   auto-commit applies valid #[next] fields (§1); then
              every component's #[commit] runs (explicit writes
              override auto-committed values; commit blocks may
              still read the #[next] values — the valid bits are
              cleared at the *end* of COMMIT, together with the
              invalidation of consumed #[pending] slots). If
              reset is asserted, the generated reset (§1) runs
              *instead*, and the tick ends — reset consumes the
              cycle.
  2. ONCE     #[once] blocks and method calls, in the §5 schedule
  3. (end)    #[pending]/#[next] values persist into next tick's COMMIT
```

- This is PyMTL3's CL tick order (`@update_ff` → flip → `@update_once`)
  with the flip folded into COMMIT: `#[commit]` reads the
  `#[pending]`/`#[next]` values produced by *last* cycle's ONCE phase
  and writes `#[state]`, which ONCE then reads. There is no separate
  double-buffer: `#[next]` *is* the shadow, `#[state]` the visible copy.
- **COMMIT order across components is irrelevant by construction**
  **[defined]**: a `#[commit]` block may access only its own
  component's fields (§2), so commits commute. This removes PyMTL3's
  undefined cross-component `@update_ff` order — and the cycle-count
  sensitivity the fork's `ff_order_sweep.py` measured — rather than
  pinning an arbitrary order.
- Within one component, multiple `#[commit]` blocks run in
  declaration order; they must write disjoint `#[state]` fields
  (§2), and a commit block may not *read* a `#[state]` field
  another commit block of the same component writes — an
  elaboration error from the summaries, so declaration order
  never silently decides old-vs-new for state either.
  Auto-commit counts as a writer for this rule in one defined
  direction: a commit block reading a `#[state]` field whose
  paired `#[next]` is valid sees the **new** (auto-committed)
  value, since auto-commit runs first; reading the old value is
  expressed in ONCE, before the edge.
- A `#[pending]` slot's validity ends at the end of COMMIT if
  its consumed bit is set — whether the consume happened in
  ONCE or in that COMMIT — and otherwise carries to the next
  cycle, exactly as a PyMTL3 pending slot that no block consumed
  this cycle. Validity ends only by a consume taking effect at
  COMMIT (or reset) — §1. A batch's occupancy has no COMMIT
  clearing at all: entries persist until the unique consumer
  drains/clears them (§1 ruling A), so a `#[commit]` drain sees
  everything pushed since the last drain, whenever that was.
- Synchronous reset only, and it is generated (§1): defaults are
  applied, pendings invalidated, `#[next]` valid bits cleared.
  `#[commit]` never sees reset.
- **One clock domain, as a language limit [ruled 2026-12-21].**
  There is exactly one implicit clock; a component cannot name a
  second domain, and reset is synchronous only. A slower or
  gated domain is modeled in the single domain with
  clock-enable-style valid bits — the sanctioned idiom.
  Clock-domain crossing (synchronizers, metastability) has no
  CL meaning and belongs to the RTL level, as in PyMTL3.
- The first tick's COMMIT runs normally; with all pendings
  invalid and all `#[next]` bits clear it is a no-op for
  well-formed bodies. Commit bodies must test `valid()` before
  `consume()`/`peek()` (§1) — there is no reset branch to hide
  behind on tick 0.

```rust
#[commit]
pub fn up_state(&mut self) {
    if self.pop_req.valid() {
        self.head = (self.head + 1) % N as u32;
        self.pop_req.consume();             // exactly one consume (§1)
    }
    if self.push_req.valid() {
        let v = self.push_req.consume();
        self.data[self.tail as usize] = v;
        self.tail = (self.tail + 1) % N as u32;
    }
    // `count` is not written here: count_next (§1) auto-commits.
}
```

Note what is *absent*: no `<<=` vs `=` distinction. Phase, not
operator, carries the timing. A write in COMMIT lands in `#[state]`
at the start of the tick and is visible to *this* cycle's ONCE
phase; but everything COMMIT computed it from — the `#[pending]` and
`#[next]` values — was produced by *last* cycle's ONCE phase. So a
request that arrives in cycle N's ONCE phase affects `#[state]` in
cycle N+1, exactly PyMTL3's pending-buffer latency. The two-phase
structure replaces PyMTL3's double-buffer flip and its two
assignment operators.

### Parallel execution (TODO 3)

Parallel execution is a simulator mode, not a language feature:
no model annotations, no parallelism constructs in model code.
`Sim::set_parallel_threads(n)` sets the total thread count
including the caller (0 or 1 = off; `set_parallel(bool)` uses
`available_parallelism`); the default is **off**, and the serial
path is unchanged when off. The mode is toggleable between ticks.

When on, the ONCE phase executes the elaborated plan instead of
the serial schedule: actions are grouped by longest-path level in
the schedule DAG (§5) — same level means incomparable, so effects
commute by ambiguity rejection, the same invariance the
`sched_seed` hook (§5.4) relies on — and each level is partitioned
in schedule order into interval batches whose physical touch sets
(own component plus every callee target component named by a call
site, `rdy` included; callee bodies make no interface calls, §2)
are pairwise disjoint. Batches run on a persistent worker pool
with a barrier per batch; the calling thread participates.
External testbench closures are serial steps at their schedule
position, on the calling thread. COMMIT and reset stay serial.
A granularity gate (`set_parallel_min_actions`, default 32) keeps
ticks with fewer `#[once]` actions serial even when the mode is
on, so small models pay no synchronization; the pool spawns
lazily at the first parallel batch.

Observable equivalence: results, cycle counts, and end-of-tick
trace/FST samples are identical to serial execution for every
thread count. A faulting batch reports the earliest fault in
schedule order; no later batch or level runs, and the cycle is
neither sampled nor advanced. Same-batch peers of a faulting
action run to completion — there is no rollback of component
state — so post-fault state is not part of the equivalence claim
(the serial fault likewise leaves earlier actions' effects in
place). Panic payloads are identical; the default panic hook
names the worker thread.

Soundness rests on elaboration, not on `Send` bounds: component
storage is `Rc<RefCell<T>>`, and concurrent actions never borrow
the same component (disjoint touch sets), never call through the
same caller cell (unique calling action, §3), and checked bodies
contain no statics, thread-locals, `unsafe`, or
interior-mutability types (macro + driver), so the only shared
mutable locations reachable from an action are its touch set's.

## 7. Standard CL components (stdlib equivalents)

Defined by behavior, matching the skill. Users write no `order`
blocks for them: their orderings come from derived edges and
`vis` classes, with any remaining witnesses internal to the
component (§5).

| Component | Defining behavior | Latency |
|---|---|---|
| `BypassQueueCL<T, N>` | One queue implementation, `push_req` declared `vis = bypass` at `enq`. `deq`/`peek` have a **bypass read**: if `count == 0` and `push_req` is valid, `deq` returns `push_req.peek()` and sets a marker slot `bypassed`; the value never enters `#[state]`. The marker is in both guards — `count > 0 \|\| (push_req.valid() && !bypassed.valid())` for `deq` *and* `peek` — so neither a second `deq` nor a `peek` in the same cycle can return the bypassed value again (`peek` sets nothing, so its derived `rdy` half cannot do this alone; the marker test in its explicit guard is load-bearing). The commit block is the only consumer of both slots (§1): it stores `push_req`'s value unless the marker is set, and consumes the marker with it; a cycle with no bypass leaves the marker unset. Otherwise the state path. The `enq → deq` sequence on `push_req` is the `bypass` class's generated edge | 0-cycle: enq visible to deq same cycle |
| `PipeQueueCL<T, N>` | The same implementation with `push_req` declared `vis = pipe`. `deq`/`peek` read `#[state]` only; an enqueued value is visible only after COMMIT applies it | 1-cycle: deq reads old data |
| `NormalQueueCL<T, N>` | As `PipeQueueCL`, but the state guards of `enq`/`deq` are non-trivial state expressions. There is no separately "computed" rdy: `rdy` is §3's derived formula, evaluated at the call point — combinational by construction | 1-cycle data, combinational rdy |
| `DelayPipeDeqCL<T, D>` | `D = 0`: the bypass read, as `BypassQueueCL`. `D ≥ 1`: a `push_req` slot (`vis = pipe`) feeding a chain of `D` pending slots — D+1 slots total, since a chain of D alone yields latency D−1 **[corrected 2026-12-21, found by the MVP build]**. One `#[once]` advance block processes the chain **tail-to-head** (consume + set per slot, sequenced intra-block): a value set into `push_req` in cycle N reaches the tail in cycle N+D. The chain is one field, `vis = bypass` **[corrected 2026-12-21]**: `vis` is per-field (§1), so per-slot classes (middle pipe, tail bypass) are unstateable — and unnecessary, since the advance block is the chain's only setter and tail-to-head program order inside it gives one step per slot per cycle; `bypass` sequences the advance before `deq`/`peek` reading the tail, which is the only cross-action edge the chain needs | D cycles |
| `DelayPipeSendCL<T, D>` | `D = 0`: pure `bind`. `D ≥ 1`: as above, with a `#[once]` block forwarding from the tail slot to `send` via `try_call` | D cycles |

## 8. Worked example — the skill's 5-layer pattern, translated

PyMTL3 (skill, CL 5-Layer Design Pattern), abbreviated:

```python
@update_once
def up_process():
    if s.pending_req is not None:
        s.next_val = s.pending_req + 1
        s.pending_req = None
s.add_constraints(M(s.recv_req) < U(up_process))

@update_once
def up_caller():
    if s.next_val is not None:
        s.send(s.next_val); s.next_val = None
s.add_constraints(U(up_process) < U(up_caller))

@update_ff
def up_state():
    if s.reset: s.state_val = 0
    else:       s.state_val <<= s.next_val
```

Ratchet equivalent — same layers, but layers 1–5 are the *type* of
each function, and Layer 5's copy is generated (`Next<T>`, §1).
No `order` block and no hand-derived edges: both slot sequences
come from visibility classes (§1, §5) — `recv_req` is
`vis = bypass`, so its set is sequenced before `up_process`'s
consume (the request is processed this cycle, not carried over —
PyMTL3's `M(recv_req) < U(up_process)`, stated once at the
interface instead of as a constraint); `out` is `vis = bypass`,
sequencing `up_process`'s set before `up_send`'s consume.
Two deliberate differences from the PyMTL3 text: the output is
staged through a pending slot and held until the downstream
accepts it, and `up_process` is gated on the output slot being
free — under backpressure the request stays in `req`, whose
derived `rdy` then backpressures the producer, so no value is
lost (the PyMTL3 text sends unconditionally and clears
`next_val` after sending; here Layer 4's clearing, where
suppression of a commit is intended, is `take()` on the
`#[next]` field — not needed in this example).

```rust
#[cl_component]
pub struct IncrStage {
    #[state]   val: u64 = 0,
    #[pending] req: Pending<u64>,
    #[pending(vis = bypass)] out: Pending<u64>,
    #[next]    val_next: Next<u64>,        // pair of `val`
    #[caller]  send: Caller<SendIfc<u64>>, // bound in construct (§3)
}

impl IncrStage {
    #[callee(vis = bypass)]   // rdy derived: req invalid (§3)
    pub fn recv_req(&mut self, msg: u64) { self.req.set(msg); }

    #[once]
    pub fn up_process(&mut self) {
        if self.req.valid() && !self.out.valid() {
            let v = self.req.consume() + 1;
            self.out.set(v);
            self.val_next = v;
        }   // else: req holds the request; recv_req's rdy falls
    }
    // derived summary: reads {pending.req, pending.out},
    //   consume-writes {pending.req}, set-writes {pending.out},
    //   next-writes {next.val_next}

    #[once]
    pub fn up_send(&mut self) {
        if self.out.valid() && self.send.try_call(self.out.peek()) {
            self.out.consume();            // accepted: release the slot
        }                                  // else: held for next cycle
    }
    // derived summary: reads {pending.out} ∪ send's guard reads,
    //   consume-writes {pending.out} ∪ send's summary (§4)

    // no #[commit] needed: `val := val_next` auto-commits (§1)
}
```

## 9. Testbench

```rust
#[test]
fn queue_bypass() {
    let mut sim = Sim::new(Top::construct(cfg));  // starts in the
                                                  // default state (§1)
    sim.tick(|top| assert!(top.recv.try_call(42)));   // ONCE, cycle 0
    let mut got = None;
    sim.tick(|top| got = top.send.try_call());        // ONCE, cycle 1
    assert!(got == Some(42));
}
```

External calls execute in that cycle's ONCE phase. The testbench
is **one calling action** for unique-call-site purposes (§3).
For scheduling, the pseudo-actions are **per external interface**
**[corrected 2026-12-21, found by the MVP build]**: the calls
made through one interface in a tick form one pseudo-action in
the §5 DAG carrying that interface's summary, ordered against
internal actions by derived edges exactly like an internal call.
Calls through *different* interfaces in the same tick are
separate DAG positions, ordered only by their edges — so a
feedforward hierarchy driven at both ends (send in, deq out) is
legal in one tick, which a single union pseudo-action wrongly
cycled. Because one closure cannot occupy two DAG positions, the
normative form is **per-interface closure parts**
(`tick_parts(&[(id, closure), ...])`): each part runs
contiguously at its interface's schedule position, in the order
the part makes its calls; an interface with no part makes no
call that tick. A single whole-tick closure (`tick_with`) is the
convenience form for designs with one external interface; with
several, it runs at the first interface's position, which
compromises the others — use `tick_parts` when position matters.
Contiguity holds per interface: through one interface, a closure
cannot enqueue, let internal blocks process, and dequeue within
the same tick. No reset tick is needed: construction
applies the §1 defaults. `line_trace` is
`pub fn line_trace(&self) -> String` on the component, as in
PyMTL3.

Registration identity **[ruled 2026-12-22]**: a component absent
from a `Sim` must be an elaboration error, never a silent absence
from tick. Handles and bound targets carry the identity of the
`Sim` that registered them. Elaboration rejects, naming the
field or interface: a binding whose target component was
registered in a different `Sim`; a component embedded by value in
a field (directly or in a container — containers are probed
elementwise at registration; nested inside a plain struct,
foreign-crate components included, is rejected by the driver
storage walk); a handle field pointing
at a component registered in a different `Sim`; and a bound
caller interface that is neither a `#[caller]` field of a
registered component nor a declared external — its owning
component was constructed and bound but never added. A bind after
elaboration re-triggers the bound-caller check at the next tick.

### 9.1 Waveform tracing — FST dump **[ruled 2026-12-21]**

Tracing is off unless requested and costs nothing while off: no
sampling, no capture, the call path is the untraced one. When on, it
dumps **everything by default** — every registered component, every
field, every bound callee interface — with no model changes required
to trace. `sim.trace_fst(path)` after `elaborate()` and before
ticking starts the dump; `sim.trace_finish()` (or dropping the
`Sim`) closes it cleanly. The file is FST (GTKWave/Surfer), written
incrementally and flushed periodically, so a long run neither holds
the trace in memory nor loses flushed sections to a crash (the FST
header's end-time is finalized at finish, as the format requires).

- **Sampling point**: one sample per cycle at **end of tick**, after
  COMMIT + ONCE settle; timestamp = cycle number at a 1 ns timescale
  (cycle N at N ns). A reset tick dumps as its cycle with default
  values (payloads x). So a sample shows post-ONCE state: a
  `#[next]` value written this cycle with its valid bit, the
  `#[state]` value it will replace at the next COMMIT, pending slots
  as they stand entering the next cycle. `sim.trace_enable(bool)`
  gates windows mid-run: gated-off ticks produce no samples
  (timestamps jump; signals hold across the gap in a viewer) and no
  call capture.
  Declarative ROI windows compose with it as AND:
  `sim.trace_range(start, stop)` dumps only cycles in
  `[start, stop)` (stop = first cycle not dumped);
  `sim.trace_set_ranges(&[(s, e), ...])` sets multiple windows
  (overlapping/adjacent merge), `sim.trace_range_clear()` restores
  unrestricted. Settable before `trace_fst` or changed mid-run for
  cycles not yet ticked; outside the ROI no sampling or call
  capture happens, so only the region of interest costs dump time
  and file size. Runtime spec form `start:stop[,start:stop...]`
  (either bound omittable: `100:`, `:200`) applies via
  `sim.trace_ranges_from_spec(spec)`, `$RATCHET_TRACE_RANGE`
  (`sim.trace_range_from_env()`), or `--trace-range[=]SPEC` CLI
  arg with env fallback (`sim.trace_range_from_env_or_args(args)`);
  malformed specs are named errors leaving prior windows intact.
  FST artifact: an initial all-x frame at the trace-start
  timestamp precedes the first ROI sample; no sampled values
  appear outside the ROI.
- **Hierarchy**: component instance path is the FST scope hierarchy.
  `sim.add_named("fetch", ..)` / `sim.name_comp(id, "top.fetch")`
  name instances (dots nest scopes); unnamed components trace under
  their type name, duplicates disambiguated with `_0`/`_1` suffixes.
  Field structure nests below the component scope. A leaf wider
  than one bit carries its range in the stored FST variable name
  (`pc[31:0]`, array element `regs[3][63:0]`); a scalar leaf is
  bare (`valid`) — the WHAT/KDB waveform-name construction
  (path plus `[msb:lsb]` iff `msb != lsb`), so an FST dump and a
  KDB of the same design name-match signal for signal.
- **Signals per field**: `#[state]` and plain fields dump their
  value; `#[pending]` dumps `<name>.valid`, `<name>.consumed`, and
  `<name>.payload…` (payload held stale when invalid, valid bit
  alongside; x before the first set and after reset); a batch
  dumps `<name>.len` (occupancy, width enough for the capacity)
  and `<name>.entries[i]…` per capacity slot (entries held stale
  beyond `len`, x before the first write to that index and after
  reset); `#[next]`
  dumps `<name>.valid` and `<name>.value…` (stale likewise);
  `Poison<T>` state dumps `<name>.init` and `<name>.value…` (x while
  uninit). Caller fields dump nothing themselves — the interface
  signals live at the callee (below). `CompHandle` plain fields are
  hierarchy links and dump nothing; the target component traces as
  its own scope. A plain field holding a `Const<T>` value (§1)
  dumps as the config leaf of its inner type — same signal name
  and width as the plain `T`, no wrapper segment — in the FST dump
  and in the design snapshot alike. `#[probe]` fields dump
  nothing (§1 probe layers): the signals they compute from dump
  as themselves; the probe value is read via `ProbeHandle` and
  named, with its layer (and `rw` target), in the design
  snapshot. A held force (Q7) shows in the target's own leaves
  at its tick-boundary apply point; no force signal is dumped.
- **Interface signals**: per bound callee method instance (indexed
  families per index, `recv[0]`, `recv[1]`, …), under the callee
  component: `<method>.rdy` (derived readiness sampled at end of
  tick — post-ONCE readiness entering the next cycle),
  `<method>.call` (strobe: 1 in cycles where the call fired),
  argument values under their parameter names (`enq.msg.pc`), and
  `<method>.ret…` for non-unit returns. Argument/return values hold
  their last-call values between calls, with the strobe alongside.
  Unbound methods have no interface signals (they cannot be called);
  testbench interfaces trace when declared external (§9), as usual.
- **Value flattening**: structs flatten to leaf fields with dotted
  hierarchy (`held.payload.instr.op`); arrays index as `regs[3]`
  (some readers render a leaf element as `regs.[3]`); enums dump a
  tag value (variant index in declaration order; variant names are
  recorded in the trace metadata but the FST writer has no
  enum-table support yet, so viewers show the number) plus
  per-variant payload sections, inactive sections x-filled;
  `Bits<N>` at native width N; bool 1 bit; integers at native width
  (signed types declared signed); floats as raw bits; `Option<T>` as
  `.valid` + `.value…`; unit payloads contribute no signal (valid /
  consumed only). Flattening is by `TraceValue`: primitives,
  `Bits<N>`, arrays, tuples, and `Option<T>` flatten automatically;
  a user struct/enum flattens with `#[derive(ClTrace)]` (one line on
  the type). Without the derive — or for a generic parameter without
  a `TraceValue` bound — the value still traces, as one opaque
  signal of `size_of::<T>() * 8` bits holding the raw memory image:
  tracing never breaks a model that compiled before. The stdlib
  generic components (queues, delay pipes, arbiter) carry a
  `T: TraceValue` bound so their payloads flatten; struct/enum
  payloads for them need the derive.
- **Filter**: `sim.trace_fst_filtered(path, exclude)` takes exclude
  patterns over the dotted signal path: a pattern containing `*` is
  a glob (`"*.imem*"`), otherwise a scope/element prefix
  (`"fetch.imem"` excludes `fetch.imem[3].op`; `"execute.regs"`
  excludes `execute.regs[3]` but not `execute.regs_next…`).
- **Non-disturbance**: value extraction reads raw slot state — no
  consumes, no `rdy` evaluation in the model (the sampled `rdy` is
  evaluated once at end of tick; a guard that faults there dumps x
  rather than disturbing the run). Errors (bad path, tracing before
  `elaborate()`, double start) are returned, not panics; a write
  error mid-run stops sampling, lets simulation continue, and is
  surfaced by `trace_finish()`.
- `line_trace` (§9) remains the per-cycle text form; the FST dump is
  the waveform form of the same observability.

## 10. What is deliberately not carried over

- `@update` (RTL comb blocks) and signal-level `RD`/`WR` constraints:
  RTL level, separate spec.
- FL level: plain Rust functions and method calls, no attributes —
  as in PyMTL3, where FL has no decorators. **[Ruled 2026-12-21:
  FL parity is out of scope for this spec; no FL interface types
  and no FL composition rules.]** The two mixed shapes are covered
  by what already exists: an FL parent driving CL children is a
  testbench-shaped component (§9 — one tick closure per cycle,
  calls landing as pseudo-actions), and an FL child inside a CL
  parent is a plain struct whose methods are called under §2's
  call restriction (pure, or single-field `&mut`).
- Dynamic Python data structures in state: component storage is
  elaboration-time fixed-size only (§1) — no dicts, no growable
  lists; the checklist's fixed-size rule (R24) is a type
  constraint here. Struct-shaped (dataclass-style) types are the
  norm.
- `sim_tick`'s pure-RTL double execution of `@update`: RTL level.

## 11. Open issues

1. CL→RTL generation: **unparked by ruling 2026-12-22** for the
   restriction exploration (TODO item 2); the synthesizable subset
   and lowering are defined in `docs/SV_EXPLORATION.md`, to be
   folded into a future §13. The emitter has since landed in
   `ratchet-sv` (P1 single-component, P2 hierarchy, P3 polish;
   shape ledger `docs/SV_P1_LEDGER.md`) — v0.12's "No emitter
   yet (P1)" is corrected prospectively (v0.13 changelog), not
   rewritten. Decisions D1–D10 are ruled
   there (§11): per-component `#[cl_component(synth)]` marker with
   elaboration closure and a declared-blackbox escape;
   `usize`/`isize` banned in storage/payload/ports; faults become
   generated assertions; div/mod allowed with a mandatory cost
   report; Poison is a no-reset register with an init assertion;
   modules specialize per instance config; early `return` allowed,
   `?` banned in the MVP; **asynchronous active-high reset**
   (`clk` + async `rst`, state defaults are the async reset
   values, equivalence under edge-aligned reset — CL reset stays
   synchronous and consumes the cycle); syn-AST emitter in a new
   `ratchet-sv` crate plus a driver layout pass. P0 (subset
   checker + layout) is landed, and so is the emitter: P1
   single-component emission with CL-vs-SV equivalence, P2
   hierarchy emission (`emit_design` elaborates the instance
   tree into leaf/core modules plus a flattened top wrapper;
   binds parsed from `construct` or supplied explicitly), P3
   polish (batch/next arrays, classed fault assertions, blackbox
   per-site caller groups). Emission is per specialization
   config, and topology is config (§3, both rulings (a)
   2026-12-22): an absent `Option<CompHandle<T>>` child emits
   as a design without that child — no instance, no module, no
   ports, no tied-off stub — while a caller site/`bind`
   targeting the absent child is an emission error naming it,
   and two configs (present/absent) emit as two designs;
   conditional wiring in `construct` is decided by an
   elaboration-constant condition only (only the taken branch
   is elaborated), and a non-constant condition guarding wiring
   is a spec-stated named error stating the elaboration-constant
   requirement — ruled spec, not a named hole. The expected mappings
   recorded here in 2026-12-21 — callee interface ↔ ready/valid,
   `vis = bypass` ↔ combinational path, `vis = pipe` ↔ registered
   path, method return ↔ output data, pending slot ↔ skid buffer —
   are confirmed by the exploration with two corrections: `ready`
   is versioned at the unique calling action's schedule point, so
   a bypass slot's same-cycle refill bubble is preserved rather
   than optimized away, and each textual `call`/`try_call`/`rdy`
   evaluation site gets its own port group (ready/return are
   versioned per site; the callee chains sites in program order).
   Manual adapter components (PyMTL3 bridging) remain out of
   scope; generation replaces them.

Closed in v0.4, previously listed here: `Next<T>` semantics (§1);
BypassQueueCL same-cycle visibility (bypass read, §7); `M == M`
(dropped, §5).
Closed in v0.5: per-slot lifecycle sequencing (§5); pending-aware
guards and consume-before-set in derived `rdy` (§3); unique call
site (§3).
Closed in v0.6: schedule DAG defined over derived + generated +
witness edges (§5); visibility classes (§1, §3, §5);
consume-before-set dominance (§3); fixed-size storage (§1);
indexed callee families and `bind`-time summary materialization
(§3); `Next` clearing order (§1, §6).
Ruled 2026-12-21: the `bind` summary check is a plain elaboration
pass (§3); no per-bind proof obligation. If CL gains a formal
semantics, all of elaboration — derivation, scheduling, `bind` —
is justified together, not piecemeal.
Dissolved in v0.7: the multi-`#[commit]` last-consumer question —
with valid/consumed separated (§1), commit blocks read a slot
identically in any declaration order, and the unique-consumer
rule makes the consume logic standalone.
Closed in v0.8: read-kind summaries and the complete observable
pairs (§4, §5); BypassQueueCL double-deq (marker in the guard,
§7); DelayPipe middle slots (§7); `cfg`-dependent component
types (§1); `try_consume` and the deleted guard-refinement
escape (§1, §3); commit state-read restriction (§6). Ruled
2026-12-21: single clock domain, synchronous reset only (§6).
Closed in v0.9: the nine-item sweep (defaults, small items, FL
scope, formal direction, MVP — §1, §3, §4, §6, §10, §12); helper
purity enforcement and the checked associated-function form
(§2); array-`Next` pairing with shape-mismatch error (§1);
DelayPipe slot count/`vis` form and per-interface testbench
pseudo-actions, both corrected from MVP evidence (§7, §9).

## 12. Implementation base and the formal direction

**The implementation base is plain Rust [ruled 2026-12-21].**
Rattle is a research preview whose continued development is not
guaranteed; this design is built on a well-supported open-source
base instead, and Rattle's ideas are ported over later if the
formal layer is taken up — or Rattle is extended directly, if it
matures. The surface syntax in this spec is deliberately
Rust-compatible: the attributes (`#[cl_component]`, `#[state]`,
`#[callee]`, …) are proc-macro attributes, phase views are
library types, and the elaborator/scheduler/simulator are
library code. The one piece proc macros make hard — derived
summaries, since macros see syntax rather than typed bodies —
is exactly what §2's call restriction is for: every effect in a
body is a syntactic field path or an interface call, so
derivation is a syntactic computation over a restricted body
grammar, no type-directed analysis needed.

The formal direction is **noted, not com
### Formal contract surface — `#[spec]` Tier 1 + Tier 2 **[ruled 2026-12-23]**

A `#[spec]` function is a pure helper: bool return
(predicate spec, Tier 1) or scalar-integer return (value
spec, Tier 2), scalar/bool parameters, single-expression
body. It is callable from
`#[requires]`/`#[ensures]`, `#[invariant]`, and property
predicates, and expands at census time into the existing
contract fragment by substitution: parameters bind to
call-site arguments; free `self.`/`ok`/`ret`/`old(..)`/
`post(..)` leaves in the body bind at the call site.
Capturing a method argument by name, recursion, and
out-of-fragment bodies refuse by name. In `sva!`, specs
are declared in-block (`spec name(params) = <prop>;`)
with the same expansion semantics.

Tier 2 (components 1-2, ruled 2026-12-23): a closed
spec (body roots only parameters, other specs, const
parameters) is a named formal object, discharged as an
SMT `define-fun` referenced by name at call sites, with
spec identity named in verdicts; captured-leaf specs
keep expansion. Bounded quantification
`forall(i, lo..hi, pred)` / `exists(i, lo..hi, pred)`
over const ranges is part of the contract, invariant,
property, and `sva!` surfaces, unrolled at census/parse
time; dynamic ranges and bound-variable shadowing
refuse by name. Totality and axioms remain later Tier 2
components, not part of this surface.

Tier 2 (ghost state, ruled 2026-12-23): a
`#[ghost(default = <expr>)]` field is formal-only history
state. The default is required and is the ghost init
value; ghost storage is plain data (wiring/slot/probe
types refuse by name). The only model-code write is a
ghost update statement `ghost!(self.<field> = <expr>)`
(also `+=`/`-=`/`*=`, whole-field only) in a
`#[callee]`/`#[once]`/`#[commit]` body — never in a guard
or pure helper. Binding is by program point, unambiguous
against pre/post snapshots: the update executes at its
textual schedule point under the enclosing control-flow
condition and the action called/attempt condition; the
right-hand side is a pure expression (interface/slot
effects refuse by name) reading ghost/state/plain values,
slot/batch queries, locals, and arguments as of that
point (the pre-update ghost value for compound/self
reads); the write is visible to later ghost updates in
the tick and to the post-call snapshot. In contracts a
bare ghost leaf is the call-point (pre) value and
`post(self.<field>)` the after-body value; in an
invariant/property the leaf is the tick-boundary value.
Model code reading or directly writing a ghost field is
a compile/elaboration error by name (macro field-class
assertion, elaboration backstop, formal-encoder and
SV-emitter refusals); ghost state is readable only in
contracts, invariants, properties/`sva!`, ghost-update
right-hand sides, and the test harness (the field itself,
via `borrow()`). Ghost updates charge no schedule touches
(ghost is a sink, like a probe expression), so the derived
schedule is unchanged. The simulator stores and updates
the field concretely and resets it to its default with
the design; it is excluded from SV emission (byte-identical
output with/without ghost fields, asserted; `ghost!(..)`
strips, any other ghost access in checked code refuses
emission by name), from FST signals, and from KDB (whose
signal set is the FST set; the design snapshot names the
field with class `#[ghost]` and no trace definitions).
Formally a ghost field encodes as extra boundary state
leaves with init from the default and update constraints
at the ghost-update schedule points. Composition is
callee-private: a ghost conjunct in a callee `#[ensures]`
is dropped from the caller projection and named
`ghost-private ensures`, and a ghost `#[requires]`
conjunct is named residue `ghost-private requires` — a
caller can neither assume nor discharge callee ghost
state. A ghost leaf has no SV counterpart: monitor/
refinement binding of a ghost leaf refuses by name.

Tier 2 (value specs + guarded division, ruled
2026-12-23): a value spec returns a scalar integer and is
callable in arithmetic positions of contract, invariant,
property, and `sva!` predicates (in `sva!` declared
in-block like predicate specs, untyped: arithmetic is
unsigned unless a cast spells signedness, e.g.
`(x as i32) / 2`). Closed value specs are `define-fun`
objects with the declared return sort; captured-leaf
value specs expand. Using a value spec as a predicate or
a predicate spec as a value refuses by name, as do
recursion and non-scalar returns. Property/invariant/
`sva!` predicates admit arithmetic comparisons over
leaves, value specs, `+`/`-`/`*`, casts, and guarded
division; leaf-vs-constant comparisons keep their
existing form. Division/modulo is admitted in
contract/spec predicates only (model-body division rules
are unchanged) under one of: a const nonzero divisor; a
syntactic nonzero guard in the same predicate (nonzero
test as an `&&` conjunct, zero test as an `||`
disjunct); or a named guard obligation
(denominator != 0) discharged at the use site — a
`#[requires]` guard over argument/return/ok leaves
becomes a caller obligation, over state/ghost leaves
named residue (`division guard:` / `ghost-private
division guard:`); an `#[ensures]` guard is a proof
obligation leg of the callee discharge, never assumed.
Division inside a spec body bubbles its obligation to
the use site, where a syntactic guard drops it. A const
zero divisor refuses by name. Property/invariant/`sva!`
predicates have no obligation channel: dynamic division
there must be syntactically guarded or refuses by name.
Semantics is Rust integer division: truncation toward
zero, `%` takes the sign of the dividend, in both
bit-vector encoding (`bvsdiv`/`bvsrem` signed,
`bvudiv`/`bvurem` unsigned) and Int encoding (truncation
built explicitly over absolute values; SMT-LIB Euclidean
`div`/`mod` never leaks). Signed `INT_MIN / -1` (and
`% -1`) in a contract/spec predicate raises a second
named obligation unless the divisor is a const other
than -1 or the numerator a const other than INT_MIN; the
const/const form refuses by name. On the
property/invariant surface the same corner wraps in
bit-vector arithmetic (named totalization); the guard
obligation covers division by zero wherever an
obligation channel exists.

Tier 2 (totality class + axiom surface, ruled
2026-12-23): `#[never_panics]` (bare) on a
`#[callee]`/`#[once]`/`#[commit]` method is a contract
verdict leg: no fault of any obligation class the action
raises — division by zero, overflow, slot/batch
lifecycle, readiness/call fault, `assert!`, poison,
loop-bound, and every other recorded class, including
inlined helpers, guard evaluation, and bound callees
charged to the containing action — under the method's
`#[requires]` (callee) plus invariant and auto-invariant.
It is discharged over the per-action fault attribution
recorded at encoding; the action's own call legality
(`attempt => ok`) is excluded from the query, so
readiness of its calls is proved, not assumed by
legality. A callee called while not ready does not run:
that is the caller's call fault, charged to the caller
action. Marking a callee does not claim the component's
commit action; commit is marked separately. Pure helpers
refuse the marker by name, as do arguments and duplicates.
`#[total]` (bare) is `never_panics` plus a bounded-loop
census: every loop in the body must be bounded by
construction — const for-range with trip count, fixed
iterator/batch cap, while with proven counter bound, or
concrete unroll/break — and the census is listed in the
verdict. This is not a general termination prover: an
unbounded, data-dependent, dynamic-bound, or
unproven-counter-bound loop in a `#[total]` body (or in a
bound callee inlined into one) refuses by name at
encoding. `#[total(variant = <expr>)]` is the
termination form: each data-dependent or
unproven-counter loop instead carries a per-iteration
obligation that the variant -- evaluated in the loop's
local environment before/after the body on paths that
take the iteration and do not break/return -- strictly
decreases and stays bounded below (signed variants stay
>= 0), discharged pair-required as its own verdict leg
alongside never-panics; the bounded-unroll loop-bound
obligation must also discharge, so a variant never
licenses silent truncation. The variant form on a
pure/free helper marks its data-dependent loops only
(innermost marked context wins under inlining); a
non-integer or type-changing variant, a variant that
does not evaluate in a covered loop's environment, and
a declared variant no data-dependent loop consumed all
refuse by name. Composition follows the existing projection
discipline: a caller may assume a callee's never_panics
only conditional on its requires — the argument part is
discharged at the call site, the state part is named
residue — and the assumption is listed in the caller
verdict; assuming never_panics alone does not prove the
call was ready, which must come from the ensures
projection. An internal bound callee's marker in a
hierarchy top is discharged at its own component
encoding; discharging it inside the top refuses by name,
and its faults charge to the containing action there.

`#[axiom]` (bare, or `#[axiom(name = "...")]` with a flat
listing name; default name `<component>.<method>`) on a
`#[callee]` contract assumes its `#[ensures]` without
discharge. It is opt-in only and off by default; an axiom
without an ensures predicate, or on a non-callee method,
refuses by name. Every verdict depending on an axiom
lists it: contract and caller summaries carry an
unconditional `axioms [...]` listing (empty when none),
an axiom-dependent verdict reads `assumed (axiom [...];
ensures not discharged)` and is never counted proven,
and the ensures leg (with its division guards) is named
not-run with reason. Non-vacuity legs that do not assume
the ensures — cover, requires-violable,
ensures-nontrivial — still run. An axiom contract may
also carry `#[never_panics]`/`#[total]`, and a second
proven contract on the same method discharges normally;
both are listed at composition sites, and only the
assumed part is unproven. Corpus use is none by default:
the demonstration is a blackbox/FFI-shaped fixture, and
no corpus verdict gains an axiom dependency.


## 13. Auto-synth — tier-3 non-synth CL to synth CL

Auto-translation (`crates/ratchet-autosynth`, Phase 0+1
landed) takes **tier-3** input — CL-legal, synth-illegal
code: the `usize`/`isize` domain, `char`, float, match
guards, `?`, pattern forms, recursion, data-dependent
bounds — and emits inspectable synth CL source plus an
obligations/delta report. Dynamic-size structures
(`Vec`/`HashMap`/`String` storage) and general Rust are
not tier-3 and are named rejections, never silent skips.
Translation is combinational and **cycle-exact except at
`#[latency]`-annotated sites**: the latency contract is the
only latency-changing surface. A `#[latency]` body is
rewritten combinationally like any other body (simulation
stays value- and cycle-exact), and its arithmetic ops
additionally resolve through the registry at the annotated
(latency, throughput) contract. Blackbox bodies (the sim
model) and `#[cfg(test)]` modules are untouched. Output flows through the existing
pipeline unchanged — derive summaries, driver, elaboration,
SV emission, formal encoding — and components are marked
`#[cl_component(synth)]` in the output.

Phase 0 is measurement before mechanism: a census tool
counts non-synth constructs per class per corpus
(syntactic; type-position counting, const-generic/cast
positions excluded, sanctioned frozen `Vec` shapes counted
separately, recursion by qualified-name call graph), and
an original-vs-transformed equivalence harness drives both
models with the same directed + deterministic-random
stimulus comparing observables and fault class per input
or per cycle. Transformed-vs-SV equivalence downstream
plus this harness gives transitivity.

Phase 1 desugars are local and ledgered per site: match
guards to a decision tree (scrutinee evaluated once into a
temp, arms tested in order behind a done-flag, guard-false
falls through, no arm body duplicated; the scrutinee must
be `Copy`, an obligation in the report), `?` to match +
early return (error-type conversion is an obligation, not
assumed), let-else, or-patterns (expanded to arms, capped),
`@` bindings, nested/range/slice patterns (compiled to
tag/bound/length conditions plus binding extraction),
`matches!`, and `debug_assert!` to `assert!` (ledgered
delta: no profile-dependent semantics, matching the
overflow pin). `usize`/`isize` map to exact `u64`/`i64`
carriers by default — width truth and the overflow pin
preserved, index/`len()`/const-generic value uses cast at
the boundary, attribute and assert-macro expression
contents rewritten consistently; a `Bits<64>` carrier is
available with its wrap-vs-fault delta ledgered. `char`
maps to a `u32`/`Bits<32>` scalar carrier with a validity
obligation (valid Unicode scalar, fault on exceed;
bindings get the assert emitted). Parameterization stays
const generics + plain config fields (v0.22); there is no
cfg record for the transformer to retire.

Bound discipline: **bound-exceed faults by default**, with
the check emitted *before* any narrowing, on the wide
value; saturate is opt-in per site and ledgered as a
delta. Config bound facts and
`#[requires]`/`#[ensures]`/`#[invariant]` range facts in
summaries become narrowing obligations in the report
(contract carry-over), and the pre-narrow fault check is
generated from the fact. An obligation is discharged by
construction, formally, or by the emitted assert — never
assumed.

The auto-narrow phase (v0.26) is opt-in
(`AutoConfig::narrow`; default behavior unchanged). Range
analysis over assignments plus const-generic/plain-config
relations plus contract carry-over computes, per
`usize`/`u64` site (storage and payload fields, params,
returns, locals), a proven interval and an obligated
interval in a domain of affine parameter bounds
(`a*PARAM + b`, `PARAM - 1`, `clog2(PARAM)`) plus a
known-bits mask, with join/widening, transfer functions
for assignment/arithmetic (overflow-pin aware: plain-int
arithmetic faults, so interval arithmetic is exact on
surviving executions)/mask/shift/min/max/mod-constant,
comparison branch refinement, counting-loop bounds, and
summary range facts (parameter preconditions, return
bounds) harvested from contracts, asserts, construct
asserts (parameter floors), and index-into-storage
obligations (the original faults out of range, so the
bound is fault-matching, not an assumption). Each site
carries an obligation discharged on the ladder
**construction** (assignments alone prove the fit; no
runtime check) -> **formal** (site named as discharged by
an external formal run; the property is ledgered, not
re-proven by the transformer) -> **runtime assert**
(pre-narrow check on the wide value at the write
crossing; bound-exceed faults) -> **keep wide** (named
reason). Saturate replaces the fault with a clamp only
where opted in per site, ledgered. Plain storage fields
and annotated locals with a spellable width rewrite to
`Bits<W>`: literal `W` for constant bounds (or configured
parameter values), symbolic `clog2(PARAM)` via a
`W_<PARAM>` const generic on the owner plus a construct
capacity assert, since `Bits<{clog2(PARAM)}>` is not
stable Rust. Reads widen to `u64` and arithmetic stays
wide — the wrap-vs-fault trap is named and avoided by
construction: `Bits<W>` arithmetic (which wraps) is never
emitted for a narrowed datapath, so narrowing cannot
diverge from the plain-integer overflow pin where no
proof exists; the checked write form faults instead.
Nested carriers (`Option<usize>`, `[usize; N]`, enum
payloads), port carriers (params/returns), and
unannotated locals are analyzed with proven widths and
keep wide with named reasons until both sides of the
crossing transform. Every site, obligation, discharge
rung, and delta is ledgered in the report. Equivalence
is wide-vs-narrow differential (directed
bound-1/bound/bound+1 plus random, fault-class matching;
a dropped-check wrap mutation must be caught).

The bounded-unroll phase (v0.27) is opt-in
(`AutoConfig::unroll`; default behavior unchanged —
recursion and data-dependent loops stay named errors).
Recursion, direct and mutual (one strongly connected
component of the name-based call graph, one combined
bound), becomes a clone chain: for bound `B` (maximum
recursive re-entries beyond the entry call) each member
gets body clones at levels `0..=B` — level 0 keeps the
original name and interface attributes, SCC calls
retarget to level+1, clones are plain private helpers
unless the SCC spans modules — plus a fault stub at
level `B + 1` that panics with the named bound-exceed
fault. Data-dependent loops (`loop`, `while` without a
const comparison bound or over a runtime bound,
runtime-range `for`) become a bounded `for` over the
bound with a done flag: `while`/`loop` re-test the
condition / break state after the bounded loop and fault
by name if another iteration would run (condition
evaluation count matches the original, final check
included), runtime-range `for` pre-checks the iteration
count on the original start/end values before any body
execution, own-level `break` sets the done flag, and
`break value` rides an `Option` result. Already-synth
loops (const range, comparison against a const bound)
are untouched. The bound resolves in priority order:
config bound, `#[autosynth_unroll(bound = ...)]`
annotation (transformer input, stripped from output),
construction (fixed-array `len()`), `requires`,
`invariant` (function or owner), in-body `assert!`,
`ensures`, caller-supplied bound facts; a predicate
`x <= E` / `x < E` on a relevant name (recursive
parameter, range end, condition name) gives bound `E` /
`E - 1`. The predicate is a bound source, not a
termination proof: the obligation (iterations / depth
within bound) is enforced by the emitted fault
(runtime-assert rung), proven where construction gives
the bound (no check), discharged externally on the
formal rung (loop assert omitted, recursion stub kept
as an unreachable guard, property ledgered), or
truncated only on the saturate opt-in rung (loops and
unit-return recursion; value-returning recursion
saturate is a named error — there is no value to
invent). Symbolic bounds over const generics stay
symbolic for loops (const range plus a code-size cap
assert at `max_unroll`); recursion clone counts need a
literal bound, resolved through configured
const-generic/plain-config values, else a named error.
Every site is ledgered with bound source, bound
expression/value, rung, obligation, fault text, and
code-size blowup (clone count / SV body copies). Named
errors: no bound source, bound over the code-size cap
(`max_unroll` / `max_total_clones`), non-const bound,
symbolic recursion bound without a value, recursion
through `#[latency]`, trait impl, caller effects
(unique call site), state writes, fn-value reference,
macro tokens, or nested fn, and `while let` over a
non-place scrutinee; `dyn`/fn-pointer/heap recursion is
the pre-scan's named rejection. Blackbox and
`#[cfg(test)]` recursion/loops are untouched, ledgered
as a boundary obligation. Within the bound the
transform is combinational and cycle-exact; past it the
named fault replaces the original's divergence or
past-bound computation under a violated obligation —
that delta is ledgered per site, never silent
truncation. Equivalence is original-with-contract-assert
vs transformed differential (directed
bound-1/bound/bound+1 plus random, fault-class matching;
a silent-truncation mutation must be caught), and a
transformed component emits SV through the existing
emitter.

Substitution of operations by stdlib implementations goes
through a registry keyed by **(op, types, latency,
throughput)**: the same op at a different latency or
throughput is a different design. No-match is a named
error listing the nearest entries. The combinational+delay
fallback (combinational entry, result delayed to the
requested response cycle) is opt-in only and emits a
warning into the delta report; it never applies in reverse
(a latency unit cannot serve a combinational request).
Phase 1 was the registry mechanism and skeleton entries.
The float phase (v0.25) registers the real stdlib
substitutions — every combinational float op plus the
iterative `FpDivSqrtCL` latency contracts (F 28 / D 57
cycles, multicycle) — and rewrites float datapaths:
`f32`/`f64` fields, arguments, returns, and locals become
`Bits<32>`/`Bits<64>` IEEE patterns (syntactic type
tracking; untracked float-only operands are assumed `f64`
with an obligation, never silently), `+ - * /`, unary neg,
comparisons, casts, and
`sqrt`/`abs`/`min`/`max`/`is_nan`/`is_infinite`/
`is_finite`/`to_bits`/`from_bits` become helper calls
resolved through the registry (the emitted path is the
registered implementation, spelled `pure::` for CL-body
purity), float literals and associated constants become
`Bits` patterns (state defaults use call-free value
construction), all at RNE (`rm = 0`, the Rust default)
with exception flags discarded as unobservable. NaN
results are canonicalized by the helpers; that delta is
ledgered per site through the registry entry. Float->int
casts preserve Rust saturating semantics (truncate,
out-of-range saturates, NaN -> 0 via an explicit wrapper
check); the delta against raw RISC-V `fcvt` (NaN gives the
largest positive) is named per site. Min/max zero-sign
follows RISC-V `fmin`/`fmax` where Rust leaves it
unspecified. Unsupported float surface (`%`, transcendental
methods, 128-bit `fcvt`, untracked cast sources) is a
named error. At a `#[latency]` site each arithmetic op
resolves at the annotated contract: an exact unit entry
(`FpDivSqrtCL`), or the opt-in comb+delay fallback with
its warning, else a named no-match listing nearest — so
`FpuLatencyCL`'s div 10 pipelined / sqrt 20 multicycle
contracts, which no stdlib unit meets exactly, are
no-matches by default and comb+delay substitutions only
on opt-in. Every transform site, obligation,
warning, and semantic delta is ledgered in the report; an
unledgered delta is a bug class.


## 14. Composition — parameter negotiation (ratchet-compose)

SoC assembly negotiates parameters between generator instances
instead of the parent passing them top-down. A protocol carries
Down (outward to inward), Up (inward to outward), and Edge
(settled) parameter types plus a required interface contract name:
every negotiated node carries a `#[cl_interface]` contract, the
single boundary definition; bare caller/callee groups cannot be
negotiated. Nodes are fixed, derived from opposite-direction
parameters of the same generator (direction runtime-checked by
the builder; same-direction reads are named errors), or boundary
nodes forwarded out of a wrapper. Negotiation is structure check,
acyclic parameter dependency graph (cycle is a named error, no
fixpoint), propagate, per-bind settle, parameter assembly.
Rejection names bind and values. Pending checks are legal only at
boundaries. Const-generic parameters dispatch via `specialize!`
over a per-generator declared specialization set; a negotiated
value outside the set is a named negotiation error, never silent
widening. A negotiated wrapper may be frozen as an IP block:
placement re-settles boundary edges and a changed frozen edge is
a named error; interiors never re-negotiate. A boundary settled
with pending checks may complete at placement only as its
protocol's `frozen_edge_accepts` allows (default exact equality).
Stdlib protocols (queue, bus, address-map allocation over
`QueueIfc`/`BusIfc`/`AddressMapIfc`) ship in ratchet-compose;
address-map base assignment is the pending-boundary completion
case, overlap checked by the allocator over all settled edges.
Settled edges record into the design snapshot and KDB listing
(listing records, not signals). Negotiation lowers
to ordinary construct/bind elaboration unchanged: negotiated
values are elaboration constants, topology-is-config preserved,
no SV/driver impact. The stdlib protocols' settled-edge
guarantees and contract link are formal-gated
(docs/FORMAL_COMPOSE.md). Detail: docs/COMPOSE.md.
