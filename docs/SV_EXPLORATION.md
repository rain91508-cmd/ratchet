# SystemVerilog generation from Ratchet CL — restriction exploration

Status: exploration ruled 2026-12-22 (D1–D10, §11); P0 — subset
checker + layout (§10) — implemented the same day. No emitter exists
yet (P1). This report defines the synthesizable subset, the lowering
of each Ratchet mechanism, how restrictions are enforced, how
equivalence would be verified, and what the current corpus costs.
§12's spec §11 amendment is applied (spec §11 item 1 unparked). Two
audit corrections are folded in: the §3.2 slot next-state equation is
the end-of-ONCE final-version form (the earlier OR-of-events form was
wrong for set-then-consume in one ONCE), and §4 multi-site
`try_call` gets one port group per textual evaluation site (a shared
muxed port group cannot version `ready`/return per site).

Evidence base: `docs/SPEC.md` v0.11, `TODO.md` item 2,
`skills/ratchet-cl-modeling/SKILL.md`, and the corpus
`crates/ratchet-stdlib/src/lib.rs` (664 lines) +
`crates/ratchet-stdlib/src/pipeline.rs` (507 lines): 17 component
definitions, 46 callee/once/commit actions. File:line citations are to
that corpus unless stated.

## 0. Headline

Ratchet is unusually close to synthesizable already, for reasons that
were ruled for other purposes: elaboration-time fixed-size storage,
no allocation, purity enforced, unique call site, interface-only
subcomponent access (TODO 1, landed), derived schedule with ambiguity
rejected, single clock, generated reset (async in SV, D9), overflow pinned.
The corpus census (§9) finds no floats, no recursion, no early
return/`?` in actions, no `#[cl_pure]` helpers, and exactly one
storage-width violation (`usize` round-robin pointer). The hard part
is not the subset; it is one lowering principle (§3.1): **every
observation of pending state happens at a point in the derived
schedule, so slot bits and payload need schedule-versioned
combinational signals**, not one `valid` wire. Unique call site is
what makes that tractable — each interface's `ready` has exactly one
observer point.

## 1. Timing model: CL tick ↔ SV cycle

CL tick is COMMIT then ONCE (spec §6). SV mapping:

- The clock edge ending cycle N is COMMIT of tick N+1: `#[commit]`
  bodies, auto-commit of `#[next]`, invalidation of consumed slots,
  and batch drain effects are register updates sampled from signals
  computed during cycle N.
- ONCE of tick N+1 is the combinational logic of cycle N+1, reading
  state registers as updated by that edge.
- A callee call from a `#[once]` block is a combinational handshake
  evaluation inside cycle N+1 (§4). A testbench/external call is the
  module's top-level port activity for that cycle.
- Reset is **asynchronous, active-high `rst`** (D9, ruled (b) —
  changed from the synchronous recommendation): every synth module
  takes `clk` + async `rst`, state registers are
  `always_ff @(posedge clk or posedge rst)` with the state defaults
  as the async reset values, slots/batches invalidated and `#[next]`
  valid bits cleared under `rst`; Poison registers have no reset
  (D5). CL reset is synchronous and consumes the cycle, so CL↔SV
  equivalence is stated under **edge-aligned reset**: `rst` asserted
  and released aligned to clock edges such that the first ONCE after
  reset sees defaults on both sides; no combinational output is
  required to be meaningful during the reset cycle. Mid-cycle async
  assertion is SV-only behavior with no CL counterpart and is outside
  the equivalence claim.

Consequence: `#[commit]` bodies lower to `always_ff`, `#[once]`
bodies and callee bodies lower to `always_comb` / continuous assigns,
and the derived schedule is the proof that the combinational graph is
acyclic (a schedule cycle is already an elaboration error, spec §5.3 —
the same error, read as "combinational loop").

## 2. Synthesizable subset: types

| Type | SV mapping | Rule |
|---|---|---|
| `Bits<N>` | `logic [N-1:0]` | Direct. Wrap arithmetic matches SV; `slice`→part-select, `concat`→`{}`, `sext`/`zext`→replication, `get`/`set(i)`→bit-select (dynamic index legal), shift ≥ N yields 0 in both. Cap N ≤ 512 stands. |
| `bool` | `logic` | Direct. |
| `u8..u128`, `i8..i128` | `logic [W-1:0]`, `logic signed [W-1:0]` | Width is in the type (spec §1). Signedness must be carried through every operation; mixed-sign arithmetic needs explicit casts in the model, as in Rust. |
| `usize`/`isize` | — | **Excluded from storage, payload, arguments, returns.** Width is target-dependent; there is no width truth. Allowed only where it carries no width: const generics, and index/cast positions (`self.data[self.head as usize]`, lib.rs:59 — the value's width comes from `head: u32`). Corpus violation: `rr_ptr: usize` + `Next<usize>` (lib.rs:506-508) → `u32` or `Bits<..>`. `recv(idx: usize, ..)` family index (lib.rs:525) is port identity, not data — legal. (D2) |
| `f32`/`f64` | — | **Excluded from the subset (MVP).** No FP datapath lowering; a model needing FP carries `Bits<32>`/`Bits<64>` and a blackbox FP unit (D8). Corpus: none. Float `abs` spelling note in spec §1 becomes moot in synth components. |
| `char`, `str`, `String`, `Vec`, maps, `Box`, `dyn`, fn pointers, references | — | Already excluded from storage by spec §1/§2 and the driver; subset inherits. Frozen `Vec<Pending<T>>` is the one sanctioned shape (lib.rs:291, 393, 504): length is known at elaboration, lowers to an array of slots. Recommend the subset accept it via elaboration length, and prefer `[Pending<T>; D]` spelling in new synth code. |
| struct (named fields) | `typedef struct packed` | **Bitstruct packing rule:** fields in declaration order, first field most significant (SV packed-struct convention), total width = sum of field widths, no padding. Nested structs pack recursively. Field access `pkt.instr.op` is a part-select the emitter computes. This is audit row 15's mapping rule. Corpus packets (`FetchPkt` pipeline.rs:112, `DecPkt` :120, `Instr` :53) pack directly. |
| tuple | anonymous packed struct, positional | Same packing, fields named by index. |
| enum, unit variants | `typedef enum logic [W-1:0]`, W = ⌈log2(variants)⌉ | Corpus: `Op` (pipeline.rs:42, 7 variants → 3 bits), `ArbPolicy` (lib.rs:492). Discriminant = declaration order. `match` → `case`; exhaustiveness already checked by rustc. |
| enum, payload variants | packed struct `{tag, payload}` | Payload width = max variant payload width, variants left-aligned (MSB) or right-aligned — pick one (recommend right-aligned/zero-extended, matching `Option` below); inactive payload bits are don't-care. Construction zero-fills; match binds by part-select. No corpus instance; needed before Nova-scale models. |
| `Option<T>` | packed struct `{valid, value}` | Width 1 + W(T). `Some`/`None`, `is_some`, match lower directly. Corpus: locals only (pipeline.rs:246, 334) — legal as combinational temporaries; storage `Option<T>` legal by same rule. `Result<T,E>` analogous (tag + max payload). |
| `[T; N]` | unpacked array `T name [N]` (packed if T is packed and N small — emitter choice, semantics identical) | Arrays of structs: unpacked array of packed struct. Dynamic index = mux/demux; write index = decoder + per-element enable. Corpus: `regs: [i64; 8]` (pipeline.rs:292), queue `data` (lib.rs:24), `log: [u64; 64]` (lib.rs:569). |
| `Poison<T>` / `#[state(uninit)]` | payload register, **no reset assignment** | The init bit is simulation-only state. Divergence, stated plainly: CL `get()` before `set()` faults (poison, spec §1); SV reads X (4-state) or garbage (2-state). Generated assertion `init_q` on every `get()` in simulation closes it where it matters (D5). Corpus: queue data arrays (lib.rs:24, 96, 164). |
| plain config fields | module parameter / `localparam` | Construct-time values are known at elaboration. `policy: ArbPolicy` (lib.rs:511), `base`/`limit: u64` (lib.rs:610-611), `imem: [Instr; 16]` (pipeline.rs:162, → ROM: `initial` block or parameter array). Whether differing config values share one parameterized module or specialize per instance is D6. |
| generic `T`, const generics | monomorphized module per concrete instantiation | `BypassQueueCL<FetchPkt, 2>` and `BypassQueueCL<u64, 4>` are two modules (or one parameterized by width if payloads pack to a width — only when T is opaque data; struct payloads need the packed type). Recommend specialize; parameterize only const generics that are pure sizes. |
| `Pending<T>`, `PendingBatch<T,N>`, `Next<T>` | §3 | Not data types; mechanism lowering. |
| `Caller<A,R>`, `CompHandle<T>` | ports / instance (§4, §6) | Already banned as data by TODO 1. |

What models must change: `usize`/`isize` storage → sized ints or
`Bits<N>`; floats → `Bits` + blackbox; payload enums get the packing
rule above (no model change, emitter rule); config fields must be
elaboration-known (already true by construction).

## 3. Mechanism lowering

### 3.1 The versioning principle

In CL, actions run in schedule order and each reads pending state as
of its schedule point. In SV everything is combinational within the
cycle. The bridge: for each slot/batch, the emitter produces
**versioned signals** along the schedule — `valid`/`consumed`/payload
as seen before the setting action, after it, after the consuming
action, after a payload-write — and each reader wires to the version
at its schedule point. Program order inside one action versions the
same way (statement sequence = SSA chain). This is exact because the
schedule DAG totally orders every observable pair (spec §5); unordered
pairs are unobservable by construction, so any wiring consistent with
the DAG is correct. The derived schedule is therefore not just an
ordering proof; it is the emitter's wiring plan.

### 3.2 Pending slot

Registers: `valid_q`, `payload_q`. `consumed` needs no register in
the common case: it is a combinational claim signal within the cycle,
and its only cross-cycle effect is clearing `valid_q` at the edge.
(If a slot is consumed in ONCE and a guard in a later-scheduled action
tests `consumed()`, that is the combinational claim version — §3.1.)

- `set(v)` in ONCE: `set_fire`, `set_data` combinational signals from
  the unique setting action's program point. Next-state is the
  **end-of-ONCE final-version form**: let `final_valid` /
  `final_payload` / `final_consumed` be the slot's valid bit, payload,
  and consumed claim as versioned after the last action in the
  schedule that touches the slot this cycle. Then
  `valid_d = final_valid && !final_consumed`, and `payload_d` is the
  final payload version when `valid_d`, don't-care otherwise. This
  is the only correct form: an OR-of-events equation
  (`set_fire || (valid_q && !clear)`) is wrong for set-then-consume
  in one ONCE — e.g. IncrStage `out.set(..)` then `out.consume()` in
  the same `#[once]` must leave the slot invalid next cycle
  (`final_consumed = 1` ⇒ `valid_d = 0`), where the OR form would
  resurrect it. Set on a valid-consumed slot (same-cycle refill,
  pipe direction) is likewise just the final version: valid,
  unconsumed, new payload. Reset (async, D9) overrides to invalid.
- Readers: `valid()` at a schedule point before the setter wires to
  `valid_q && !clear_before_point`; after the setter, to
  `valid_q || set_fire` (bypass forwarding). `peek()` similarly muxes
  `set_data` over `payload_q`. `vis = pipe` is precisely "readers
  wire to the pre-set version"; `vis = bypass` is "readers wire to
  the post-set version". The class stops being a scheduling hint and
  becomes the wiring rule — which is what it always meant.
- `consume()`: claim signal from the unique consumer action;
  returns the payload version at that point. Unique consumer =
  single driver for `clear`. Readers are order-free against consume
  (spec §1) because consume does not change the payload/valid
  versions, only the consumed-test version.
- `peek_mut()` payload-write: a payload version between set and
  consume; `payload_d` takes the final version if the slot survives
  the cycle. Sequenced before consume by spec §5, so the consumer
  wires to the mutated version.
- Refill bubble: under `bypass`, the setting action precedes the
  consumer, so the caller's `ready` (§4) is evaluated at a point
  before the claim exists — `ready = !valid_q` (plus guard), **not**
  `!valid_q || claim`. Same-cycle refill is impossible in CL
  (spec §5) and the wiring must not invent it. Under `pipe`
  (setter after consumer), `ready = !valid_q || claim` and refill
  works. This is the one place a naive ready/valid translation
  silently changes latency; versioning gets it right by construction.
- Skid shape: a slot whose consumer is `#[commit]` is exactly a
  1-deep skid buffer: `valid_q`/`payload_q` registers, combinational
  ready from `valid_q`, drain at the edge. A slot consumed in ONCE
  with bypass readers is a forwarding register. Both are the same
  equations with different version wiring.

### 3.3 Pending batch

Registers: `entries_q[N]`, `count_q` (width ⌈log2(N+1)⌉).
`push` from k pushing actions (order witnessed, spec §1): append
signals versioned by pusher order — pusher j writes index
`count_at_its_point`, count version increments. `len()` readers wire
to the count version at their point (guard arithmetic over lens is
combinational add/compare). `drain()`/`clear()` claim: `count_d = 0`
plus pushes sequenced after the drain; entries beyond the new count
are don't-care (stale, as in FST trace). Entry reads mux over
`entries_q` and same-cycle push data by index compare. Unique
consumer = single driver for the drain claim. Commit-phase drain
(the Nova shape) is the simple case: count clears at the edge,
entries are sampled by the clocked process.

### 3.4 `Next<T>` and commit

`x_next` is a combinational value + valid signal pair produced in
ONCE (single writer = single driver; unwritten = valid 0, hold).
Auto-commit: `x_d = x_next_valid ? x_next_value : x_q`, overridden
by an explicit `#[commit]` write to `x` (priority mux, auto-commit
first per spec §6). `take()` in ONCE clears the valid signal version
seen by auto-commit (forwarding suppresses the register write).
Standalone `next` read in `#[commit]`: the clocked process samples
the combinational value signal at the edge — no extra register.
`#[commit]` body → `always_ff` with nonblocking assigns; commit
reading own state reads `x_q`; commit reading an auto-committed
field reads the **new** value (spec §6), i.e. wires to the
`x_next` mux output, not `x_q` — a named special case in the
emitter. Commit blocks writing disjoint state (checked) = disjoint
register sets; no cross-component commit order exists to preserve.
Array pairing `Next<[i64;8]>` (pipeline.rs:293-294): whole-array
value signal, per-element register enables from the single valid bit;
element write `nr[rd] = result` inside the once block is
combinational array update (mux per element) before the set.

### 3.5 Once blocks, callees, guards

`#[once]` → `always_comb` (or assigns) computing next-state
contributions, call fires, and next-values. A callee body is
combinational logic in the **callee's** module, driven by the call's
valid/arg signals, producing ready/return/set signals — it is not
inlined into the caller; the module boundary is the interface (§6).
Guard expression → combinational ready conjunct over state registers
and versioned pending tests (§3.1). Guard arithmetic is ordinary
combinational logic; the `free > a.len() + b.len()` spelling
(spec §3) lowers as written.

## 4. Interface lowering: ready/valid

Each callee method becomes a port group on the callee module:

```
input  logic        <m>_valid     // caller asserts when calling
output logic        <m>_ready     // derived rdy, at the call point
input  <Arg>        <m>_arg       // omitted for ()
output <Ret>        <m>_ret       // omitted for ()
fire = <m>_valid && <m>_ready
```

- `try_call(args)` at a program point: `<m>_valid` asserted under
  the enclosing control conditions, `<m>_arg` driven, result
  `Some(ret)` iff `ready`, side effects (slot sets in the callee)
  gated by `fire`. Multiple evaluation sites to the same method in
  one action (legal, program order) each get **their own port group**
  — one per textual evaluation site (`call` / `try_call` / `rdy`
  each): `ready` and the return value are versioned per site (§3.1),
  so a shared port group with muxed valid/arg is insufficient — the
  second site must observe the callee state as versioned after the
  first site's fire, which one `ready`/`ret` pair cannot express.
  The callee internally chains the sites in program order
  (`fire_1` versions the state `ready_2` is computed from, and so
  on; multi-site intra-action priority is program order). Note the
  unique-calling-action rule is about the calling **action**, not
  the textual site: all sites of one method live in one action, so
  no other action drives any of the port groups. Single driver per
  port group is a theorem, not a convention.
- `call(args)`: same wiring (own port group), plus a simulation
  assertion `ready` when reached (the CL fault). `rdy()`: own port
  group, reads the ready version at that point, asserts no valid.
- Return value: combinational output from callee state/pending
  versions at the call point — `deq` returning `data[head]` or the
  bypass `push_req` payload (lib.rs:53-61) is a mux, ready-gated
  only for validity, not for value computation.
- Pure query callee (sets nothing, e.g. `retired_count`
  pipeline.rs:444): ready = guard (usually 1), ret = combinational
  read. Still a port group; no special case.
- `vis` on the setting method selects reader wiring inside the
  callee (§3.2); it does not appear on the port. The latency
  contract (bypass = same-cycle visibility, pipe = registered) is
  exactly the combinational-vs-registered path distinction.
- Indexed family `recv[i]`: N port groups (generate / array of
  ports), i is bind-time identity. Corpus: `ArbiterCL::recv`
  (lib.rs:524). Dynamic caller array `send[idx]`: one textual site
  demuxes valid/arg to the selected instance's port and muxes
  ready/ret back — combinational, index width from the array size.
- Arbiter: an ordinary component; its `arbitrate` once block
  (lib.rs:530-549) is priority/round-robin combinational logic plus
  `rr_ptr` register. No emitter special case — that is the point of
  explicit arbitration (spec §3).
- Forwarded interface (parent `#[caller]` bound to child's callee,
  lib.rs:658, pipeline.rs:501): port group passes through the parent
  module boundary unchanged (assign valid/arg down, ready/ret up).

## 5. Control flow and operators

- `if`/`else`, `match` (expression or statement): mux / `case`.
  Match guards (`Some(x) if ..`) — restrict in subset (rewrite as
  nested if); corpus has none. Wildcard arms fine.
- Loops: `for` over elaboration-constant ranges and `while` with a
  statically provable bound unroll completely. Corpus shapes:
  countdown `while i > 0 { i -= 1; .. }` over const D
  (lib.rs:330, 423) and bounded scan with `break`
  `while k < N { ..; if hit { break } }` (lib.rs:536-548) — break
  lowers to a done flag gating later iterations. Data-dependent
  termination (`while !valid {}` with no bound) is excluded: no
  unroll exists. Iterator adapters over fixed arrays
  (`fold`/`map`/`any` with checked closures) unroll identically.
  Loop-carried values are SSA versions; interface calls inside a
  loop unroll to per-iteration fire signals in program order
  (summary push-site counting already treats a loop as one site for
  rdy; the emitter unrolls executions — a push loop that can exceed
  capacity faults in CL and asserts in SV, §5 assertions).
- Recursion: excluded, in helpers and actions. Call graph must be
  acyclic; driver checks (§7). Corpus: none. (Audit row 74:
  termination is convention today; subset makes it a check.)
- Early `return`: in pure helpers, free (SV function). In
  once/callee/commit, lowers via done-flag gating of subsequent
  statements — but a return **after** an interface call whose fire
  must be suppressed on the return path is just control conditions
  on valid (§4). Recommend: allow early return, emitter handles by
  structured gating; ban `?` in actions for MVP (it is return +
  Option plumbing; corpus has none). (D7)
- Division/modulo: SV `/` and `%` are synthesizable but expensive.
  Semantics match for truncating division (Rust and SV both truncate
  toward zero; remainder sign follows dividend in both). Divisor
  zero: CL faults, SV yields X — generated assertion. Corpus:
  `a / b` execute (pipeline.rs:375, a real divider if synthesized —
  the model already pays DIV_LATENCY cycles for it, so a multi-cycle
  blackbox divider is the honest lowering; combinational `/` is the
  MVP simplification, flagged), `% N` head/tail (lib.rs:76, 86, …)
  and `% N` arbiter (lib.rs:537, 541) — free when N is a power of
  two, a divider otherwise. Recommend: allow, emit a cost report
  listing every div/mod site, assertion on zero divisor. (D4)
- Shifts: `Bits<N>` shifts match SV (≥ N → 0). Plain-int shift
  amount ≥ width faults in CL, yields 0 in SV: assertion, or
  restrict amount type width < log2(width). Corpus: no shifts.
- Overflow: plain `+ - *` and unary `-` fault on overflow in CL
  (pinned, spec §1); SV wraps. Equivalence holds exactly on
  executions that do not overflow. Options: (a) generated overflow
  assertions in simulation/formal, synthesis wraps — divergence is
  caught, not silent; (b) require `wrapping_*`/`Bits` spelling for
  every arithmetic op in synth components — corpus counters
  (`count += 1` lib.rs:87, `pc + 1` pipeline.rs:195, `a + b`
  pipeline.rs:373) would all need respelling, and the fault
  semantics the model was verified under would change. Recommend
  (a). `saturating_*`/`checked_*`/`overflowing_*` lower to
  compare-and-select / Option construction. (D3)
- Indexing out of bounds: CL faults; SV address truncation aliases.
  `regs[pkt.instr.rs1 as usize]` (pipeline.rs:369) with `rs1: u8`
  into 8 entries must assert `rs1 < 8`, not truncate to 3 bits.
  Generated bounds assertions on every dynamic index whose type
  width exceeds the array size. (Same D3 mechanism.)
- `assert!`/`panic!`: immediate assertions in simulation, ignored
  by synthesis. Side-effecting assert — `assert!(try_call(..)
  .is_some(), ..)` (pipeline.rs:390, 396) — lowers the call
  unconditionally at its program point and asserts `ready`
  separately; the assertion must never gate the fire.
- Contract faults (peek/consume invalid, set valid-unconsumed,
  push full, call with rdy false, Poison get uninit): generated
  assertions on the corresponding fire/version signals. Derived
  `rdy` makes interface-reachable ones unreachable by construction;
  internal ones are model bugs CL would fault on, so SV must not
  silently proceed. All assertions under one `ifdef`/bind so
  synthesis sees clean RTL (D3/D5).

## 6. Helpers, hierarchy, reset, patterns

- `#[cl_pure]` helpers → SV `function automatic` (combinational),
  inlined or emitted once per specialization. `&T` parameter =
  input; exactly-one-`&mut` single-field form = the field's version
  chain threaded through the call (function takes version in,
  returns version out; for a pending field, the summary parts say
  which signals). Closures inline at the adapter unroll. Corpus has
  no helpers — this is unexercised by the census and must be in the
  MVP fixture set, not assumed.
- Hierarchy: subcomponent = module instance; `bind` = port wiring;
  TODO 1 (interface-only access) is the precondition that makes
  every cross-module signal an interface port group — there is no
  hierarchical reference to lower. Top with empty `#[cl_impl]`
  (lib.rs:663, pipeline.rs:506) = pure wiring module. Arrays of
  components = generate instances; caller arrays = port arrays.
- Reset: **asynchronous** (D9 ruled (b)), generated from defaults
  (§1): `always_ff @(posedge clk or posedge rst)`, state defaults
  are the async reset values. `uninit`/Poison fields get no reset
  assignment (D5). Pending valid bits and batch counts reset to 0;
  payload registers need no reset (valid gates them) — no payload
  reset (area, and X-propagation honesty in 4-state sim).
  Equivalence under edge-aligned reset only (§1). Power-on = reset,
  as ruled.
- Patterns: multi-cycle unit (execute DIV: `cur` slot + `div_rem`
  counter + next fields, pipeline.rs:296-312) lowers as-is — FSM is
  state + next logic, no new idiom. Counters, holding slots
  (decode `held`, pipeline.rs:217), flush tagging (`fresh` bit) all
  lower as ordinary state/pending. What does **not** lower: a
  data-dependent-latency operation modeled as a blocking helper
  loop (excluded by loop rule — must be state machine + counter, as
  DIV already is), and queue flush (absent from stdlib for CL
  reasons; in SV it would be a clear signal on valid bits — the
  unique-consumer obstacle is CL-side, emitter-side trivial once
  the CL semantics exist).

## 7. Enforcement

Same three layers as purity/TODO 1; subset is opt-in per component
(D1), because testbench-shaped components (SinkCL log, RetireSinkCL)
are legitimate CL that should never synthesize, and a whole-design
rule would ban them from the repo's own corpus.

- **Marker**: `#[cl_component(synth)]` (D1 ruled (a));
  `#[cl_component(blackbox)]` is the D8 declaration form (P0:
  declaration + closure + port subset/layout only; the CL body
  remains the simulation model, the emitter will substitute external
  SV). Closure: every subcomponent a synth component holds a handle
  to is `synth` or `blackbox`; a non-synth child inside a synth
  parent is an elaboration error naming the path. A caller interface
  bound to a non-synth component is not a child — it is an external
  (testbench/downstream) interface, so e.g. a synth execute stage
  may retire into an unmarked sink.
- **Macro layer** (syntactic, compile error): float/`usize`/`isize`/
  `char` type names in synth storage/payload/signatures; `?` and
  match guards in synth actions; loop forms outside the bounded
  shapes; recursion-shaped self-call by name (backstop in driver).
  Errors name component, field/site, rule, and legal alternative —
  the TODO 1 error shape.
- **Driver layer** (resolved types + MIR, pinned nightly): alias-
  hidden float/usize in storage (the storage walk already resolves
  types; add width-truth and float rules for synth-marked fields);
  call-graph cycle check over marked actions/helpers (recursion);
  MIR op census for div/mod/shift sites feeding the cost report;
  payload-enum/struct layout computation from resolved ADT fields
  (packing widths cannot be syntactic — generics). Markers extend
  the existing `ratchet_cl::` tool attributes with a synth marker.
- **Elaboration layer**: instance graph, bind graph, cfg/config
  values, frozen-vec lengths, schedule DAG — the emitter's input is
  the elaborated design, so emission is an elaboration-time pass
  over `Sim` state, not a source-to-source translation. This needs
  the elaborator to expose instance/bind/schedule structure it
  currently keeps internal (`crates/ratchet/src/sim.rs` schedule is
  private; `schedule_listing()` is the only view).
- **Emitter route** (D10): (a) syn-AST lowering in a new
  `ratchet-sv` crate, reusing derive's body grammar knowledge —
  source-faithful names/structure, but types/layouts need the
  driver or a layout trait; (b) MIR lowering in the driver —
  typed and monomorphized, but structure/names largely gone,
  nightly-pinned, and statement versioning must be reconstructed
  from basic blocks. Recommend (a) for bodies + driver/layout
  pass for types: the body grammar is already restricted to
  syntactic field paths (spec §2), which is exactly what makes
  AST lowering sound here.

## 8. Equivalence verification

Named fixture: **CL-vs-SV equivalence** (TODO item 2, audit row 73:
neither side's verification gates the other). Plan:

- **Simulators on whss5** (checked 2026-12-22): Verilator 5.020 at
  `/Local/chenpeng/verilator/root/usr/bin/verilator` (extracted .deb,
  runs; not on PATH), Icarus Verilog 14.0-devel at
  `/Local/chenpeng/iverilog-install/bin/iverilog` (not on PATH). No
  yosys found. Verilator is primary: fast, full SV packed
  struct/enum support, `--trace-fst` writes FST directly. It is
  2-state — X from uninit/Poison reads becomes 0/random, masking
  exactly the divergence §2 flags; generated assertions (D3/D5)
  are the mitigation, plus Icarus as secondary 4-state X-check on
  the same RTL where its SV subset allows (packed structs/enums
  are the risk; if Icarus rejects the emitted subset, that is a
  finding about the emitter's SV dialect, recorded, not silently
  dropped).
- **Stimulus**: one vector source drives both sides. External
  interfaces of the top (testbench pseudo-actions, spec §9) become
  top ports; a generated SV testbench applies per-cycle
  valid/arg and samples ready/ret, driven by the same sequence the
  CL test applies via `tick_with`/`tick_parts`. Random stimulus
  with ready/valid protocol discipline (valid held until fire)
  for queues/arbiter; the pipeline demo program for the pipeline.
- **Comparison**: per cycle, (1) external fire/ret values,
  (2) internal state/pending/next values mapped by the FST trace
  naming (§9.1 flattening already defines leaf names/widths —
  emitter signal naming should match it, so CL FST and Verilator
  FST diff leaf-by-leaf via the existing wellen reader). Reset
  cycle alignment per §1. Mismatch reports first divergent
  cycle/signal with both values.
- **Corpus gates**: Bypass/Pipe/Normal queue latency and
  backpressure, DelayPipe D=0/1/3, Arbiter fixed/round-robin,
  IncrStage, pipeline 23-cycle retire sequence — the existing
  acceptance tests re-run as equivalence fixtures. Sched-seed
  invariance on the CL side already proves the SV wiring choice
  among linear extensions cannot matter.

## 9. Corpus census

17 components, 46 actions, 1,171 lines (lib.rs + pipeline.rs).

Already in subset, no change: 14 of 17 components modulo generic
monomorphization and frozen-`Vec<Pending>` length. That includes
all three queues, IncrStage, all four delay pipes, SourceCL,
Fetch/Decode/Execute, and both tops (wiring modules).

Violations / decisions, complete list:

| Site | Issue | Disposition |
|---|---|---|
| lib.rs:506-508 `rr_ptr: usize`, `Next<usize>` | usize storage | Model change to `u32` (1 component: ArbiterCL). |
| lib.rs:291, 393, 504 `Vec<Pending<T>>` | frozen vec | Accept via elaboration length; prefer array spelling. |
| lib.rs:24, 96, 164 `[Poison<T>; N]` | uninit data | Lower no-reset + init assertion (D5). |
| pipeline.rs:375 `a / b` | divider | Allow + cost report, or blackbox multi-cycle (D4). |
| lib.rs:76, 86, 139, 149, 207, 217 `% N`; lib.rs:537, 541 `% N` | modulo | Free if N power of two; cost report otherwise (D4). |
| pipeline.rs:390, 396 side-effecting `assert!(try_call..)` | assert lowering | Fire unconditional, assert ready separately. |
| lib.rs:511 `policy`, 610-611 `base`/`limit`, pipeline.rs:162 `imem` | config fields | Parameter/specialize (D6); imem → ROM. |
| lib.rs:569, pipeline.rs:419-421 log arrays + count index | TB-shaped state | Synthesizable but pointless; mark non-synth (D1). SinkCL/RetireSinkCL excluded from synth corpus. |
| pipeline.rs:369-370, 382 index by `u8` into `[i64;8]` | OOB aliasing | Bounds assertion (D3). |
| counters `+= 1` throughout | overflow fault vs wrap | Overflow assertions (D3). |
| pipeline.rs:246, 334 `Option<DecPkt>` locals | — | Legal (packed valid+payload). |
| lib.rs:330, 423, 536 bounded `while`, `break` :545 | — | Legal unroll shapes. |
| generic `T` queues/pipes/arbiter | monomorphize | Per-instantiation modules. |

Absent from corpus (subset rules unexercised, must enter via MVP
fixtures): floats, `Bits<N>` in stdlib (tests only), `PendingBatch`
(tests only), `#[cl_pure]` helpers and `&mut` form, payload enums,
early return, `?`, shifts, recursion, caller arrays with dynamic
index, multi-push batches. The census therefore proves the subset
fits the corpus; it does not prove the emitter handles the language.
MVP scope (§10) is set accordingly.

## 10. Recommended MVP and phases

Sizes are rough, against precedent: ratchet-derive is 5,913 lines;
the driver is one main.rs; trace flattening 472 lines.

- **P0 — subset checker + layout** (no emitter): `synth` marker,
  macro + driver checks (§7), packed-layout computation, cost
  report (div/mod/shift sites). Corpus: ArbiterCL `rr_ptr` fix,
  synth markers on 14 components. ~600-900 lines. Gate: corpus
  checks clean; negative fixtures per rule. **Landed 2026-12-22**
  (uncommitted at landing): marker + `blackbox` declaration,
  macro/driver subset layers, layout API in `ratchet::sv` plus the
  driver layout pass, elaboration closure, mandatory div/mod cost
  report (driver + `Sim::sv_report`), corpus marked 14/17
  (SinkCL/RetireSinkCL testbench-shaped and TopPipelineCL, which
  holds the retire sink, unmarked).
- **P1 — single-component emitter**: state/next/pending slot,
  callee/caller port groups, guards, once/commit, versioning
  (§3.1) within one module. Fixtures: IncrStage, PipeQueueCL,
  BypassQueueCL (bypass wiring + refill bubble), helper/`&mut`
  fixture, payload-enum fixture. Verilator equivalence harness
  (§8). ~1,500-2,500 lines. Gate: queue/IncrStage equivalence
  green, FST leaf diff empty.
- **P2 — hierarchy**: instances, bind wiring, forwarding, families,
  caller arrays, arbiter, delay pipes. Fixture: full pipeline
  equivalence (23 cycles, retire sequence, flush). ~800-1,200
  lines. Gate: pipeline equivalence green; Icarus X-check attempted
  and result recorded.
- **P3 — batch + hardening**: PendingBatch lowering, assertions
  package (overflow/bounds/contract/Poison), blackbox declaration
  (D8), SV dialect lint (verilator `--lint-only -Wall` clean),
  skill/spec documentation of the subset. ~600-1,000 lines.

Total ≈ 3,500-5,600 lines plus fixtures. The versioning machinery
(P1) is the risk concentrator; everything else is breadth.

## 11. Decisions — ruled 2026-12-22

- **D1. Opt-in scope.** (a) Per-component `#[cl_component(synth)]`
  **Ruled 2026-12-22: (a)** per-component marker, closure at elaboration, blackbox escape.
  marker, closure checked at elaboration, blackbox escape (D8);
  (b) whole-design: every component in a synth top must be in
  subset, no marker. Recommend (a): TB-shaped components stay
  legal CL; subset cost is paid only where synthesis is intended.
- **D2. `usize`/`isize`.** (a) Banned in storage/payload/ports,
  **Ruled 2026-12-22: (a)** banned in storage/payload/ports, allowed index/cast/const.
  allowed in index/cast/const positions; (b) mapped to a target
  width parameter (default 64). Recommend (a): width truth is the
  language's stated principle (spec §1); (b) reintroduces silent
  width dependence. Corpus cost: one field.
- **D3. Fault semantics in SV** (overflow, OOB index, shift,
  **Ruled 2026-12-22: (a)** generated assertions, synthesis wraps.
  contract faults, div-by-zero). (a) Generated assertions,
  synthesis wraps/truncates; (b) respell arithmetic to
  `wrapping_*` in synth components; (c) silent wrap. Recommend
  (a); (c) is the silent-divergence class this project keeps
  rejecting.
- **D4. Division/modulo.** (a) Allow, cost-report every site;
  **Ruled 2026-12-22: (a)** allow + mandatory cost report.
  (b) ban non-constant divisor/modulus in subset; (c) allow only
  power-of-two modulus and blackbox division. Recommend (a) for
  MVP with the report mandatory; revisit when a real datapath
  (Nova) hits it.
- **D5. Poison/uninit.** (a) No-reset register + init assertion on
  **Ruled 2026-12-22: (a)** no-reset register + init assertion.
  `get()`; (b) no-reset, no assertion (X propagates in 4-state,
  garbage in Verilator); (c) ban Poison in synth components
  (valid-bit arrays instead). Recommend (a).
- **D6. Config values.** (a) Specialize module per instance config;
  **Ruled 2026-12-22: (a)** specialize module per instance config.
  (b) parameterize (parameters for scalars, parameter arrays /
  `initial` for ROM). Recommend (a) for MVP (emitter already runs
  at elaboration with concrete values), (b) when module reuse
  across configs is demanded.
- **D7. Early return / `?` in actions.** (a) Allow return
  **Ruled 2026-12-22: (a)** allow return, ban `?` in MVP.
  (done-flag gating), ban `?` in MVP; (b) ban both; (c) allow
  both. Recommend (a).
- **D8. Blackbox.** (a) Declared blackbox component: interface
  **Ruled 2026-12-22: (a)** declared blackbox component.
  port groups generated, body supplied as external SV (FP units,
  dividers, SRAM macros); (b) no blackbox, subset is closed.
  Recommend (a) — without it the first FP/SRAM need forks the
  design.
- **D9. Clock/reset ports.** (a) `clk` + synchronous active-high
  **Ruled 2026-12-22: (b) async reset** (changed from the (a) recommendation): `clk` + async active-high `rst`, `always_ff @(posedge clk or posedge rst)`, state defaults are the async reset values, equivalence under edge-aligned reset (CL reset is synchronous and consumes the cycle), Poison registers no-reset.
  `rst` on every synth module; (b) async reset; (c) no reset port,
  initial values only. Recommend (a): matches ruled sync-reset
  semantics (spec §6); (c) is FPGA-only.
- **D10. Emitter route.** (a) syn-AST body lowering in new
  **Ruled 2026-12-22: (a)** syn-AST emitter in a new `ratchet-sv` crate + driver layout pass (P1; P0 defines the layout API).
  `ratchet-sv` crate + driver/layout pass for resolved types;
  (b) MIR lowering in the pinned-nightly driver. Recommend (a):
  names/structure preserved, stable toolchain for the emitter,
  body grammar already restricted to make AST lowering sound.

## 12. Spec §11 amendment (applied 2026-12-22)

Applied to spec §11 item 1 (formerly "CL→RTL bridging … Parked by
ruling 2026-12-21"), in substance:

> 1. CL→RTL generation: **unparked by ruling 2026-12-22** for the
>    restriction exploration (TODO item 2); the synthesizable
>    subset and lowering are defined in `docs/SV_EXPLORATION.md`
>    and, once ruled, in §13. The expected mappings recorded here
>    in 2026-12-21 — callee interface ↔ ready/valid, `vis = bypass`
>    ↔ combinational path, `vis = pipe` ↔ registered path, method
>    return ↔ output data, pending slot ↔ skid buffer — are
>    confirmed by the exploration with one correction: `ready` is
>    versioned at the unique caller's schedule point, so a bypass
>    slot's same-cycle refill bubble is preserved rather than
>    optimized away. Manual adapter components (PyMTL3 bridging)
>    remain out of scope; generation replaces them.

§10's "`@update` … RTL level, separate spec" and "`sim_tick`
double execution" lines stand; generated SV is not an RTL level
in the model, it is an output of the CL level.
