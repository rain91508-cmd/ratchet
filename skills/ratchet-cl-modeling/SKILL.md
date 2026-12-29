---
name: ratchet-cl-modeling
description: Write cycle-level (CL) hardware models in Ratchet, a Rust modeling language with derived scheduling, two-bit pending slots, and enforced purity. Use when creating or modifying Ratchet components, interfaces, queues, pipelines, arbiters, or testbenches.
---

# Ratchet CL Modeling

Ratchet models hardware one cycle at a time. A component is a Rust struct with classified
fields; behavior lives in callee methods, `#[once]` blocks, and `#[commit]` blocks. The
elaborator derives each action's effects from its body, constructs the within-cycle schedule,
and rejects any model whose result would depend on action order. You never declare read/write
sets and never write a schedule. Calls never block — a callee accepts now or the caller retries
next cycle; waiting is state, not control flow. Every hand-off goes through a pending slot or a
queue; nothing is silently dropped or overwritten. State changes only at the cycle edge
(COMMIT). An ambiguity rejection means an unstated ordering choice: state it (visibility class
or witness) or restructure, never reorder code around it.

## 1. Components and fields

```rust
use ratchet::{bind, Bits, Caller, Next, Pending, PendingBatch, Poison, Sim};
use ratchet::{cl_component, cl_impl};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pkt {
    pub addr: Bits<37>,
    pub data: u64,
}

#[cl_component]
pub struct Stage {
    #[state(default = 0)]
    pub count: u64,                    // register; default IS the reset value
    #[next]
    pub count_next: Next<u64>,         // paired next value, auto-commits
    #[state(uninit)]
    pub mem: [Poison<u64>; 256],       // SRAM contents; poison until written
    #[pending(vis = bypass)]
    pub req: Pending<Pkt>,             // input hand-off slot
    #[pending(vis = bypass)]
    pub out: Pending<Pkt>,             // output holding slot
    #[caller]
    pub send: Caller<Pkt, ()>,         // downstream interface
    pub depth: usize,                  // plain field: construct-time config
}

impl Stage {
    pub fn construct(depth: usize) -> Self {
        Self::cl_new(depth)            // plain fields, in declaration order
    }
}
```

Field classes — choose by lifetime:

| Class | Holds | Written by | Read by |
|---|---|---|---|
| `#[state(default = e)]` | register / architectural state | `#[commit]`, auto-commit | all phases |
| `#[state(uninit)]` | memory contents, no reset value | `#[commit]` via `.set(v)` | `.get()`; read-before-write panics (poison) |
| `#[pending]` | one in-flight hand-off, `Pending<T: Copy>`; or a capped request batch, `PendingBatch<T: Copy, N>` | callee / `#[once]` set/push | peek/consume, drain; batch `len()` is control state |
| `#[next]` | this cycle's next value, `Next<T: Copy>` | one `#[once]` block | `#[once]`, `#[commit]` |
| `#[caller]` | downstream interface handle | `bind` at construct | `#[once]` calls only |
| plain (no attribute) | config, tables, subcomponent handles | construct only | config: all phases (read-only); handles: construct/bind/testbench only, never actions (§8) |

Rules:

- The state default is the reset value; there is no reset branch. Construction starts in the
default state; generated reset restores defaults, invalidates pending slots, clears next valid
bits. Power-on ≠ reset is inexpressible — model it with a boot-value field consumed on the first
cycle. Defaults are value construction only: literals, arrays of literals, `Bits::<37>::ZERO`;
no calls or macros.
- `uninit` is for storage with no hardware reset value. Track validity explicitly (valid-bit
array beside the data) if a read may hit an unwritten location; do not read and hope.
- Storage is elaboration-time fixed-size only: scalars, `Bits<N>`, `[T; N]`,
structs/enums/tuples of fixed-size parts. No `Vec`, `HashMap`, `String`, `Box`, `dyn`, fn
pointers, raw pointers, interior mutability (`RefCell`/`Cell`/`Rc`/`Mutex`/atomics) in component
fields. A bounded collection is a fixed array plus an explicit `#[state]` count; associative
lookup is a fixed array searched explicitly.
- The one sanctioned dynamic shape: `Vec<Pending<T>>` / `Vec<PendingBatch<T, N>>` /
`Vec<Next<T>>` / `Vec<Caller<A, R>>` / `Vec<CompHandle<T>>`
sized in `construct` and frozen before registration (slot/caller arrays); never resize after.
Sizes come from const generics or construct arguments; structure cannot change during simulation
— model occupancy with counts and valid bits.
- Message/payload types are plain structs/enums deriving `Clone, Copy` (pending payloads must be
`Copy`), `Debug`, `PartialEq` as needed. Generic payload types need `T: Copy + 'static`.
- Subcomponents are `CompHandle<T>` plain fields, registered with `sim.add` and bound in the
top's construct (see §8). Arrays of components: `[CompHandle<T>; N]` or frozen
`Vec<CompHandle<T>>`, one `sim.add` per element. Holding handles is legal; touching them in
an action body is not — interface-only access, §8.
- One `#[cl_impl]` per component. Methods inside carry `#[callee]`, `#[once]`, or `#[commit]`;
unannotated methods are pure helpers (must not write fields — enforced).

## 2. Interfaces: callee, caller, bind

A callee method is an input port. A caller field is an output port bound to another component's
callee method.

```rust
#[cl_impl]
impl Stage {
    // No explicit guard: rdy is derived (req invalid-or-consumed).
    // vis = bypass: producer sequenced before readers of req,
    // so the request is processed in the cycle it arrives.
    #[callee(vis = bypass)]
    pub fn recv(&mut self, pkt: Pkt) {
        self.req.set(pkt);
    }

    #[once]
    pub fn up_process(&mut self) {
        if self.req.valid() && !self.out.valid() {
            let pkt = self.req.consume();
            self.out.set(pkt);
            self.count_next.set(self.count + 1);
        }
        // else: req holds the request; recv's derived rdy falls.
    }

    #[once]
    pub fn up_send(&mut self) {
        if self.out.valid() && self.send.try_call(self.out.peek()).is_some() {
            self.out.consume();
        }
        // else: held in `out` for a later cycle; nothing is lost.
    }
    // No #[commit] needed: count := count_next auto-commits.
}
```

Derived `rdy` — you do not compute readiness by hand:

```
rdy(method) = (every pending slot the body set-writes is
               invalid-or-consumed)
              ∧ (every batch the body pushes to has room:
               len() < N for one push)
              ∧ explicit guard
```

- A slot the body frees on every path before setting (dominating `try_consume()`, or dominating
`consume()` plus a guard implying entry validity) is excluded — replace-style methods stay
ready. Likewise pushes after a dominating `drain()` need only batch capacity.
- Explicit guard: `#[callee(rdy = expr)]`. The expression may read `#[state]` fields, test
pending `valid()`/`consumed()`, and read batch occupancy (`batch.len()`/`is_empty()`/`is_full()`
— control state); never payload values or batch entries. Example: `rdy = self.count < N as u32 ||
self.pop_req.valid()`. Free-capacity example: `rdy = self.free_count > self.alloc_batch.len() +
self.insert_batch.len()` (spell with `>` so the guard cannot underflow).
- Return values are synchronous: `deq() -> T` returns in the call cycle. A send-style method
returns `()`.
- A callee body may set/peek/consume its own slots and read state. It may not call caller
interfaces and may not write state.

Visibility class `vis` — the latency contract of a hand-off, declared on the setting callee
method (or on an internal slot field):

- `vis = bypass`: setter sequenced before every reader. The value is visible the same cycle.
Combinational path; 0-cycle hand-off.
- `vis = pipe`: every reader sequenced before the setter. Readers see the previous cycle's
value. Registered path; 1-cycle hand-off.
- No class: legal only if no other action's ordering against the slot is observable; otherwise
elaboration rejects the model as ambiguous. Declare the class — it is a design decision, not an
optimization.
- The class is uniform over a slot's readers and a family's entries; a differently-timed port is
a separate named method. Refill bubble: a bypass slot consumed in cycle N cannot be re-set until
N+1 unless other edges sequence consumer before setter; same-cycle refill is a `pipe`-direction
pattern.

Caller fields and binding:

```rust
let stage = sim.add(Stage::construct(4));
let sink = sim.add(Sink::construct());
bind(&mut stage.borrow_mut().send, &sink, Sink::recv_ref());
```

- `Caller<A, R>`: `A` argument type (`()` for none), `R` return type.
- API/impl contract (spec §3): `#[cl_interface] trait QueueIfc<T> { #[callee(vis = bypass, sets = 1, calls = 0)] fn enq(&mut self, msg: T); .. }`
  declares signatures + per-method summary bounds. Impl declares
  `#[cl_impl(implements = QueueIfc<T>)]` (shim generated, bound checked at elaboration);
  contract-typed caller field is `#[caller] enq: ContractCaller<QueueIfcEnq<T>>`
  (alias `queue_ifc::Enq<T>`), bound with `bind_contract(..)`. Backend selection is
  cfg in construct only — no post-elaboration choice.
- Bind with the generated `<method>_ref()` constructor; indexed family entries take the index:
`ArbiterCL::recv_ref(i)`.
- Every caller field must be bound before `elaborate()`. Bindings are frozen at elaboration;
rebinding afterwards is an error.
- A cloned `Caller` is the same interface (forwarding an inner interface to the top level,
exposing it to the testbench). Clones collapse to one call site.
- Never bind a caller field to the component's own callee method (reentrancy panic).

Call forms — pick by what the caller knows:

- `send.try_call(v) -> Option<R>`: atomic test-and-transfer. `Some` means accepted; `None` means
no side effects occurred. This is the default form in `#[once]` blocks; hold the value and
retry.
- `send.call(v) -> R`: requires readiness already established; panics in simulation if `rdy` is
false. Use only where readiness is structural (e.g. a sink slot consumed every COMMIT).
- `send.rdy() -> bool`: pure query, no side effects. Use for selection/arbitration decisions; a
following `call` can still fault if readiness changed between test and call — prefer `try_call`.
- Unit methods return `Option<()>` from `try_call`; test `.is_some()`.

Unique call site: each callee method instance has exactly one calling action in the whole
design. Two blocks calling the same method is an elaboration error — arbitration is explicit
code, never scheduler choice. Many requesters → indexed family plus an arbiter:

```rust
#[cl_component]
pub struct Arbiter<const N: usize> {
    #[pending]
    pub req: Vec<Pending<u64>>,
    #[state(default = 0)]
    pub rr_ptr: usize,
    #[next]
    pub rr_ptr_next: Next<usize>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl<const N: usize> Arbiter<N> {
    pub fn construct() -> Self {
        let mut s = Self::cl_new();
        s.req = (0..N).map(|_| Pending::new()).collect();
        s
    }
}

#[cl_impl]
impl<const N: usize> Arbiter<N> {
    #[callee(family, vis = bypass)]
    pub fn recv(&mut self, idx: usize, msg: u64) {
        self.req[idx].set(msg);
    }

    #[once]
    pub fn arbitrate(&mut self) {
        let mut k = 0;
        while k < N {
            let i = (self.rr_ptr + k) % N;
            if self.req[i].valid() {
                if self.send.try_call(self.req[i].peek()).is_some() {
                    self.req[i].consume();
                    self.rr_ptr_next.set((i + 1) % N);
                }
                break; // selected requester holds until accepted
            }
            k += 1;
        }
    }
}
```

- Family method signature: `fn recv(&mut self, idx: usize, msg: T)` with `#[callee(family,
...)]`. Each entry `recv[i]` is a distinct method instance with its own unique call site and its
own slot; bind with `recv_ref(i)`, index fixed at bind time.
- Caller arrays `Vec<Caller<A, R>>` may be indexed dynamically in a body
(`self.send[i].try_call(v)`) — every element has the same summary shape.
- The stdlib `ArbiterCL<T, N>` provides fixed-priority and round-robin policies; write your own
only for a different policy.

## 3. Pending discipline

A pending slot has two independent bits: **valid** and **consumed**. Consume is a claim, not a
clear.

- `slot.set(v)`: requires invalid-or-consumed. Set on a valid unconsumed slot panics — a request
would be silently overwritten. Latest-wins is inexpressible in a slot; that is a register
(`#[next]`/`#[state]`).
- `slot.valid()`, `slot.consumed()`: tests, usable in guards and bodies.
- `slot.peek() -> T`: read without claiming. Any number of readers, before or after consume, in
any order — readers are order-free against consume. Peek on invalid panics; guard with
`valid()`.
- `slot.consume() -> T`: claim the value, exactly once per set. Does not clear valid. Second
consume of one lifecycle panics.
- `slot.try_consume() -> Option<T>`: claim iff valid; no-op `None` on invalid. After it the slot
is invalid-or-consumed on every path.
- `*slot.peek_mut() = ...`: payload update. Requires valid and not consumed; preserves both
bits. Must be sequenced before consume and against peeks (visibility class or witness).
- **Unique consumer**: at most one action per component may consume a given slot, checked at
elaboration. Consume logic is standalone — put it in one block (often `#[commit]` for queue-
style state updates, or the forwarding `#[once]` block for pipeline stages). Other actions peek.
- Clearing is deferred: a consumed slot is invalidated at end of COMMIT, so validity survives
the cycle boundary until consumed; an unconsumed request waits and derived `rdy` backpressures
the producer. This is the flow-control mechanism — no credit counters for a single slot.
- `set` on a valid+consumed slot is legal and starts a new lifecycle (replace). Consume-then-set
in one body is the replace pattern.
- Flag slots are `Pending<()>`; combine flag+payload into one `Pending<Payload>` rather than
parallel slots that must stay in sync.
- Indexed slot access (`self.req[i]`) widens to the whole field in derived summaries: two
actions touching provably disjoint elements are still rejected (two sets / two consumers). Per-
thread or per-port pending state belongs in an array of components, one per thread, each with
its own slot fields — disjointness by construction. A shared slot array is fine when one action
owns all elements (arbiter, delay-pipe chain).

### Pending batches: capped callees and free capacity

`PendingBatch<T, N>` on a `#[pending]` field is a fixed-capacity FIFO of pending requests whose
**occupancy is control state**: `len()`/`is_empty()`/`is_full()`/`capacity()` are guard-readable,
entries are payload (sealed from guards). Use it when several callees buffer requests that one
`#[commit]` applies, with a per-cycle cap and/or shared free capacity — the shape where a
hand-written count in payload would make `rdy()` lie.

```rust
#[cl_component]
pub struct Allocator {
    #[state(default = 8)]
    pub free_count: usize,
    #[pending(vis = bypass)]
    pub alloc_batch: PendingBatch<AllocReq, 2>,   // cap 2 per drain cycle
    #[pending]
    pub insert_batch: PendingBatch<InsertReq, 2>,
}

#[cl_impl]
impl Allocator {
    // Derived rdy adds the alloc cap (len() < 2); the guard adds
    // free capacity net of both batches' reservations. try_call is
    // None exactly at cap / exhaustion, with no side effects.
    #[callee(rdy = self.free_count
                   > self.alloc_batch.len() + self.insert_batch.len(),
             vis = bypass)]
    pub fn alloc(&mut self, req: AllocReq) {
        self.alloc_batch.push(req);
    }

    #[commit]
    pub fn apply(&mut self) {
        for req in self.alloc_batch.drain() {   // oldest first, owns a copy
            // apply to state; free_count -= 1; ...
        }
        for req in self.insert_batch.drain() { /* ... */ }
    }
}
```

- `push(v)` on a full batch panics (like set-on-valid); derived `rdy` includes capacity, so a
caller that established readiness never reaches it. Multiple push sites in one body need room
for all of them; a dominating `drain()` before the pushes reduces the conjunct to capacity.
- **Persist until drained**: no end-of-COMMIT clearing, no epoch. Per-cycle cap = the consumer
drains every `#[commit]`. Reset empties. `clear()` discards unread (explicit drop).
- **Unique consumer**: at most one drain/clear action per batch, elaboration-checked. Entry
reads (`as_slice()`/`iter()`/`batch[i]`) are payload: bodies only, never guards.
- Ordering: push vs `len()` reader is observable — declare `vis` (bypass: reader sees new
occupancy; pipe: carried-over) or witness it. Entry read vs drain/clear is likewise
observable (drain empties the batch; a `#[commit]` drain is sequenced after ONCE readers
by phase order, a `#[once]` drainer needs a witness against an entry reader).
Cross-reading guards (alloc/insert each reading both lens) cycle under
`vis = bypass` on both; witness the order instead
(`sim.order_before(.., "alloc", .., "insert")`), matching the call order in the one calling
action. Two pushers into one batch are legal if sequenced.
- Tracing: `<name>.len` + `<name>.entries[i]…` (stale beyond len, x before first write).

## 4. Once, commit, next, and the schedule

Phase rules — what each body may touch:

| Body | Reads | Writes | Interface calls |
|---|---|---|---|
| `#[callee]` | state, own slots | own slots (set/consume/payload) | none |
| `#[once]` | state, slots, next | slots, next | caller interfaces |
| `#[commit]` | state, slots, next | state, slot consume | none |
| pure helper | arguments | locals only | none |

- `#[once]` runs exactly once per cycle, in schedule order. All combinational logic and all
interface calls live here (and in callee bodies executing inline at their call site).
- `#[commit]` runs at the edge, before ONCE. Use it for state updates that consume slots (queue
head/tail/count, sink logging, memory writes). Commit blocks write disjoint state fields; a
commit block may not read a state field another commit block writes (error). Reading a state
field whose paired next is valid sees the new auto-committed value; read the old value in ONCE
instead.
- `Next<T>`: `x_next.set(v)` in `#[once]`; at COMMIT, `x := x_next` iff valid, before commit
blocks run; explicit commit writes override. Valid bits clear at end of COMMIT; every cycle
starts clear. `x_next.valid()` / `peek()` read it; `x_next.take()` reads and suppresses auto-
commit (forwarding).
- Pairing is by name and shape: `regs_next: Next<[i64; 8]>` pairs with `regs: [i64; 8]`;
`[Next<T>; N]` pairs elementwise. Mismatched shape is a compile error. `x_next` with no `x` is
standalone staging read explicitly in `#[commit]`.
- Single writer: two `#[once]` blocks writing the same `#[next]` field is an elaboration error.
Override shapes (flush beats normal) are an `if/else` inside the one writer block.
- Tick order: COMMIT (auto-commit, commit blocks, clear consumed slots + next valid bits) → ONCE
(blocks and calls in derived schedule order). `tick_reset()` runs generated reset instead and
consumes the cycle; ONCE does not run. Single clock domain, synchronous reset only; slower/gated
domains are clock-enable valid bits.
- First tick's COMMIT is a no-op for well-formed bodies; commit bodies must test `valid()`
before consume/peek.

Derived schedule: edges come from next-field RAW dependencies, visibility classes, and witness
assertions. The result is invariant over all linear extensions; tie-breaking is deterministic
and semantically irrelevant. A cycle is an elaboration error naming the cycle.

Ambiguity rejection: if two actions interact observably on a slot (set vs reader, payload-write
vs peek/consume, consume vs consumed-test or later set) with no ordering path, elaboration
rejects the model naming the slot, both actions, and operation kinds. The compiler cannot guess
bypass-vs-pipe — that is a microarchitectural choice. Three fixes, in order of preference:

1. Declare the slot's visibility class at the setting callee or on the field (§2). This is the
normal fix. 2. Restructure: merge the two actions, move consume into one block, split the slot,
or hold the value in a holding slot gated on downstream validity (the `Stage` shape in §2). 3.
Witness assertion, when the ordering is real but no class expresses it (mixed readers):

```rust
sim.order_before(stage.id(), "up_bump", stage.id(), "up_read");
```

Names are `#[once]` block names or callee method names (a callee name denotes its unique calling
action), with component ids from `handle.id()`. Call before `elaborate()`. A witness is a
semantic input: it must state the order the design intends, and the schedule must remain correct
if the witness is the only thing ordering the pair.

Count-maintenance trap: a `#[once]` block reading `push_req.valid()` to maintain a count is
sequenced before the setter under `vis = pipe` and cannot see the same-cycle push. Maintain
counts in `#[commit]`, where consumed slots are visible directly.

## 5. Purity and helpers

Every effect in a body must be visible at the call site. Helpers must be macro-visible; purity
is enforced, not trusted.

```rust
#[ratchet::cl_pure]
pub mod pure {
    use ratchet::Next;

    pub fn inc2(x: u64) -> u64 {
        double(x) + 2          // sibling calls inside the module are fine
    }
    fn double(x: u64) -> u64 {
        x * 2
    }

    // Single-field form: exactly one &mut parameter. The set through
    // it is derived from this checked body and charged to the caller.
    pub fn accumulate(out: &mut Next<u64>, base: u64, v: u64) {
        out.set(base + v);
    }
}

// In a #[once] body:
let d = pure::inc2(v);
pure::accumulate(&mut self.val_next, self.val, d);
```

- Free-function calls in bodies must carry a `pure` path segment: `pure::foo(...)`. Associated
functions likewise: `pure::Msg::decode(...)`, where the impl is `#[cl_pure]`-checked (standalone
`#[cl_pure]` impl, re-exported through the pure module with `pub use super::Msg;`). Bare
`Msg::decode(...)` is a compile error. Value constructors are exempt: `Some`/`Ok`/`Err`,
`Bits::` constructors, tuple variants (`Cursor::At(idx)`, `types::Deep::At(idx)`,
`Self::At(idx)` in a `#[cl_pure]` impl) and tuple structs (`Point(x, y)`) — payload enums
work in either spelling, payload expressions checked like struct fields. The driver verifies
the resolved target is really a constructor, so a capitalized function spelled like a
variant (`Msg::Decode(...)`) rejects there; spell helpers snake_case.
- `self.` methods: pure helpers on the component; they must not write fields. A helper taking
`&mut` of a single field is called as `pure::f(&mut self.field, ...)` — the field is named at
the call site, its summary is charged to the caller, and the field must be writable in the
caller's phase. `&mut self.field` in any other position (local binding, closure capture) is a
compile error.
- `#[cl_pure]` checks every function in the module/impl: no `static`, thread-local, `unsafe`,
interior-mutability types, `&mut self`, `&mut` return, more than one `&mut` parameter, function
re-exports, macro definitions, async. Every `pure::` call references a generated summary
descriptor, so an unannotated `mod pure` fails to compile in every form.
- Temporaries are free-form locals (accumulators, temporary structs, iterator chains over fixed
arrays) but fixed-size plain data — the driver checks every temporary's type. No `Vec`/`String`
locals; `vec!`/`format!` are rejected in bodies.
- Method calls on plain values are whitelist-only: wrapping/saturating/checked arithmetic,
`min`/`max`/`clamp`/`unsigned_abs`/`abs_diff`, bit queries, `len`/`is_empty`/`contains`/`get`/`iter`,
`Option`/`Result` queries and `unwrap*`, `clone`/`copied`, iterator adapters with inline closures
(checked by the same rules), `Bits` operations. Mutating container methods only on plain locals,
never on fields. Unknown method on a field is an error. Not whitelisted, because their overflow
semantics flip with build profile: `abs` (spell `checked_abs`/`saturating_abs`/`wrapping_abs`/
`unsigned_abs`; float `abs` too — spell `if x < 0.0 { -x } else { x }`), integer `pow`
(`checked_pow` etc.), iterator `sum`/`product` (spell `fold` with a checked closure).
- Macro invocations in bodies are whitelist-only: `assert!` family (not `debug_assert!` —
compiled out in release), `panic!` family. Arguments are checked as expressions.
- No static/global access, no item declarations inside bodies, no closures that capture fields
mutably, no function-value calls. Inline closures are checked by the same rules as bodies.

`Bits<N>` — arbitrary-width bit vectors, `1..=512` bits, `Copy`, wrapping arithmetic modulo 2^N:

```rust
let v: Bits<37> = Bits::<37>::from_u128((1u128 << 36) | 100);
let lo: Bits<20> = v.slice::<20>(0);        // bits [19:0]
let hi: Bits<17> = v.slice::<17>(20);       // bits [36:20]
let rejoined: Bits<37> = hi.concat(lo);     // result width from target
let wide: Bits<64> = v.zext::<64>();        // zero-extend
let signed: Bits<64> = v.sext::<64>();      // sign-extend
let sum = v + Bits::<37>::from_u64(1);      // wraps at 37 bits
let bit: bool = v.get(36);                  // panics out of range
```

- `Bits::<N>::ZERO` / `ONES` for state defaults; `from_u64`/ `from_u128` zero-extend then mask;
`to_u64`/`to_u128` truncate; `to_i128` sign-extends. Shifts ≥ N yield zero. `get`/`set` panic
out of range. Concat result width is inferred from the target type with a compile-time `R == N +
M` check.

## 6. Standard library catalog

Component selection lives in the `ratchet-library` skill
(`skills/ratchet-library/SKILL.md`): decision tables by need, E/P ready-class
consequences, compose-vs-translate guidance, and the license summary. Per-family
contracts, quirks, equivalence judges, and SPDX licenses: `docs/library/README.md`
(index + full license table) and `docs/library/<family>.md`.

Quick orientation: queues `Bypass/Pipe/NormalQueueCL` (0/1/1-cycle), delay pipes,
`ArbiterCL`, elastic registers/skids, `sync_fifo`/`fifo_flagship` FIFOs, translated
arbiters/packet/gearbox, counters/LFSR/replacement/CRC-ECC, pure helpers
(`helpers`/`bitmanip`/`saturating`/`crypto_rounds`), RISC-V arithmetic (`m_unit`,
`fp_foundation`, `fp_addmul`, `fp_divsqrt`). All queues expose `enq(msg)`,
`deq() -> T`, `peek() -> T`; construct with `::construct()` unless the family doc
says otherwise. Queues have no flush — tag and drop at the consumer. Capacity
counts stored entries; the push slot is extra buffering.

## 7. Modeling patterns

**Pipeline stage with backpressure** — the canonical shape is `Stage` in §2: bypass input slot,
process gated on output-slot validity, output holding slot, `try_call` forward, consume only on
accept. Invariants: a value is consumed from its holding slot only after the downstream accepted
it; when the output slot is occupied the input slot holds and derived `rdy` backpressures the
producer. No value is ever dropped to relieve pressure.

**Request/response**: request slot in, response slot out, one outstanding transaction per slot
pair. For multiple outstanding, use a queue plus a tag in the payload; match responses by tag in
the consuming block. Do not widen one slot into an array shared by several consumers (§3
widening).

**Multi-cycle unit holding its input**: dequeue into a `cur` pending slot, count down in a
state/next pair, do not dequeue while busy — queues upstream fill and backpressure propagates by
itself:

```rust
#[once]
pub fn up_exec(&mut self) {
    if self.cur.valid() {
        if self.div_rem > 1 {
            self.div_rem_next.set(self.div_rem - 1);
        } else {
            let pkt = self.cur.consume();
            self.div_rem_next.set(0);
            // complete pkt: write regs_next, try_call retire
        }
    } else if let Some(pkt) = self.deq_in.try_call(()) {
        if pkt.latency > 1 {
            self.cur.set(pkt);
            self.div_rem_next.set(pkt.latency - 1);
        } else {
            // complete pkt this cycle
        }
    }
}
```

**Flush/redirect**: the redirect callee is `vis = bypass` so the producer sees it the cycle the
branch resolves and issues nothing wrong-path that cycle. Younger in-flight packets are tagged:
producer marks the first post-redirect packet `fresh`; consumer drops packets while `flushing &&
!fresh`, counting drops. Queues have no flush operation — tagging plus drop-at-consumer is the
mechanism, at one packet per cycle.

**Per-thread / per-port state**: array of components, one per thread, each with its own slots
and state; bind each element's interfaces separately. Never one shared slot array consumed by
several actions (§3).

**Always-ready sink**: a sink whose slot is consumed every COMMIT accepts every cycle; assert
the `try_call` succeeds — the assertion documents the structural guarantee. If it can
backpressure, give the producer a holding slot instead. **Counters**: `#[state]` count plus
paired `#[next]`, incremented in the single writer block; read after a tick, a counter reflects
that tick's COMMIT — the previous cycle's actions (observability lag). Account for the lag in
cycle assertions.

## 8. Hierarchy and testbench

Registration is explicit. A top component's construct adds subcomponents, binds them, adds
itself, and forwards testbench interfaces through cloned caller fields:

```rust
#[cl_component]
pub struct Top {
    #[caller]
    pub send: Caller<(), Pkt>,          // forwarded queue deq
    pub stage: CompHandle<Stage>,
    pub queue: CompHandle<BypassQueueCL<Pkt, 4>>,
}

impl Top {
    pub fn construct(sim: &mut Sim) -> CompHandle<Top> {
        let stage = sim.add(Stage::construct(4));
        let queue = sim.add(BypassQueueCL::<Pkt, 4>::construct());
        bind(&mut stage.borrow_mut().send, &queue, BypassQueueCL::enq_ref());
        let top = sim.add(Top::cl_new(stage, queue.clone()));
        bind(&mut top.borrow_mut().send, &queue, BypassQueueCL::deq_ref());
        top
    }
}

#[cl_impl]
impl Top {}
```

Testbench sequence: construct → bind → `declare_external` for each testbench-called interface →
`elaborate()` → tick. Nothing may be added, bound, or witnessed after `elaborate()`.

Registration identity is elaboration-checked — a component absent from the `Sim` is an error,
never a silent absence from tick. Do not: embed a component by value in a field (add it with
`sim.add` and store the `CompHandle` if the parent must name it); bind to a handle obtained
from a different `Sim`; store a handle from a different `Sim`; construct a component, bind its
caller fields, and forget `sim.add`. Each is an elaboration error naming the field/interface.

**Interface-only access.** In an action body (`#[callee]`/`#[once]`/`#[commit]`/guard, or a
pure method called from one) the only legal child interaction is `call`/`try_call`/`rdy`
through a `#[caller]` field (indexed caller arrays and their `len()` shape read included).
Never in an action: read/write/clone/index/measure a `CompHandle` field or handle container,
`self.child.borrow()` / `.id()`, reach through a plain struct containing a handle
(`self.wrap.child.…`), clone or pass a `#[caller]` field itself, call through a non-caller
field, or launder access through a helper (`pure::f(&mut self.child)`, a helper taking
`&CompHandle<..>`/`&Caller<..>`, a callee argument/return carrying wiring). Wiring types are
never state or message payload, and a plain `Caller` field is never registered — spell it
`#[caller]`. Construct/bind code (including forwarding a child's callee upward through the
parent's own `#[caller]` field), registration/trace naming, and testbench `borrow()` are
exempt; holding handles in a top with empty `#[cl_impl]` is legal. Enforcement: macro
compile error for spelled forms, elaboration error for alias-hidden handle fields, driver
error for alias/nested/foreign forms — all naming the field and the legal alternative.

Observability inside an action is a **query callee**, never a handle read:

```rust
#[cl_impl]
impl Child {
    #[callee]
    pub fn count(&self) -> u64 { self.n }   // sets no pending; rdy derived true
}
// Parent: #[caller] query: Caller<(), u64>, plus the child handle for construct naming.
#[cl_impl]
impl Parent {
    #[once]
    pub fn up(&mut self) {
        self.seen_next.set(self.query.call(()));  // scheduled interface read
    }
}
// construct: bind(&mut parent.borrow_mut().query, &child, Child::count_ref());
```

For dump-style observability use the FST trace (§10); for testbench checks, `borrow()`.

```rust
let mut sim = Sim::new();
let top = Top::construct(&mut sim);
let send = top.borrow().send.clone();
sim.declare_external(&send);
sim.elaborate().expect("elaborate");
println!("schedule:\n{}", sim.schedule_listing());

let mut received = Vec::new();
for _ in 0..20 {
    sim.tick_with(|| {
        if let Some(v) = send.try_call(()) {
            received.push(v);
        }
    });
    if received.len() == 3 { break; }
}
```

- External handles: create `Caller::unbound()`, `bind` it to the target method,
`sim.declare_external(&handle)`. The testbench is the unique calling action for each declared
interface.
- `sim.tick()`: one cycle, no testbench calls.
- `sim.tick_with(closure)`: closure runs contiguously at the first external interface's schedule
position. Correct for one interface; with several, all calls execute at that one position.
- `sim.tick_parts(&mut [(id, &mut closure), ...])`: per-interface closures, each at its own
schedule position. Required when a hierarchy is driven at both ends in one tick (send in, deq
out). `declare_external` returns the `ExternalId`. An interface with no part makes no call that
tick.
- Through one interface, calls are contiguous: a closure cannot enqueue, let internal blocks
process, and dequeue in the same tick. That takes two ticks — or two interfaces with
`tick_parts`.
- A tick closure with no declared external interface panics. A hierarchy with no testbench-
facing interface cannot use closures; expose a forwarded status/poll interface.
- `sim.tick_reset()`: generated reset, consumes the cycle. Construction already applies
defaults; no initial reset tick is needed unless testing reset itself.
- `sim.cycle()`: ticks elapsed. `sim.schedule_listing()`: derived order, for bring-up.
- Reading state: `handle.borrow().field` after a tick, with the observability lag (§7): next-
committed values and COMMIT-written sink logs appear one tick after the action/send that
produced them.
- Schedule-seed invariance: a correct model gives identical results under any linear extension.
Test it:

```rust
fn run(seed: Option<u64>) -> Vec<Pkt> {
    let mut sim = Sim::new();
    if let Some(s) = seed {
        sim.set_sched_seed(s);   // before elaborate()
    }
    let top = Top::construct(&mut sim);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    sim.elaborate().expect("elaborate");
    let mut received = Vec::new();
    for _ in 0..20 {
        sim.tick_with(|| {
            if let Some(v) = send.try_call(()) {
                received.push(v);
            }
        });
    }
    received
}
assert_eq!(run(None), run(Some(42)));
assert_eq!(run(None), run(Some(7)));
```

- Bound every testbench loop with a cycle budget and a failure message carrying the trace so
far; an unbounded wait is a hang, not a test failure. Assert exact traces and cycle counts with
the latency derivation in a comment; a surprising count means investigate the model, not record
the number.

## 9. Verification workflow

```sh
cargo test               # stable: unit + acceptance + negative tests
compiler/check.sh        # driver over the stdlib + pipeline
compiler/check.sh -p my-model   # driver over your model crate
path/to/ratchet/compiler/check.sh --manifest-path Cargo.toml
                         # driver over an external model crate
                         # (relative path resolves against your cwd)
```

- `cargo test` catches macro/purity violations, elaboration rejections, hard-error panics, wrong
traces/cycles. `compiler/check.sh` (rustc driver, pinned nightly) catches what macros cannot:
alias-hidden interior-mutability/heap storage in fields and temporaries, impure trait impls
behind operators/`Drop`/ `Clone`/indexing, whitelisted-name methods, unchecked static access,
and alias-hidden / plain-struct-nested / foreign-component direct subcomponent access (§8).
Run both; passing `cargo test` but failing the driver is not done.
- Model crates outside the workspace need, in their workspace root `Cargo.toml`, the check-cfg
lines (stable builds warning-free) and the overflow pin. Plain-integer overflow and
shift-overflow fault in every build profile; wrapping arithmetic is spelled `wrapping_*` /
`saturating_*` / `checked_*` or `Bits<N>`, and `abs`/`pow`/`sum`/`product` are not whitelisted
spellings at all. The driver check runs the release profile and rejects unchecked
plain-integer arithmetic in both op and call form, so a missing pin fails mechanically:

```toml
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(ratchet_driver)"] }

[profile.dev]
overflow-checks = true

[profile.release]
overflow-checks = true
```

- Make the driver check unskippable in CI: copy `templates/model-ci.yml` from the Ratchet repo
to `.github/workflows/ratchet-driver.yml` in the model repo (pin the Ratchet ref to the
revision the model depends on).

Common errors — cause and fix:

| Error | Cause | Fix |
|---|---|---|
| ambiguous ordering on slot X, actions A/B | observable interaction, no ordering path | declare `vis` class; else restructure; else `order_before` witness (§4) |
| schedule cycle | visibility classes/witnesses form a loop | one direction is wrong; a same-cycle loop needs a registered (`pipe`) boundary |
| unique consumer | two actions consume one slot | one consumer block; others peek |
| unique call site | two actions call one method | arbiter + indexed family (§2) |
| single-writer | two blocks write one `#[next]` | merge into one block with `if/else` priority |
| phase violation | body touches a field its phase forbids | move logic to the right phase (§4 table) |
| bind check failed | declared summary ⊉ derived | fix the declaration or the body; scheduling uses derived |
| caller field unbound at elaborate | missing `bind` | bind every `#[caller]` field before `elaborate()` |
| bound to a component registered in a different Sim / embeds component / never added | target or owner not registered in this `Sim` | `sim.add` every component in the same `Sim`; store handles, never embed by value (§8) |
| unchecked plain-integer arithmetic (driver) | missing overflow pin, or `abs`/`pow`/`sum`/`product`/trait-call arithmetic | add the profile pin above; spell `checked_*`/`unsigned_abs`/`fold`/`Bits<N>` |
| set() on valid unconsumed slot | producer overwrote a waiting request | gate on `!valid()`, hold in a slot, or consume-before-set replace |
| peek/consume on invalid slot | missing `valid()` guard | guard, or use `try_consume()` |
| second consume of one lifecycle | two consumes, or consume after consume | unique consumer; peek for additional readers |
| payload-write on consumed slot | `peek_mut` after claim | payload-write before consume; sequence with class/witness |
| call() with rdy() == false | readiness assumed, not established | `try_call` and hold/retry, or prove structural readiness |
| read of uninit state (poison) | memory read before write | valid-bit tracking; initialize in construct |
| bare `Msg::decode` / unannotated helper rejected | helper not macro-visible | `#[cl_pure]` module/impl, `pure::` path (§5) |
| method/macro not whitelisted | unchecked operation in body | use whitelisted form or a checked helper |
| driver: interior-mutability storage | alias/foreign struct hides `RefCell` etc. | plain-data type; fixed array + count |
| driver: static accessed from action | impure impl/helper reached | make the impl pure; move effect into a slot/state |
| interface-only access: action touches handle/caller field X | direct subcomponent access in an action body (read/clone/index/len/borrow, helper reference, caller clone) | call through a `#[caller]` field; query callee for observability; `borrow()` only in construct/testbench (§8) |
| interface-only access: call through field X, not `#[caller]` | `call`/`try_call`/`rdy` on a handle/plain field | add a `#[caller]` field and `bind` it to the child's callee in construct |
| interface-only access: wiring type in storage/signature | handle/caller in state/pending/next payload, plain `Caller` field, helper/callee argument or return | handles in plain hierarchy-link fields, interfaces in `#[caller]` fields, plain data everywhere else |
| synth subset: `usize`/float in field/signature | synth component storage/payload/port has no width truth (alias-hidden forms caught by driver) | sized integer or `Bits<N>`; floats as `Bits` + blackbox (§11) |
| synth closure: Top.child -> X not marked | synth parent holds an unmarked child | mark child `synth`, declare `blackbox`, or move it outside the synth hierarchy (§11) |

## 10. Waveform tracing (FST)

`sim.trace_fst("out.fst")` after `elaborate()`, before ticking: dumps **everything** — every
component, field, and bound interface — one sample per cycle at end of tick, timestamp = cycle
at 1 ns/cycle, reset tick as cycle 0 with defaults. Off by default, zero cost while off; no
model changes needed. `sim.trace_finish()` closes cleanly (drop also closes).
`cargo run --example trace_pipeline -- pipeline.fst` in the stdlib dumps the pipeline model.

```rust
sim.elaborate().expect("elaborate");
sim.trace_fst("out.fst").expect("trace");       // or trace_fst_filtered(path, &["fetch.imem", "*.log_*"])
sim.tick_reset();                               // cycle 0: defaults, payloads x
// ... tick ...
sim.trace_enable(false);                        // gate a window: no samples, timestamps jump
// ... tick ...
sim.trace_enable(true);
sim.trace_finish().expect("trace finish");
```

- Hierarchy = instance names: name subcomponents in construct with
  `sim.add_named("fetch", ..)` (dots nest: `"top.fetch"`); unnamed components trace under
  their type name. Do this in every construct — it is the waveform scope path.
- Signals: state/plain = value; pending = `<name>.valid` / `.consumed` / `.payload…` (payload
  stale when invalid); batch = `<name>.len` / `.entries[i]…` (stale beyond len); next =
  `<name>.valid` / `.value…`; poison = `<name>.init` / `.value…`
  (x while uninit). Interfaces live at the callee: `<comp>.<method>.rdy` (end-of-tick
  readiness), `.call` strobe (1 in firing cycles), argument under its parameter name
  (`enq.msg.pc`), `.ret…`. Family methods per index: `recv[0].call`.
- Reading a waveform: a sample is post-ONCE state. `x_next.valid/value` shows what commits at
  the next tick's COMMIT beside the current `x`; a pending slot set and consumed in the same
  cycle shows valid=1, consumed=1 that cycle and valid=0 with stale payload the next. Retire
  sequences read off the sink's `recv.call` strobe + `recv.pkt.*` argument.
- Flattening: primitives/`Bits<N>`/arrays/tuples/`Option` flatten automatically; structs and
  enums need one line, `#[derive(ClTrace)]`, on the payload type (enums: tag + per-variant
  sections). Without it the value traces as one opaque raw-image signal — it never breaks
  compilation, it just reads badly. Stdlib queues/delay pipes/arbiter require
  `T: TraceValue`, so their struct/enum payloads need the derive. Generic components of your
  own: add a `TraceValue` bound to the payload parameter to flatten, else opaque.
- Filter: `trace_fst_filtered(path, exclude)` — glob if the pattern contains `*`, else
  scope/element prefix (`"fetch.imem"` drops `fetch.imem[3].op`). Use it for instruction
  memories and log arrays. Sampling still evaluates all fields; the filter cuts file size.
- Errors are returned (`io::Result`), not panics: bad path, trace before elaborate, double
  start. A mid-run write error stops sampling, simulation continues, `trace_finish()` reports
  it.

Probes (spec §1 probe layers): declare observation points in the component —
`#[probe(layer = "debug", expr = self.pc + self.base)] pc_probe: Probe<u64>` (computed,
sampled end-of-tick), for testbench error injection
`#[probe(rw, layer = "debug", target = self.pc)] pc_force: Probe<u64>` (target one
state/pending-slot/next field; a computed expr is not invertible), or, for
perf/debug accumulators a computed probe cannot express,
`#[probe(state, layer = "perf", default = 0)] cycles: ProbeState<u64>` — design
code writes it only through `probe!(self.cycles += 1)` / `probe!(self.peak =
self.peak.max(v))` in callee/once/commit (write-only; any read in checked code
rejects), reset restores the default, and a disabled layer skips the update
whole (RHS not evaluated). Read via
`sim.probe::<u64>("fetch.pc_probe").sample()` (stateful: always `Some`, or
`borrow().cycles.get()`); layers toggle with `sim.set_layer`.
`handle.force(v)` between ticks writes the target and holds it (reapplied at tick
boundaries; state/pending after COMMIT, next at end of ONCE), `handle.release()`
retains the last forced value, reset clears forces; force/release on a stateful
probe refuse by name. Checked code may never read a probe field or handle. SV
strip is default; ports/bind observe computed/rw per layer, force emits no SV
input, and a stateful probe always strips. Probes are excluded from formal
(stateful/rw get no derived leaf), FST, and KDB signals.

## 11. Synthesizable subset (`synth` marker, SV P0)

SystemVerilog generation is unparked (spec §11 item 1, D1–D10 in
`docs/SV_EXPLORATION.md`); P0 is the subset checker + layout, no
emitter yet (P1). Mark components intended for synthesis
`#[cl_component(synth)]`; testbench-shaped components (log sinks)
stay unmarked and keep full CL. `#[cl_component(blackbox)]` declares
an external-SV unit (FP, divider, SRAM): ports are checked, the CL
body remains the simulation model.

```rust
#[cl_component(synth)]
pub struct Stage {
    #[state(default = 0)] pub acc: u64,
    #[next] pub acc_next: Next<u64>,
    #[pending(vis = bypass)] pub req: Pending<Pkt>,
    #[caller] pub send: Caller<u64, ()>,
}
```

Subset rules for synth components (macro + driver + elaboration):

- **Closure (D1):** every child a synth component holds a handle to
  must be `synth` or `blackbox`; elaboration errors naming the path
  (`Top.child -> Sink`). A caller interface bound to an unmarked
  component is an external interface, not a child — a synth stage
  may retire into a testbench sink.
- **Types (D2):** no `usize`/`isize` in storage, payload, config, or
  callee/caller port types — sized integers or `Bits<N>` (width
  truth). `usize` stays legal in index/cast/const positions and as
  the family index. No floats or `char` in synth storage/ports or
  synth-reachable code (carry `Bits<32>`/`Bits<64>` + blackbox FP).
  Payload structs/enums: `#[derive(ClTrace)]` also derives the
  packed layout (MSB-first fields, enum tag + max payload,
  `Option` = valid + value).
- **Control (D7):** early `return` allowed; `?` banned in synth
  actions (spell the match out; helpers may use `?`). Loops must be
  statically bounded (fixed-range `for`, comparison-bounded
  `while`); bare `loop` / data-dependent `while` and match guards
  are rejected. Recursion reachable from a synth action is rejected
  (driver call-graph check).
- **Div/mod (D4):** allowed, but every site lands in the mandatory
  cost report — operand width + divisor constness. Read it:
  `sim.sv_report()` after `elaborate()` (layout + cost + notes;
  `Some` iff synth present), `sim.sv_cost_report()`,
  `sim.sv_layouts()`; the driver prints the same report
  (`ratchet-sv:` lines) whenever a marked component is checked.
  Power-of-two modulus is free; a variable divisor is a divider —
  model multi-cycle latency explicitly or blackbox it.
- **Reset (D9):** SV side is async active-high `rst` with state
  defaults as async reset values; CL reset stays synchronous —
  equivalence is under edge-aligned reset. Poison/`uninit` fields
  are no-reset registers with a generated init assertion (D5).
  Faults (overflow, OOB index, contract) become generated
  assertions; synthesis wraps (D3). Modules specialize per instance
  config (D6) — config fields are elaboration-known values.
- Side-effecting `assert!(try_call(..).is_some())` is legal and
  flagged in the report: the fire lowers unconditionally, `ready`
  is asserted separately.

Stdlib corpus: 14/17 components are marked synth; `SinkCL`,
`RetireSinkCL` (testbench logs) and `TopPipelineCL` (holds the
retire sink) are deliberately unmarked.

### Auto-synth (tier-3 -> synth, spec §13)

Non-synth CL that is CL-legal but synth-illegal (`usize`
domain, `char`, float, match guards, `?`, let-else,
or/`@`/nested/range/slice patterns) can be translated
mechanically: `crates/ratchet-autosynth` (census +
transformer + registry + equivalence harness). Census
first (`cargo run -p ratchet-autosynth --example census --
label=path`), transform second (`--example transform --
in.rs out.rs report.md`), then read the obligations/delta
report — every site is ledgered, bound-exceed faults, and
unsupported constructs (heap/dyn, float
`%`/transcendentals) are named errors, not silent skips. Float rewrites to
`Bits<32>`/`Bits<64>` plus registry-resolved stdlib
helpers at RNE, NaN canonicalization ledgered per site,
float->int Rust-saturating. Cycle-exact combinational
except `#[latency]` sites: their bodies rewrite
combinationally (sim exact) and arithmetic ops resolve at
the annotated contract — exact `FpDivSqrtCL` entries
(F 28 / D 57 multicycle) or opt-in comb+delay with a
ledgered warning, else a named no-match (e.g.
`FpuLatencyCL` div 10 / sqrt 20). Verify with the
original-vs-transformed differential harness before
trusting a transform; the transformed source is inspectable
and regenerable, not hand-edited. Auto-narrow (v0.26,
opt-in `AutoConfig::narrow`, `--example narrow`): range
analysis over assignments + const-generic/config relations
+ requires/ensures/invariant carry-over narrows plain
storage fields and annotated locals to `Bits<W>` under the
obligation ladder construction -> formal -> runtime assert
-> keep wide; bound-exceed faults with the pre-narrow
check on the wide value (saturate opt-in per site,
ledgered), arithmetic stays wide so `Bits<W>` wrap never
diverges from the overflow pin, symbolic widths spell as
a `W_<PARAM>` const generic + construct capacity assert.
Nested/port/unannotated sites keep wide with named
reasons; read the per-site rung ledger before trusting a
narrowed carrier. Bounded unroll (v0.27, opt-in
`AutoConfig::unroll`, `--example unroll`): recursion
(direct + mutual clone chain, fault stub past the depth
bound) and data-dependent loops (bounded `for` + named
bound-exceed fault; runtime-range `for` pre-checks the
count) under a bound from config >
`#[autosynth_unroll(bound = ...)]` > construction
(fixed-array length) > requires/invariant/assert/ensures
> bound facts; saturate opt-in ledgered, formal a named
external obligation, symbolic loop bounds stay symbolic
with a code-size cap assert, recursion bounds need a
literal (param values). Unbounded / over-cap /
latency/trait/caller/state recursion are named errors;
default off, recursion and data-dependent loops stay
named errors. Read the per-site unroll ledger (bound
source, rung, blowup) before trusting an unrolled form.

## 12. Checklist

Before declaring a model done:

- [ ] Every hand-off is a pending slot or queue; every slot has one consumer; every method has
one calling action.
- [ ] Every slot with observable cross-action interaction has a declared `vis` class matching
the intended latency.
- [ ] Backpressure path exists end to end: full downstream holds values in slots, producers
retry, nothing drops silently.
- [ ] Flush/redirect, if any, is tagging + drop-at-consumer; queues are not assumed to flush.
- [ ] State defaults are the reset values; `uninit` reads are validity-guarded; counts
maintained in `#[commit]` or by a single `#[next]` writer.
- [ ] Helpers are `pure::` / `#[cl_pure]`; temporaries fixed-size; payload types plain `Copy`
data.
- [ ] Testbench: exact trace and cycle count asserted with latency derivation; loop bounded;
schedule-seed invariance checked; reset-and-rerun checked if reset matters.
- [ ] Subcomponents reached only through `#[caller]` interfaces in actions (query callee for
observability; handles touched only in construct/bind/testbench); named with `add_named` in
construct; payload structs/enums carry
`#[derive(ClTrace)]` so waveforms flatten (§10).
- [ ] `cargo test` green, zero warnings; `compiler/check.sh` clean on the model crate, and
wired into CI (`templates/model-ci.yml`) so it cannot be skipped; overflow pin present.
- [ ] No witness assertion that merely silences an ambiguity the design hasn't actually decided.
- [ ] Synth-intended components marked `#[cl_component(synth)]` (blackbox for external units);
closure holds; div/mod cost report read (`sim.sv_report()` / driver `ratchet-sv:` lines) (§11).

Parameterization: const generics individually + plain config fields; no cfg record (retired v0.22). `cfg.<field>` in type position is a named error; dispatch runtime values with `ratchet::specialize!`.

Latency units: `#[latency(N, pipelined|multicycle)]` on a pure
compute method in `#[cl_impl]`; caller field
`#[caller] x: LatencyCaller<A, R>`, bind with `bind_latency`.
Accept `rdy()/call()/try_call()`, collect `resp_valid()/resp()`
exactly N cycles after accept. Pipelined accepts per cycle
(capacity N+1), multicycle busy until resp consumed. Only
annotated sites change latency.

## Composition (SPEC §14, docs/COMPOSE.md)
SoC assembly: `crates/ratchet-compose` negotiates parameters
between generators over protocols (Down/Up/Edge + required
interface contract), acyclic, named errors, boundary-only
pending, frozen wrappers, per-generator specialization sets
dispatched via specialize!. Lowers to ordinary construct/bind.
Stdlib protocols in `ratchet_compose::protocols` (queue/bus/
address-map over QueueIfc/BusIfc/AddressMapIfc in ratchet-stdlib);
address base pending at freeze completes at placement
(`frozen_edge_accepts`, pending boundaries only); settled edges
record into design snapshot + KDB listing. Example:
`crates/ratchet-compose/examples/soc.rs`.
