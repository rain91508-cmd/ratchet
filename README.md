# Ratchet — cycle-level hardware modeling in plain Rust

Ratchet advances one tooth per cycle and cannot slip backward. The design
began from an investigation of Anthropic's Rattle and is built on plain Rust.

Prototype implementation of the Ratchet CL spec (docs/SPEC.md in this repo,
v0.18, §12: plain Rust base, no Rattle, no rustc fork). Attribute proc macros +
syntactic summary derivation + elaborator with ambiguity rejection + tick simulator
+ FST waveform tracing (§9.1).

## Build / test

Stable Rust (`rust-toolchain.toml` pins the latest stable release by exact
version, currently 1.100.1; install it with
[rustup](https://rustup.rs) if needed):

```sh
cargo test
```

Dependencies: syn/quote/proc-macro2, plus `fst-writer` =0.3.2 (BSD-3-Clause;
the Surfer/wellen ecosystem's writer) for waveform tracing; `wellen` =0.25.7 is a
dev-dependency for trace read-back tests (Cargo.lock pinned).

The rustc driver check additionally needs the pinned nightly (see
`compiler/rust-toolchain.toml`):

```sh
rustup toolchain install nightly-2026-12-22 --component rustc-dev --profile minimal
compiler/check.sh            # driver over the stdlib + pipeline model
compiler/check-fixtures.sh   # driver rejection/acceptance fixtures
```

Agents writing CL models: see `skills/ratchet-cl-modeling/SKILL.md`.
Agents writing UVM-style tests: see `skills/ratchet-uvm-verify/SKILL.md`.

## Release binaries

The headline binary of a release is `ratchet-frontend`, the
Variant B CL frontend (custom frontend compiling CL action
bodies to Cranelift objects plus a plain-Rust stub for rustc),
shipped with the `cargo-ratchet` wrapper. Prebuilt tarballs
(linux x86_64, macOS arm64, with sha256 checksums) are attached
to [GitHub releases](https://github.com/rain91508-cmd/ratchet/releases)
on `v*` tags; install and usage: `frontend/README.md`.

## Using Ratchet from a model crate

A model crate outside this workspace needs three things in its
workspace root manifest — the check-cfg lint lines (stable builds
warning-free under the driver's marker cfg) and the overflow pin
(plain-integer overflow faults in every build profile, spec §1;
wrapping arithmetic is spelled `wrapping_*`/`saturating_*`/
`checked_*` or `Bits<N>`):

```toml
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(ratchet_driver)"] }

[profile.dev]
overflow-checks = true

[profile.release]
overflow-checks = true
```

The driver check is part of done for a model crate, not an optional
extra: it closes the syntactic ceiling (alias-hidden storage,
impure trait impls, heap temporaries) and, running the release
profile, rejects unchecked plain-integer arithmetic when the
overflow pin is missing. Run it locally against the model manifest
(relative paths resolve against your cwd), and copy
`templates/model-ci.yml` to `.github/workflows/ratchet-driver.yml`
in the model repo so CI runs it on every push:

```sh
path/to/ratchet/compiler/check.sh --manifest-path Cargo.toml
```

## Layout

- `crates/ratchet` — library: `Bits<N>` (arbitrary-width bit vectors,
  1..=512 bits, wrapping arithmetic, slice/concat/zext/sext, §1),
  `Pending<T>` (two-bit slots), `PendingBatch<T, N>` (capped
  request batches, occupancy as control state), `Next<T>`, `Poison<T>`
  (uninit state), `Caller<A,R>`, `bind`/`bind_declared`, `Sim` (elaborator +
  COMMIT→ONCE tick simulator, reset tick, schedule listing, `#[sched_seed]`
  permutation hook via `set_sched_seed`, FST waveform tracing §9.1:
  `sim.trace_fst(path)` dumps every component/field/interface, end-of-tick
  samples at 1 ns/cycle, exclude filter + `trace_enable` windows, off and
  zero-cost by default).
- `crates/ratchet-derive` — summary derivation, body analysis, purity
  checks, and code generation as pure `syn` syntax-tree work, with no
  proc-macro dependency: `#[cl_component]` expansion (field classes,
  defaults, generated reset/auto-commit/clearing, registration),
  `#[cl_impl]` expansion (`#[callee]`/`#[once]`/`#[commit]`, syntactic
  summary derivation, guard + derived-`rdy` codegen, `method_ref()`
  constructors), and `#[cl_pure]` checking (pure-helper modules and impl
  blocks, §2, with summary descriptors for the `&mut` single-field
  form). Macro-error unit tests live in this crate (compile-fail
  mechanism: expand functions return `Err`, turned into
  `to_compile_error()` by the shell). Split out so a future compiler
  driver can depend on it directly — see `compiler/README.md`.
- `crates/ratchet-macros` — thin proc-macro shell over `ratchet-derive`:
  `#[cl_component]`, `#[cl_impl]`, `#[cl_pure]` entry points only.
- `compiler/` — the rustc driver (Route 2, §2): `ratchet-driver/`
  (rustc_private, pinned nightly-2026-12-22 in
  `compiler/rust-toolchain.toml`), `check.sh` (run it over a model
  crate), `check-fixtures.sh` + `fixtures/` (rejection fixtures).
  `docs/SPEC.md` — the language spec (v0.18). `docs/SV_EXPLORATION.md` —
  SystemVerilog generation: synthesizable subset, lowering, D1–D10 rulings.
- `skills/ratchet-cl-modeling/SKILL.md` — modeling skill for agents writing
  CL models with Ratchet.
- `skills/ratchet-uvm-verify/SKILL.md` — UVM-style verification skill
  (ratchet-verify: agents, sequences, scoreboards, coverage, CRG, RAL),
  with detailed references under `skills/ratchet-uvm-verify/references/`.
- `crates/ratchet-kdb` — KDB design-database emitter for WHAT
  integration (TODO 4, `docs/KDB.md`): hierarchy, signals, and
  field-level driver relations from a live elaborated `Sim` (via the
  `ratchet::design` snapshot export), naming-identical to the FST
  trace; dependency-free protobuf + raw-block zstd encoding.
- `crates/ratchet-stdlib` — §7 `BypassQueueCL`/`PipeQueueCL`/`NormalQueueCL`,
  `DelayPipeDeqCL<D>`/`DelayPipeDeq0CL`, `DelayPipeSendCL<D>`/`DelayPipeSend0CL`,
  `ArbiterCL<N>` (fixed-priority + round-robin over indexed family `recv[i]`),
  §8 `IncrStage`, `TopCL` hierarchy example, `SinkCL`/`SourceCL` helpers,
  and `pipeline`: a 3-stage in-order pipeline model (fetch/decode/execute/
  retire, stdlib queues between stages, multi-cycle DIV backpressure,
  branch redirect + flush) as an end-to-end modeling exercise.
- Tests: `crates/ratchet/tests/unit.rs` (slot semantics),
  `crates/ratchet-stdlib/tests/acceptance.rs`, `crates/ratchet-stdlib/tests/negative.rs`,
  `crates/ratchet-stdlib/tests/bits.rs` (`Bits<N>` model end to end),
  `crates/ratchet-stdlib/tests/pipeline.rs` (exact retire trace + cycle count,
  flush correctness, sched-seed invariance, reset mid-run),
  `crates/ratchet-stdlib/tests/trace.rs` (FST dump read back with wellen:
  signal names, retire sequence from call strobes, filter, trace windows,
  opaque fallback). Example: `cargo run --example trace_pipeline --
  pipeline.fst` dumps the pipeline waveform for GTKWave/Surfer.

## SystemVerilog generation (SV P0)

CL→RTL generation is unparked (spec §11 item 1; exploration and
D1–D10 rulings in `docs/SV_EXPLORATION.md`). P0 — subset checker +
layout, no emitter yet — is landed: `#[cl_component(synth)]` /
`#[cl_component(blackbox)]` markers, macro + driver subset checks
(no `usize`/`isize`/float/`char` in synth storage/payload/ports,
no `?`/unbounded loops/match guards/recursion in synth actions),
elaboration closure over handle-held children, packed-layout API
(`ratchet::sv`: MSB-first structs, enum tag+payload, `Option`,
`Bits<N>`, arrays, pending/batch/next/poison; `#[derive(ClTrace)]`
also derives `SvLayout`) plus the driver layout pass, and the
mandatory div/mod cost report (`sim.sv_report()` after elaborate;
the driver prints `ratchet-sv:` layout/cost lines whenever a marked
component is checked). Stdlib corpus is marked synth 14/17
(testbench sinks and the pipeline top unmarked). P1 is the
single-component emitter in a new `ratchet-sv` crate with a
CL-vs-SV equivalence harness.

## How it works

- **Derivation is syntactic** (§2 call restriction): the impl macro walks each
  body and records field-path operations split by kind (valid-test / peek /
  consumed-test / set / consume / payload-write / take / get), field
  reads/writes, call sites, and consume-before-set marks (top-level
  `try_consume()`, or top-level `consume()` + guard validity test, dominating
  the set — a statement-level approximation of dominance). `unsafe` and calls
  to own `#[callee]`/`#[once]`/`#[commit]` methods are compile errors; pure
  helpers touching slot storage are compile errors.
- **Elaboration** resolves summaries against field tables (phase discipline
  §2), merges callee summaries + `rdy` read sets into calling actions, and
  checks: all caller fields bound; declared ⊇ derived at `bind_declared`;
  unique call site (§3); unique consumer per slot (§1); single `#[next]`
  writer / take (§1, §5); commit disjointness + no read-of-other-commit-write
  (§6); `vis` consistency. Schedule DAG = next-field RAW edges + `vis`-generated
  edges + `order_before` witnesses; cycle = error naming the cycle; every
  §5 observable pair must be ordered by reachability or elaboration rejects
  it as ambiguous, naming slot, actions, and operation kinds; two sets with
  no consume sequenced between them are rejected. Deterministic tie-break by
  action display name; seeded permutation selects another linear extension.
- **Simulation**: components are `Rc<RefCell<T>>` instances registered
  explicitly (`sim.add`), caller fields bound with `bind(&mut field, &comp,
  Type::method_ref())` (family: `method_ref(i)`), testbench interfaces
  declared with `declare_external`. Registration identity is checked
  at elaboration: a binding whose target was registered in a
  different `Sim`, a component embedded by value in a field (or
  nested in a plain struct — driver storage walk), a handle field
  pointing at another `Sim`, and a bound caller whose owning
  component was constructed but never `sim.add`-ed are all
  elaboration errors naming the field/interface — a component
  absent from tick is never silent. Tick = COMMIT (auto-commit all, commit
  blocks, clear consumed slots + next valid bits) then ONCE in schedule
  order; the testbench closure runs at its pseudo-action position.
  `tick_reset` runs generated reset and consumes the cycle. Hard errors
  panic with `CL hard error: ...` messages (set on valid-unconsumed,
  peek/consume on invalid, second consume, payload-write on consumed,
  `call` with false `rdy`, poison read).

## Encoding deviations from spec surface syntax (Rust-forced or MVP choices)

- `#[state(default = expr)]` / `#[state(uninit)]` instead of
  `#[state] x: u32 = 0`: rustc feature-gates field defaults before attribute
  expansion on stable, so the spec form cannot reach a proc macro.
- `slot.set(v)` / `slot.peek()` instead of assignment/value sugar (`=` is not
  overloadable in Rust); `x_next.set(v)` likewise. `peek()` returns `T`
  (Copy), not `&T`.
- `#[cl_impl]` on the impl block (methods carry `#[callee]` etc. inside it):
  a method attribute alone cannot see sibling methods. One `#[cl_impl]` per
  component. Phase discipline is checked at elaboration, not by phase-typed
  `self` types.
- `Caller<A, R>` typed by argument/return types instead of `Caller<Ifc>`;
  interface declarations are `DeclaredSummary` values checked at
  `bind_declared` (declared ⊇ derived). `try_call` returns `Option<R>`
  uniformly (unit methods: `Option<()>`; use `.is_some()`).
- `construct` is user code: `Self::cl_new(plain_fields...)` initializes
  classified fields; cfg-sized vec fields (slots/caller arrays) are sized in
  construct and frozen before registration (the §1 fixed-size encoding);
  hierarchy registration is explicit (`sim.add` per subcomponent, binds in
  construct). `cfg`-dependent types are const generics + construct-sized vecs.
- **Testbench (§9)**: each external interface declared with
  `declare_external` (returns an `ExternalId`) is its own pseudo-action
  in the schedule DAG with that interface's summary; the testbench is
  still one calling action for unique-call-site. `sim.tick_parts(&mut
  [(id, &mut closure), ...])` runs each interface's calls contiguously
  at its own schedule position — a hierarchy driven at both ends (send
  in + deq out) in one tick elaborates and runs. `sim.tick_with(closure)`
  is the single-closure convenience: the whole closure runs at the first
  external interface's position, so multi-interface closures execute all
  their calls there; use `tick_parts` when relative order against
  internal actions matters per interface.
- `uninit` state has type `Poison<T>` / `[Poison<T>; N]`, read via `.get()`
  (panics if unwritten), written via `.set(v)`.
- `#[next]` pairing is by name **and shape** (§1 ruling): `x_next:
  Next<T>` auto-commits into `#[state] x: T`, including array state
  (`Next<[i64; 8]>` into `[i64; 8]`, the register-file shape) and
  `[Next<T>; N]` into `[T; N]` elementwise. An `x_next` whose `x`
  exists with a mismatched shape (or wrong class) is a compile error
  naming both fields — never a silent non-pairing. An `x_next` with no
  `x` at all is legal standalone staging, read explicitly in `#[commit]`.
- `order { }` blocks are `sim.order_before(comp_id, "name", comp_id, "name")`
  calls before elaboration; names are once-block or callee-method names
  (M(x) = unique calling action). `reads=`/`writes=` assertions on
  `#[once]` are not implemented (optional in spec).
- **Purity (§2, audit fix A(a) closed)**: helpers must be macro-visible.
  A free-function or associated-function call in a CL body must carry a
  `pure` path segment (`pure::foo(...)`, `pure::Msg::decode(...)`) or be a
  `self.` method; value constructors are exempt (`Some`/`Ok`/`Err`, tuple
  variants `Cursor::At(idx)`, tuple structs `Point(x, y)` — the driver
  verifies the resolved target is a constructor, not a capitalized
  function); a bare `Msg::decode(...)` is a compile error. `#[cl_pure]` checks a module *or a standalone impl
  block* (associated functions are then spelled through a re-export in a
  `#[cl_pure]` module): no `static`/thread-local/`unsafe`, no
  interior-mutability types, no `&mut self`, no `&mut` return, and at most
  one `&mut` parameter — the §2 single-field form. Beside every checked
  function the macro emits a summary-descriptor function
  (`__cl_summary_<name>`) deriving the operation kinds applied through
  that parameter from the checked body (nested checked-helper calls
  passing the parameter onward merge their descriptors; unclassifiable
  uses charge all parts). At a call site `pure::f(&mut self.field, ...)`
  generated summary code invokes the descriptor, charging exactly those
  parts to the calling action for the named field — scheduling, ambiguity
  rejection, derived `rdy`, and phase writability all see it (a helper
  payload-writing a slot against another block's unwitnessed peek is
  rejected at elaboration). `&mut self.field` in any other position is a
  compile error. Because the descriptor must exist, the `&mut` form does
  not even have the deliberate-circumvention hole: an unannotated
  `mod pure` fails to compile at summary generation.
- **Purity fully enforced (ruled 2026-12-21)**: every `pure::` call —
  value-returning and associated-function forms included — references
  the helper's descriptor in generated code, and descriptors reference
  their callees' descriptors transitively, so an unannotated `mod pure`
  fails to compile for every form. In CL bodies, guards, component pure
  methods, and `#[cl_pure]` code alike: plain-value method calls are
  restricted to a whitelist of known-pure operations (arithmetic
  `wrapping_*`/`saturating_*`/`checked_*`/`overflowing_*`,
  `min`/`max`/`clamp`/`unsigned_abs`/`abs_diff`/`signum` (not
  `abs`/`pow`/`sum`/`product` — overflow semantics flip with build
  profile, spec §1), bit queries, `len`/`is_empty`/
  `contains`/`first`/`last`/`get`/`iter`, `Option`/`Result` queries and
  `unwrap*`, `clone`/`copied`/`cloned`, iterator
  adapters with inline closures checked by the same rules, and
  `Bits<N>` operations (`slice`/`concat`/`zext`/`sext`/`get`/`set`
  on locals, `to_u64`/`to_u128`/`to_i128`, constructors
  `Bits::from_u64` etc.); mutating
  container methods `push`/`pop`/`insert`/... only on plain locals,
  never on fields); macro invocations are whitelisted by name
  (`assert!`/`debug_assert!`/`assert_eq!`/`assert_ne!` and debug forms,
  `panic!`/`unreachable!`/`todo!`/`unimplemented!` — no `format!`/
  `vec!`, which materialize heap temporaries) with arguments checked
  as expressions; static/global access is rejected (method rooted
  at a SCREAMING path; value paths ending in a lowercase segment),
  while const-like paths (`crate::foo::BAR`, `Self::MAX`,
  `Foo::<N>::MASK`, `Type::Variant`) are value reads resolved by
  the driver; `#[cl_pure]` modules reject
  function re-exports and glob imports (type re-exports only), macro
  definitions, trait/union/extern items, and unchecked const
  initializers; component fields reject `dyn`/fn-pointer/`impl Trait`/
  raw-pointer types; state defaults are value construction only; item
  declarations inside bodies, interior-mutability type names anywhere in
  a body, unknown attributes on checked items (inert `derive`/`doc`/
  `cfg`/`allow`/... whitelisted), async/await/yield, and pure component
  helpers that write fields are all compile errors.
- **Compiler driver (Route 2, ruled 2026-12-21)**: the syntactic
  ceiling — alias-hidden interior-mutability storage, trait impls
  behind operators/`==`/indexing/`Drop`/`Clone`, inherent methods
  sharing a whitelisted name, SCREAMING-name statics — is closed by
  `compiler/ratchet-driver`, a `rustc_private` driver on pinned
  nightly-2026-12-22. Macros emit inert `ratchet_cl::` markers under
  `--cfg ratchet_driver`; the driver (a `RUSTC_WORKSPACE_WRAPPER`,
  run via `compiler/check.sh`) walks resolved field types
  transitively (rejecting `UnsafeCell` anywhere, heap containers
  except frozen `Vec<Pending|PendingBatch|Next|Caller|CompHandle<...>>`,
  `dyn`/fn/raw
  pointers, references) and walks MIR of marked actions/helpers
  through the local call graph with trait impls resolved
  (rejecting static/thread-local access, interior-mutability ops,
  indirect calls, unmarked foreign calls; core/std whitelisted
  except cell/atomic/sync/fs/io/thread/env/process/net/transmute).
  It also walks every MIR local type in those bodies — temporaries
  are fixed-size plain data, compiler-generated ones included
  (reference locals allowed, referent checked where materialized;
  std ADTs by generic arguments only, named interior-mutability/
  heap types rejected; user ADTs field by field). Stable build
  untouched. `compiler/check-fixtures.sh` runs the rejection
  fixtures (alias-RefCell storage and local, foreign struct,
  impure Add/Drop/Clone/Index, whitelisted-name method,
  forged-descriptor pure bypass, local struct containing `Vec`,
  `Vec` temporary, unchecked plain-integer arithmetic without the
  overflow pin, overflow-flipping `abs`/`pow`/`sum`/`product` calls
  in a local trait impl, embedded component nested in a plain
  struct, direct/alias/nested handle reads in actions,
  foreign-crate embedded component) plus clean models (including a
  clean hierarchy: forwarded caller, query-callee observability,
  frozen handle vec, empty top impl). Interface-only subcomponent
  access (§3, ruled 2026-12-22) is enforced in three layers: macro
  field-class const assertions per action touch form plus wiring
  type-name rejection in signatures/bodies/helpers, elaboration
  rejection of alias-hidden handle-field touches in summaries, and
  this driver's resolved-type storage/place/signature walk.
  Construct/bind/testbench handle access stays legal; observability
  in actions is a query callee through a caller field. The check runs the release profile so a missing
  `overflow-checks` pin is visible as unchecked MIR arithmetic.
  Model crates: see "Using Ratchet from a model crate" above and
  `templates/model-ci.yml`.
- Generic message/state types need `T: Copy + 'static` (registration
  closures). Components must not call their own callee methods through a
  caller field bound to themselves (RefCell reentrancy panic).

## Spec issues found while implementing (for the spec record)

1. **DelayPipe latency — resolved.** §7 now states push_req + D chain
   slots, latency exactly D; the MVP already implemented that shape
   (`slots` sized `(0..D)` in construct, `crates/ratchet-stdlib/src/lib.rs`)
   and `delay_pipe_deq_latency_d0_d1_d3` pins it. Verified, unchanged.
2. **§9 testbench union summary — resolved.** Per-interface
   pseudo-actions implemented (see Testbench note above);
   `both_ends_driven_hierarchy_one_tick` drives a stage+queue hierarchy
   at both ends in one tick, the shape the union node rejected.
3. **Queue count maintenance vs `vis = pipe`** (spec §4 caution now
   records this; verified: all three queues maintain `count` in
   `#[commit] up_state`, no `#[once]` reader). A `#[once]` count block
   reading `push_req.valid()` (the §4 `up_count` shape) is sequenced before
   the enq caller by the pipe class, so it cannot see the same-cycle push —
   the class is uniform over readers and count is a reader that needs
   bypass visibility while deq needs pipe. The MVP maintains count in
   `#[commit]` instead (no once reader of push/pop). §7's "no order blocks"
   holds, but §4's example shape does not compose with §7's pipe class;
   worth a spec note.
4. **Bypass marker `vis` forces peek-before-deq across actions.** The
   `bypassed`/`taken` marker must sequence a separate peek action against
   the deq action; either class choice defines one of the two orders and
   makes the other inexpressible without contradicting the class. Same-action
   peek/deq (the common case) is unaffected. This is the mixed-reader limit
   of uniform `vis`, surfacing inside the stdlib itself.
5. **`vis` is per-field in the MVP**, so DelayPipe's per-slot classes (head
   pipe / middle pipe / tail bypass) collapse to push_req pipe + slots
   bypass, which gives the same latency because one advance block does all
   moves intra-action. Per-element classes would need the slot array split
   or element-refined `vis` — related to the deferred per-index `vis` (a′).

## Deliberately left out

Formal contracts / semantics (§12 noted-not-committed), the SV
emitter itself (P1; P0 subset checker + layout landed, below),
performance work, `line_trace` (FST tracing §9.1 covers waveform
observability), FL level, per-index `vis` (deferred a′),
index-aware summaries (widening stays, per ruling), multi-`#[cl_impl]`
components, `reads=`/`writes=` assertions.

## Friction found writing the pipeline model

1. **`Next<[T; N]>` pairing — resolved.** Array pairing works and
   mismatched shapes are compile errors (§1 ruling); the pipeline model
   uses the natural `regs_next` auto-commit with identical trace/cycles.
2. **`tick_with` requires a declared external interface** even for an
   empty/polling closure; a hierarchy with no testbench-facing
   interface cannot use the §9 closure form at all. The pipeline top
   exposes a forwarded `status` poll interface for this (legitimate,
   but forced).
3. **Stdlib queues have no flush.** Branch flush of in-flight packets
   is done by tagging (`fresh` marker on the first post-redirect
   fetch) and dropping at execute ingress, one packet per cycle.
   Works, and arguably models real flush-at-execute, but a queue
   `flush` callee (or epoch support) is the obvious stdlib addition
   for pipeline models; note a flush callee would need a second
   consumer story for `push_req` (unique-consumer rule).
4. **Observability lag.** State counters read after a tick reflect
   `#[next]` values committed at that tick's COMMIT, i.e. the
   previous cycle's actions. Bring-up needed a hand-rolled per-cycle
   print and care about the one-cycle lag. FST tracing (§9.1) now
   covers this: end-of-tick samples show `#[next]` valid+value beside
   the state it replaces, plus per-method `rdy`/`call` strobes.
5. **Always-ready sinks are asserted, not typed.** Execute asserts
   the retire/redirect `try_call`s succeed (true by construction:
   slots consumed in COMMIT / same cycle). A model that must handle
   retire backpressure would need a holding slot in execute; nothing
   in the interface type states the always-ready property.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or
  <http://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or
  <http://opensource.org/licenses/MIT>)

at your option.

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in the work by you, as defined in the
Apache-2.0 license, shall be dual licensed as above, without any
additional terms or conditions.
