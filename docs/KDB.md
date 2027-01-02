# KDB generation for WHAT integration (TODO 4)

`ratchet-kdb` emits a KDB design database from a live, elaborated
`Sim`, for WHAT to load alongside an FST waveform: hierarchy
browsing, signal/driver tracing, waveform display.

```rust
let mut sim = Sim::new();
// ... construct, bind, declare externals ...
sim.elaborate()?;
ratchet_kdb::write_kdb(&sim, "my_design", "my_design.kdb")?;
sim.trace_fst("my_design.fst")?;
```

`emit_kdb(&Sim, project) -> Vec<u8>` and
`emit_kdb_snapshot(&DesignSnapshot, project)` are the in-memory
forms. Example: `cargo run -p ratchet-kdb --example pipeline_kdb`
emits the stdlib pipeline's KDB + FST pair.

## Frontend (host) generation

The Variant B frontend path generates the identical
container from elaborated host state, restoring
hierarchy browsing + driver tracing where the frontend
compile previously emitted no KDB (hierarchy from FST
only):

- JS/wasm host: `host.emitKdb(sim, project)` after
  `host.elaborateSim(sim)` returns the `.kdb` bytes
  (`frontend/host/kdb.mjs`, wired into
  `ratchet-host.mjs`; `host.designSnapshot(sim)` is the
  owned snapshot it consumes). WHAT's ratchet-run
  writes the bytes to `build/design.kdb` next to
  `dump.fst` — vendor `kdb.mjs` alongside the other
  host files and keep the stale-KDB protection (a
  frontend recompile must not leave a previous model's
  KDB paired with a new FST).
- Native C host: `cl_sim_write_kdb(sim, project, path,
  err, err_len)` (`frontend/host/ratchet-host.h`),
  called after elaboration, before ticking.
- One-invoke: `ratchet-frontend build <model> <out>
  [--both] [--driver picorv32|nova|generic|<path.c>]
  [--run -- args...]` emits, links, and generates
  `<out>/design.kdb` in a single invocation (see
  `frontend/README.md`).

Why host-side, not compile-time emit: the KDB
hierarchy is the *instance* hierarchy — component
instances, names, caller bindings, externals, and
frozen vec lengths are created by construct/build code
at run time and may be config/env-dependent, so a
static frontend emit could silently produce a KDB
that does not match the FST. The frontend
sidecar/descriptor tables carry everything else
(fields, trace leaf sections, action/method summaries,
caller fields, probes); the host generators join them
with elaborated registration state — the same join
`Sim::design_snapshot` performs — and mirror this
crate's encoding and driver rules rule for rule. Keep
`crates/ratchet-kdb`, `frontend/host/kdb.mjs`, and the
C emitter in `frontend/host/ratchet-host.c` in sync.
Verified on the WHAT picorv32 demo: JS and C host KDB
are byte-identical to the rustc-harness KDB except the
header creation timestamp (812 trace signals).

Scale limit: driver derivation is field-level
cartesian (this crate included), so very large designs
explode — Nova `5b703ea` (341,976 signals) reaches
10.55 billion driver pairs, a multi-gigabyte KDB. The
host generators count pairs first and fail honestly
above a cap (default 48M pairs,
`RATCHET_KDB_MAX_DRIVER_PAIRS` overrides) instead of
OOM-killing the host; use `--no-kdb` / skip KDB at
that scale until driver derivation gets element-level
refinement.

## Answers to the TODO 4 questions

- **Format contract.** Container: `CWDK` magic + u32 LE
  uncompressed size + a zstd frame of a proto3 `KnowledgeBase`
  payload (header, file infos/contents, modules, one hierarchy,
  signal instances, driver locations, type definitions). Field
  numbers and loader invariants were recovered from WHAT's loader
  and cross-checked against reference samples produced by the
  Icarus `tgt-kdb` target. Two loader behaviors shape the emitter:
  protobuf decode failure silently substitutes a mock design (so
  verification must parse the payload, never just "load" it), and
  unknown fields are silently ignored (driver kind / edge-triggered
  fields 3/4 are emitted for forward compatibility; a loader
  without them drops them harmlessly).
- **Source of truth.** The elaborated CL design, v1: components,
  fields, pending/batch/next slots, caller/callee wiring, derived
  summaries — exported as owned structs by `Sim::design_snapshot()`
  (`ratchet::design`). The emitted-SV layer (schedule-versioned
  wires, per-site port groups) is a follow-on; it needs a mapping
  back to CL names and is not required for WHAT to browse and trace
  the CL design. Generation is from the live `Sim`, not source
  text: specialization (generic payloads, frozen vec lengths,
  family indices) is already resolved there.
- **Driver information.** Field-level, derived from summaries:
  - a field write (`set` / `consume` / payload-write / assignment)
    is driven by the writing action's or method's field reads,
    role-refined (`set` drives `valid`/`consumed`/`payload`,
    `consume` drives `consumed` and reads `payload`, a peek reads
    `payload`, a valid-test reads `valid`, batch push/drain drive
    `len`/`entries`, …); control-flow reads are included: `if` /
    `while` conditions and `for` loop iterator/bound reads in the
    action/method body are part of the read set and drive every
    field write in that action/method. Callee `rdy` guard reads
    are separate and drive only `rdy`;
  - callee argument leaves and the `call` strobe are driven by the
    unique calling action's reads (plus `ret`/`rdy` values it
    consumed from other calls); `ret` is driven by the method's
    reads plus its argument;
  - `rdy` is driven by the guard reads plus the derived-rdy slot
    equation (validity/consumed, or batch occupancy, of set-write
    slots not freed on every path before their set);
  - `#[next]` auto-commit drives the paired `#[state]` field
    (reg, edge-triggered); pending invalidation drives `valid`
    from `consumed` at COMMIT (the target's storage kind,
    edge-triggered);
  - latency `resp_valid()`/`resp()` read the emitted latency
    response interface signals (`resp_valid` / `resp`); accept
    actions drive those signals from the accepted argument reads;
  - signals with no derived driver (plain configuration,
    testbench-driven arguments, constants) carry the
    constant-driver sentinel record (driver gid 0).
  Driver kind is the target signal's storage class: 2 reg
  (cross-cycle storage — `#[state]` fields and `#[pending]` slots
  whose effective visibility is `vis = pipe`; ONCE/callee writes,
  commit writes, auto-commit, and invalidation all carry the
  target's kind), 1 combinational/through-path (`#[pending]` slots
  with `vis = bypass` or no pipe visibility, and `#[next]` fields,
  which are next-state combinational values and never carry a
  value across cycles), 4 port (argument / `ret` / `rdy` / `call` /
  `resp_valid` / `resp`), 0 constant. `edge_triggered` marks the
  COMMIT-phase drivers
  (commit action writes, auto-commit, invalidation); ONCE/callee
  writes have `edge_triggered` false. Loads/fanout are not stored;
  WHAT derives them by inverting the driver records.
- **Name stability.** One naming pass feeds both outputs:
  `Sim::trace_layout` builds component scope paths (instance
  names, `_0`/`_1` dedup) and field/interface leaf paths for
  `trace_fst` and `design_snapshot` alike, so KDB signal paths
  match FST paths exactly across specialization configs. The one
  addition is structural: when the scope tree has several roots, a
  synthetic root module named `TOP` parents them; WHAT strips a
  leading `TOP.` when matching waveform names. A single-root
  design gets no synthetic root.
- **Delivery form.** A separate `ratchet-kdb` crate depending only
  on `ratchet`, plus the `ratchet::design` snapshot export in the
  core crate (the enabling piece any design-database consumer
  needs). Encoding is dependency-free: hand-rolled protobuf writer
  and a raw-block (uncompressed) zstd frame — the payload is
  loaded once, and no compression crate enters the workspace.
- **Verification.** `crates/ratchet-kdb/tests/pipeline_kdb.rs`
  parses the emitted payload with an independent generic protobuf
  decoder and raw-frame zstd reader (and the system `zstd` when
  present), then asserts: container magic/size and frame
  round-trip; header, fallback listing, and real source files; definition/instance
  structure and parent/child consistency; exactly one hierarchy;
  the signal-instance range partition in module order and
  definition/instance parallelism; the driver-pool partition;
  global signal 0 driving nothing; every FST signal of the same
  `Sim` present in the KDB with matching path and width (FST read
  back with wellen); the execute → redirect → fetch driver chain
  by name, derived-`rdy` and auto-commit edges included; enum
  literals surviving via type definitions.
  `crates/ratchet-kdb/tests/driver_cases.rs` isolates every driver
  rule with exact source/kind/edge sets and listing-line checks:
  `#[once]`/`#[commit]`/callee writes, pending set/consume/
  payload-write/take roles, batch push/drain/clear and occupancy
  `rdy` (including drain-before-push capacity), guard reads,
  consume-before-set (`consume` with guard, `try_consume`),
  auto-commit and commit override, pending invalidation, interface
  arg/`call`/`ret`/`rdy` for `call`/`try_call`/`rdy` and emitted
  latency `resp_valid`/`resp` signals and driver forms, dynamic vs
  literal caller-array
  indices, indexed-family per-entry refinement, literal element
  refinement, `#[cl_pure]` helpers (set/peek/read-set/take/whole
  write), Poison `get`/`is_init`/`set`, const-accessor vs plain
  config reads, testbench-driven sentinels, unbound methods,
  `vis = pipe` vs `vis = bypass` schedule order and storage-class
  driver kinds (pipe pending reg, bypass pending through-path),
  and the global invariants (pool partition, no self/duplicate
  drivers, field/port/constant kind and edge consistency,
  definition signals driverless, every instance signal driven,
  driver locations pointing at the right definition kind,
  struct-member declaration locations at the member definition). Loading the
  pair in WHAT itself remains the manual end-to-end check.

## Mapping details

- Every waveform scope is a module instance and every trace leaf
  is one signal: component scopes, field scopes (`redir.valid`),
  struct/array-element scopes (`imem[3].op`), and interface scopes
  (`redirect.rdy`, `.call`, argument, `ret`). No signal name
  contains a dot, so the constructed full name
  (`parent.chain.signal`, plus `[msb:lsb]` iff `msb != lsb`) is the
  FST path. Struct members and array elements are therefore
  separate signals, not `members`/`array_dims` entries.
- Definition modules (`work@<label>`) come first, parentless, and
  group instances with identical signal shapes (name, width, type,
  direction, enum literals); the label is the component type for
  component scopes, `<type>_<method>` for interface scopes, and
  the scope segment otherwise. Same-label different-shape
  definitions get `_1`, `_2`, … suffixes (generic specializations
  of one type share its bare name). Instance signal order parallels
  definition order exactly. Full driver sets live on instance
  signals; definition-module signals carry none — which also keeps
  global signal 0, aliased with the constant-driver sentinel,
  driving nothing.
- Signal types: trace `Logic` → LOGIC, `Bit` → BIT, `Signed` →
  LOGIC + `is_signed`, `Enum` → ENUM with a synthesized
  `__ratchet_enum_N` type name and a type definition carrying the
  literals (literals on the signal def alone do not survive WHAT's
  client storage). Widths are `[width-1:0]`. Interface argument /
  `call` leaves are inputs, `ret` / `rdy` outputs; field leaves
  have no direction.
- Source locations are real definition sites. Registration
  carries `ratchet::SourceLoc` (file + line) for components,
  fields, caller fields, probes, actions, and methods — derive
  expansion spans on the rustc path (`file!()` + span line),
  frontend model syn spans through the sidecar/descriptors on
  the wasm/NO_STUB path (crate-root-relative paths, matching
  `file!()` form). Trace leaves carry their own location with
  innermost-definition-wins stamping: a struct/enum member leaf
  points at the member definition inside the struct/enum type,
  not at the instance field holding it; unstamped leaves (plain
  scalars, slot valid/consumed, array elements) fall back to the
  owning field/method/argument definition. The KDB source table
  carries the fallback listing first (`<project>.ratchet.txt`,
  generated components/fields/actions/methods/schedule), then
  every referenced model source file with contents, in path
  order. A location resolves into a real file only when that
  file's content is available (snapshot-carried on the frontend
  path, read from disk on the rustc path); otherwise the entity
  points at its listing line — no source line is ever invented.
  Module definition locations are the component definition;
  signal declaration locations are the leaf definition above;
  enum type definitions carry the enum leaf's declaration site.
  Driver records carry the driving action/method/field
  definition line plus extension field tag 5 `file_id` on
  DriverLocation (unknown fields are ignored by loaders without
  it, which derive the file from the driver signal's
  declaration — exact when action and source share a file, the
  common case; WHAT needs tag-5 support for cross-file driver
  jumps, e.g. a struct member defined in a types file driven by
  an action in a component file). The constant-driver sentinel
  points at the signal's own declaration site. Definition-module
  grouping keys include declaration locations, so same-shape
  definitions at different sites do not merge.

## Known gaps / follow-ons

- SV-layer database (schedule-versioned wires, port groups) with a
  CL↔SV name mapping.
- Driver granularity is field-level with role refinement, not
  expression-level: within a field pair, edges are the cartesian
  product of the participating leaves (element-index refinement
  applies where summaries name a literal element).
- Payload is stored uncompressed inside the zstd frame (raw
  blocks); a compressing encoder is a drop-in if file size starts
  to matter.
