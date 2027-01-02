# Frontend runtime emit — removing rustc from the frontend path

Date: 2026-12-28 (batch 1: shim inventory + layout ABI design
+ bounded first slice; batch 2: pure family -> 0;
batch 3: canonical layout computation)
Base: ratchet `48dc4c6` (0 native + 0 wasm fallbacks),
Nova `2a6896b`, `O3CoreBareMetalTb`.

## Goal and non-goal

Goal: a Nova testbench (and CL models generally) that runs
with **no rustc-compiled stub at all** — native objects and
the wasm module both link only against a frontend-emitted
runtime, and the driver constructs/elaborates/ticks through
that runtime. Today every action/helper/plain-method body is
frontend-compiled (2,460 native objects; 2,463 wasm defined
functions = 2,460 exports + 3 closures), but rustc still
compiles the generated stub crate: type declarations and
derive glue, the layout descriptor table, 8,230 generated
`extern "C"` shim definitions, and the driver-facing Rust
API surface. Fallback count 0 is not rustc share 0.

Non-goal for the early batches: changing model semantics,
the CL spec surface, or the rustc stub's behavior while it
still exists. Each batch keeps the native gates green
(`scripts/frontend-bench.py --verify`,
`scripts/frontend-oracle.py [--split]`,
`scripts/wasm-differential/run.py`) and shrinks one shim
class; the stub remains the reference implementation until
its class is replaced and differentially verified.

## Inventory (measured, Nova emit at base)

Method: `emit-tree-tb` to a scratch dir (2,460 objects,
241 split stub crates, 244 `.rs` files, 23.5 MB of stub
source) and `emit-tree-tb-wasm` (10,436,153-byte module,
sidecar JSON). Native undefined symbols across the 2,460
objects: 5,656 distinct = **5,565 shim imports + 91
cross-object calls** to other frontend-compiled functions.
The wasm import list is exactly those 5,565 (plus
`env.memory`), so one inventory covers both targets. The
stub defines 8,230 `__cl_*` extern-C functions in its wrap
crates; 2,673 of them are never referenced by any object
(generated for every type in the layout plan, used or not)
— rustc type-checks and codegens them anyway today.

Stub source by crate kind: module crates 15.6 MB (94
crates: type decls, derive glue, retained plain fns such as
`parse_elf64`/`parse_elf64_entry`), wrap crates 3.9 MB (68:
the shim definitions), layout crates 3.6 MB (37: the
39,631-entry descriptor table), iface/decl 0.4 MB, main
re-exports + tests ~13 KB. The driver is not in the emit:
`tests/m0.rs` is 103 bytes of imports; real drivers
(`O3Core::build`, ELF loading, tick loop) live outside and
enter through the `driver`/`construction`/`runtime`
classes below.

### Imports by class

Classification is implemented in `classify_import`
(`frontend/ratchet-frontend/src/stub.rs`) and exported per
import in the wasm sidecar (`class`/`op` fields plus an
`import_classes` summary), so this table is reproducible
from any emit, not hand-counted.

| Class | Count | What it is |
|---|---:|---|
| layout | 2,529 | enum/opt/res accessors + payload-enum `eq` |
| pure | 1,579 | helper forwarders, Bits ops, i128/u128 div/rem, `__cl_copy` |
| runtime | 1,099 | pending/next/batch/caller/bind/Sim + `ratchet_*` facade |
| construction | 269 | `__cl_const_*` values, `__cl_cl_new_*` |
| alloc | 85 | Vec/VecDeque/HashMap/Box/String/format!/clone |
| driver | 4 | `__cl_plaincall_*` retained plain bodies |
| **total** | **5,565** | |

Per family (imports; stub definitions in parentheses where
they differ — the gap is the unused generated surface):

| Family | Imports (defs) | Ops (imports) | Example |
|---|---:|---|---|
| `__cl_enum_*` | 1,714 (1,912) | field 1,053, make 344, tag 160, from_tag 155, disc 2 | `__cl_enum_e_AccessKind_from_tag` |
| `__cl_helper_*` | 1,561 (1,690) | forward to compiled `__cl_pure_*`, injecting `desc` | `__cl_helper_cl_bac_v2_pure_align_down_ft_1` |
| `__cl_opt_*` | 640 (1,212) | some 160, none 159, is_some 157, payload 156, unwrap_or 6, eq/or 1+1 | `__cl_opt_is_some_o_a_bool_1` |
| `__cl_batch_*` | 369 (870) | drain 144, push 144, len 41, entry 37, clear 3 | `__cl_batch_b_s_AddConsumerOp_48_drain` |
| `__cl_caller_*` | 332 (727) | call 129, rdy 114, try_call 82, unbound 7 | `__cl_caller_c_s_AmoOldValueReq_unit_rdy` |
| `__cl_pending_*` | 294 (924) | set 130, try_consume 130, valid 18, peek 16 | `__cl_pending_p_a_bool_1_set` |
| `__cl_const_*` | 217 (307) | aggregate/unknown-scalar const copy-out | `__cl_const_ANB_ROW_EMPTY` |
| `__cl_res_*` | 171 (216) | ok 42, err 40, is_ok 31, payload_ok/err 29+29 | `__cl_res_err_res_e_SystemEffect_e_Fault` |
| `__cl_bind_*` | 57 (57) | bind caller to comp action | `__cl_bind_c_s_FetchToICacheReq_unit_BareMetalAgentCL_icache_req_ref` |
| `__cl_cl_new_*` | 52 (52) | derive `cl_new` construction | `__cl_cl_new_BACV2__1` |
| `__cl_vec_*` | 41 (58) | len/data 10+10, push 9, new 9, clear 2, remove 1 | `__cl_vec_v_s_LoadDCacheResp_len` |
| `__cl_next_*` | 25 (92) | set 23, peek 1, valid 1 | `__cl_next_n_a_bool_8_set` |
| `__cl_vecdeque_*` | 21 (21) | push_back 4, push_front 1, clear/front/new/pop_front 4 each | `__cl_vecdeque_clear_vd_t_s_ICacheToFetchResp_u64` |
| `__cl_sim_*` | 14 (14) | add_named 7, declare_external 5, elaborate 1, trace_finish 1 | `__cl_sim_add_named_BareMetalAgentCL` |
| `__cl_bits_*` | 13 (42) | `Bits<400>` ops (from_u64/or/shl/shr/to_u64 2 each, and/ones/zero 1) | `__cl_bits_400_shl` |
| `__cl_clone_*` | 10 (10) | `Clone::clone` copy-out | `__cl_clone_c_s_ICacheToFetchResp_unit` |
| `__cl_format_*` | 8 (8) | `format!` → String, hash-named | `__cl_format_01d246d414ab4014` |
| `ratchet_*` | 8 (runtime crate) | sim_new_into, sim_tick_with_ctx, sim_tick_reset, sim_set_sched_seed, comp_borrow(_mut)_typed_aligned, guard_ptr, guard_free | `ratchet_sim_tick_with_ctx` |
| `__cl_op_eq_*` | 4 (4) | payload-enum `PartialEq` | `__cl_op_eq_e_Regidx` |
| `__cl_plaincall_*` | 4 (4) | `O3Core::build`, 3× `FreeListState::initialized` | `__cl_plaincall_O3Core__1__32__16__16_build` |
| `__cl_hashmap_*` | 3 (3) | new/get/entry_or_insert_with, one map type | `__cl_hashmap_get_hm_u64_box_a_u8_4096` |
| `__cl_i128/u128_*` | 4 (4) | div/rem | `__cl_u128_div` |
| `__cl_box_new_*`, `__cl_string_from_str_*`, `__cl_copy` | 1+1+1 | Box::new, &str→String, memmove | `__cl_box_new_box_a_u8_4096` |

Distinct type keys behind the layout/runtime families:
172 enum types, 172 `Option` types, 44 `Result` types,
130 `Pending`, 144 `PendingBatch`, 220 `Caller`, 23 `Next`.
The shim count is per-type monomorphization; the runtime
emit replaces each family with one generic implementation
parameterized by descriptor entries (below), so import
count collapses by family, not by type.

### Descriptor table

39,631 layout fields over 10,347 types in the plan.
By kind: field_off 11,596, size 10,347, align 10,347,
variant_tag 2,086, elem_size/elem_align 1,110 each, len
1,101, arg/ret size+align 240 each, tuple_field_* 206
each, payload_size/align 177 each, width 2. Only 3,213
values are frontend-known literals today (variant tags,
array/batch lengths, Bits widths, scalar sizes); the other
36,418 are rustc-derived exprs (`size_of!` 12,308,
`align_of!` 12,308, `offset_of!` 11,802) evaluated in the
stub. That is the core dependency: compiled code reads
sizes/offsets from the descriptor precisely because it
does not know rustc's `repr(Rust)` layout (field reordering,
enum niche encoding, `Option`/`Result` discriminant
placement, `Pending`/`Caller` internals). Removing rustc
therefore requires the frontend to **own** the layout
(below), not merely to re-emit the same table.

### Consts

957 consts in the model; 650 scalar with frontend-known
values (already immediates in compiled code), 307 with a
`__cl_const_*` shim (229 struct, 40 enum, 19 int, 10
array, 6 bool, 3 struct-inst — all `value_known=false`:
aggregate initializers and scalar const-fn calls the
frontend evaluator does not evaluate), 217 of those
actually imported. Const *values* for aggregates are
struct/enum literals in source; a frontend const evaluator
over the exported type definitions (batch 1 sidecar)
can materialize them once layout is frontend-owned.

### What is already frontend-compiled

2,460 defined exports: 1,685 `__cl_pure_*` helpers, 775
actions/plain methods, plus 3 closures in wasm. The
`__cl_helper_*` imports (1,561) are not bodies — each is a
stub forwarder that calls the compiled `__cl_pure_*`
function and injects the `desc` pointer the caller did not
pass. They exist only because codegen call sites name the
wrapper, not the pure function.

## Layout ABI (decided, shared native + wasm)

One ABI for both targets. Model-visible layout is
**target-independent**: `usize`/`isize` are 64-bit in the
model (`Ty::Int` already fixes this), pointers in stored
values are 64-bit words (zero-extended on wasm32), and all
multi-byte values are little-endian. A state image or
descriptor built for native is byte-identical for wasm;
only code addresses and the host memory base differ.

### Descriptor

- Word: **u64**, stride 8 bytes, index = sidecar
  `layout_fields` order. Codegen already loads i64 at
  `index*8`; batch 1 changed the stub table from
  `[usize; N]` to `[u64; N]` (exprs cast `as u64`) in the
  monolith and split layout chunks, so a wasm32 host/stub
  no longer stores 4-byte words under 8-byte-stride loads.
  Native 64-bit layout is unchanged.
- Values: sizes, aligns, field offsets, variant tags,
  lengths, widths — all u64. No `usize` anywhere in the
  ABI: batch/caller lengths return i64, enum tag returns
  u64, fat-pair length is u64 (below).
- The descriptor is read-only, host-supplied (`desc`
  parameter, last argument, as today). The runtime emit
  computes it in the frontend from the canonical layout
  rules; during transition the stub keeps computing the
  rustc-layout table for the classes not yet migrated, and
  the two tables must not be mixed for one type (a type is
  either canonical-layout everywhere or rustc-layout
  everywhere — migration is per family, verified by the
  differential gates).

### Canonical value layout (frontend-owned)

Deterministic, declaration-order, no niche optimization,
no field reordering — computable from the exported type
definitions alone:

- Scalars: natural size/align (bool 1/1, value 0/1;
  i128/u128 16/16; f32/f64 4/4, 8/8). `Bits<N>`: 64/8,
  `[u64; 8]` little-endian words, bits ≥ N zero (as today).
- Struct/tuple: fields in declaration order, each at
  `align_up(off, align(field))`; size
  `align_up(end, align)`, align = max field align (min 1).
  (Tuples differ from rustc, which may reorder — canonical
  order is the fix, and the descriptor records it.)
- Array `[T; N]`: stride `size(T)`, align `align(T)`.
- Enum / `Option<T>` / `Result<T, E>`: tagged union.
  Tag u32 at offset 0 holding the discriminant bits
  (batch 4b revision: for payload enums the discriminant
  is the variant index; fieldless enums carry their
  explicit discriminant; Option: 0=None, 1=Some; Result:
  0=Ok, 1=Err). An `as i64` discriminant cast is the
  sign-extended tag. Discriminants outside i32, or not
  evaluable by the frontend, make the enum uncovered.
  Payload at `align_up(4, payload_align)`; variant fields
  laid out as a tuple in declaration order from the
  payload offset. Size
  `align_up(payload_off + max_payload_size, align)`,
  align `max(4, payload_align)`. Fieldless enum: tag
  only, 4/4. No niche packing:
  `Option<u8>` is 8/4, not 1 — accepted cost, bounded and
  visible in the descriptor; revisit only with measured
  state-size evidence.
- `Pending<T>` / `Next<T>` / `Poison<T>`: payload at 0
  (always materialized, stale value retained as today),
  then flag bytes — Pending: `valid` at `size(T)`,
  `consumed` at `size(T)+1`; Next: `valid`; Poison:
  `init`. Size `align_up(size(T)+flags, align(T))`. The
  Pending/Next `valid` byte is 1 = valid, 0 = invalid with
  the stale payload retained (tracing shows it), 2 =
  invalid with no payload to trace (fresh / after reset;
  tracing shows x) — batch 4a, so the typed slot and the
  canonical bytes carry the trace distinction the old
  `Option` payload carried. Poison `init` is 0/1.
- `PendingBatch<T, N>`: entries `[T; N]` at 0, `len` u64
  at `align_up(N * size(T), 8)`, `written` u64 after it;
  align `max(align(T), 8)`.
- `Caller<A, R>` / `LatencyCaller<A, R>` /
  `CompHandle<T>`: 16/8 runtime handle —
  `{id: u64, epoch: u64}`, id 0 = unbound. No `Rc`, no
  function pointers in stored state; the runtime arena
  (below) maps id → binding (component instance, action
  index, rdy index). Clone copies the handle (shared
  binding, as today). Transition (batch 4): the typed
  Caller/LatencyCaller are already 16/8 repr(C)
  {binding handle, epoch}; CompHandle is a 24/8
  transition blob {sim, id, rc} until the construction
  batch, and `Probe<T>` is a 16/8 transition blob (the
  two shared sampled/forced cells) until the probe
  runtime batch — descriptor canonical values use the
  transition sizes so typed and compiled bytes agree.
- Fat pair (`&[T]`, `&str`, `&mut` forms): 16/8,
  `{ptr: u64 at 0, len: u64 at 8}` — the current slot
  layout, with both words fixed u64 on wasm32 too. Thin
  references are a single u64 word (address, zero-extended
  on wasm32). Stored references do not occur in component
  state; fat pairs occur in locals/args only.
- Heap containers (`Vec<T>`, `VecDeque<T>`, `HashMap<K,V>`,
  `Box<T>`, `String`): canonical headers, all u64 words,
  machine-readable in the sidecar at
  `runtime.abi.containers` (and restated in the NO_STUB
  `descriptors.c` header comment) — hosts must read the
  order from there or use the host helpers (Host ABI
  below), never guess. Vec/String: 24/8
  `{cap@0, ptr@8, len@16}` — std header order, cap/len in
  elements (bytes for String = Vec<u8> with UTF-8
  invariant); empty Vec is `{0, elem_align, 0}` (ZST cap
  `u64::MAX`), empty String ptr 1. Box: single u64 pointer
  8/8. VecDeque (`ClVecDeque`): 32/8
  `{cap@0, ptr@8, len@16, head@24}`, ring cap a power of
  two or 0. HashMap (`ClHashMap`): 32/8
  `{cap@0, ptr@8, len@16, tomb@24}`, open addressing,
  slot `{hash: u64, key, value}` repr(C). (An earlier
  draft of this bullet stated `{ptr, len, cap}` and arena
  ids; that was never implemented — batch 8a/8b landed
  the std-order headers above, and the stale text tripped
  an external host writer into silently depositing
  nothing.)

### Frame / shadow stack

- Function ABI unchanged in shape: every compiled function
  is `__cl_<name>(self?, args..., out, desc) -> i32` fault
  code, args by pointer to canonical-layout values, `out`
  by pointer (null for unit), fault 0 = ok. Helper/pure
  functions take the same trailing `(out, desc)` — batch 2
  makes call sites pass `desc` directly and deletes the
  forwarder family.
- Locals: fixed 256-byte stride slots (`LOCAL_STRIDE`),
  frame = 256 slots = 64 KiB native (`STACK_SIZE`, retry
  to 1 MiB for oversized bodies), allocated as one Cranelift
  stack slot natively. Wasm: explicit shadow stack in
  linear memory under exported mutable `__cl_sp` (init
  `STACK_TOP` = 1 MiB, data from `DATA_BASE` = 1024);
  frame size is the used slot extent rounded to 16, frame
  base = `sp - frame_size`, restored on exit — as the
  translator already does. Canonical rule: a local slot
  holds at most one value; values larger than 256 bytes
  (e.g. `Bits<400>` is 64, large structs/arrays) occupy
  consecutive slots — the slot-count accounting codegen
  already performs becomes part of the ABI contract, and
  the sidecar exports `local_stride_bytes` /
  `native_frame_bytes` so hosts size stacks from data, not
  constants copied by hand. Hosts must provide ≥ 64 MiB
  native thread stack for driver entry (current practice)
  until frame sizes shrink; wasm hosts size linear memory
  for `STACK_TOP` + state + arena and may relocate
  `__cl_sp` before the first call.
- No unwinding across the ABI: faults are i32 codes +
  the fault table (already data-segmented in wasm;
  native runtime emit does the same). Panic messages are
  reconstructed by the host/runtime from the table, never
  by rustc `panic!` in a shim.

### Allocator / arena contract

- One arena per Sim instance, owned by the runtime emit:
  bump allocation with free-list reuse by size class for
  heap containers and component state; `alloc(size, align)
  -> ptr`, `free(ptr, size, align)`, `realloc` for
  Vec/String growth. Native: backed by a host-supplied
  region or `malloc` behind the same three imports;
  wasm: a region of linear memory above the shadow stack,
  grown via `memory.grow` by the host callback. The
  contract is the three functions + alignment guarantee
  (returned ptr aligned to `align`, align ≤ 16) + zeroed
  fresh state allocations; everything else (size classes,
  compaction — none) is runtime-private.
- Component instances, caller bindings, VecDeque/HashMap
  internals, and Sim schedule state live in the arena
  behind u64 ids; ids are never reused within a Sim
  lifetime (epoch word guards stale handles after reset).
- Drops: model values are `Copy`/plain-data by CL rules;
  heap containers are freed explicitly by runtime-emitted
  drop glue at the same points rustc would drop today, or
  leaked into the arena until Sim teardown where the
  current code already leaks (String moves via `ptr::read`
  with no drop — preserved, documented, not silently
  "fixed" during migration).

### Import naming

- Keep the `__cl_` prefix and family names during
  migration so inventories diff cleanly batch to batch.
  The end state is a fixed, small import set, identical
  native and wasm (`env` module in wasm; plain symbols
  natively): `__cl_alloc`, `__cl_free`, `__cl_realloc`,
  `__cl_fault` (host panic/report), plus host I/O the
  driver tier needs (`__cl_host_*`, defined when the
  driver batch lands). Per-type shim names disappear as
  their family is emitted generically; a family is done
  when its import count reaches 0 in the sidecar summary.
- `ratchet_*` facade symbols are runtime-crate internals;
  they are replaced by the same arena/Sim runtime emit,
  not re-exported.

## Host ABI (supported entry)

There is no compiled `main`. The supported hosts are
`frontend/host/ratchet-host.mjs` (`RatchetHost`, wasm)
and `frontend/host/ratchet-host.h` + `*.c` (native
NO_STUB: objects + `descriptors.c`, link with cc/ld).
External drivers (e.g. WHAT) should build on these, not
reimplement header writing. Machine-readable contract:
wasm sidecar `runtime.abi` (`containers`, `host_entry`,
`fat_pair`, frame sizes); NO_STUB `descriptors.c`
restates container order in its header comment and
carries the `cl_plain_methods` table.

Entry sequence (picorv32-shaped TB):

1. Emit: `ratchet-frontend emit-tree-tb-wasm model.rs
   out.wasm` (sidecar `out.wasm.json`), or
   `RATCHET_FRONTEND_NO_STUB=1 ratchet-frontend
   emit-tree-tb model.rs out-dir` for native.
2. Instantiate with the `env` imports listed in sidecar
   `imports[]` (`RatchetHost` provides them:
   `__cl_alloc/__cl_realloc/__cl_free`,
   `__cl_host_add_named/__cl_host_bind[/_latency]/
   __cl_host_declare_external/__cl_host_elaborate/
   __cl_host_tick/__cl_host_trace_finish/
   __cl_host_env_var`, `__cl_format_*`,
   `ratchet_caller_unbound_into`, `ratchet_sim_new_into`,
   …; exact set is per-model, read it from the sidecar).
3. Find the construct entry in
   `runtime.plain_methods[]` by `comp`+`name`
   (`host.plainMethod('SocCL', 'construct')`); the row
   gives `symbol`, `self_kind`, `args[{name, ty_key}]`,
   `ret_key`. Fallback plain methods are not listed.
4. A `Sim` argument is passed **by reference**: allocate
   a sim cell, `host.simNew(cell)`, pass a second cell
   containing the first cell's address
   (`host.makeSimRef()` → `{sim, simRef}`).
5. Container arguments are pointers to canonical
   headers (above): build them with
   `host.makeVecU32(words)` / `makeVecU8` / `makeVec` /
   `makeString(str)` / `makeSlice(ptr, len)`, which write
   `{cap, ptr, len}` for you. Hand-writing a guessed
   order fails silently — construct reads the wrong word
   as `ptr`/`len` and deposits nothing.
6. Call: `host.callMethod(row.symbol, 0, [simRef, vec],
   outSize)` → top handle. Then
   `host.elaborateSim(host.simAt(sim))`, then
   `host.tickSim(simObj, null)` per cycle; poll model
   state through descriptor field offsets
   (`host.typeLayout('s_SocTbCL').field_offsets`).
   FST via `host.startTrace(simObj, path)` / trace
   tables; KDB via `host.emitKdb(simObj, project)`
   after elaboration (bytes for `build/design.kdb`;
   native twin `cl_sim_write_kdb` in
   `ratchet-host.h`). KDB is generated from elaborated
   host state, not at emit time — the instance
   hierarchy is runtime state (docs/KDB.md).
   Descriptors carry definition-site locations
   (`loc: {file, line}` on components, fields, caller
   fields, actions, methods, probes, and trace leaves —
   struct member leaves at the member definition), and
   `runtime.source_files[]` carries the referenced model
   source contents (`{path, content}`, crate-root-relative
   paths); the C twin is `ClLoc` fields plus the
   `cl_source_files` table in `descriptors.c`. Host KDB
   generation joins both into the KDB source table.

`RatchetHost` validates `runtime.abi.containers` on
construction and throws on a Vec/String order it does
not implement, rather than misreading headers.

One-invoke form: `ratchet-frontend build <model>
<out_dir> [--both] [--driver
picorv32|nova|generic|<path.c>] [--entry Comp::method]
[--project P] [--run -- args...]` emits native NO_STUB
and/or wasm, writes the host sources to
`<out_dir>/host/`, cc-links `<out_dir>/<name>` (and/or
writes `<name>.wasm` + `<name>-run.mjs`), and
generates `<out_dir>/design.kdb` by running the built
model once in KDB-only mode under the driver env
contract (`RATCHET_KDB`, `RATCHET_KDB_PROJECT`,
`RATCHET_KDB_ONLY=1`, `RATCHET_FST`); `--run` folds
KDB generation into the execution run. Builtin drivers
live in `frontend/host/{picorv32,nova}-run.{c,mjs}`;
the generic driver is generated from the entry
signature. Native-host only (spawns cc/node).

## Batch 1 slice (implemented)

1. **u64 descriptor word** (above): stub `Layouts` is
   `[u64; N]` in monolith and split chunks/assembly;
   layout exprs cast `as u64`. Stub-signature and
   split-render cache versions bumped (23 / 16) because
   rendering changed without expr changes — a signature
   hit must not keep a stale `[usize]` stub.
2. **Sidecar v2 model export**: `emit-*-wasm` sidecar
   gains `import_classes`, per-import `class`/`op`, and a
   `runtime` block — `abi` constants (desc word/stride,
   pointer widths, fat pair, frame sizes), `layout_fields`
   (index/key/kind/expr/`known_value`), `types` (key,
   serialized `Ty`, rust type, size/align descriptor
   indices), `enums` (variants, tags, field types/names),
   `structs` (fields with class + type), `consts` (key,
   path, type, value as decimal string, `value_known`,
   shim symbol). This is the input later batches compute
   canonical layout and const materialization from; the
   builder (`runtime_abi_sidecar`) is target-independent
   and reusable by the native emit. Sidecar JSON is now
   compact (Nova: ~13 MB; pretty was ~21 MB with the
   runtime block, 3.4 MB before it).
3. Unit tests for the classifier and layout-field
   kind/known-value extraction.

Not in batch 1: any shim family removal, canonical-layout
computation, native sidecar file. The wasm module bytes
and native objects are unchanged in behavior; descriptor
values are identical, only their stored width is now
target-independent.

## Batch 2 slice (implemented)

Pure family 1,579 -> 0; Nova wasm imports 5,565 -> 3,988,
0 fallbacks native + wasm. No layout change.

1. **Helper call sites pass `desc` directly** to the
   compiled `__cl_pure_*` function (codegen cache version
   36 -> 37); the stub emits no forwarder for a compiled
   helper. A helper the frontend did not compile is defined
   by the stub under that same pure name/signature
   `(args..., out, _desc)` with its rustc body, keeping the
   call site uniform; the classifier reports such an import
   as `driver/pure_fallback`, not pure. Nova has two:
   `__cl_pure_cl_lsq_v2_config_ceil_log2_1` and
   `__cl_pure_tb_bare_metal_tb_parse_elf64_1` (driver class
   4 -> 6; these bodies were rustc before, under the helper
   name). The other 1,559 helper imports resolve
   cross-object.
2. **Bits ops and i128/u128 div/rem are frontend-emitted
   synthetic definitions**, one per recorded use
   (`pure_ops` in `CodegenOutput`, compiled after helper
   instances in both `emit_object` and wasm capture; a
   failure is a hard emit error, never a silent import).
   Same names/signatures/semantics as the stub shims they
   replace: `Bits<N>` is `[u64; 8]` little-endian, bits
   >= N zero, get/set/slice fault codes unchanged,
   `to_bool` keeps stub semantics (low word != 0);
   div/rem are wrapping (signed `MIN / -1` wraps, zero
   divisor traps) and use only i64 ops — aligned
   shift-subtract divmod — because the wasm translator
   rejects i128 div/rem. Nova: 17 synthetic definitions
   (13 Bits<400/512> + 4 div/rem), objects 2,460 -> 2,477,
   wasm defined 2,463 -> 2,480, exports +17. Stub Bits /
   div/rem shim generation deleted; stub-signature and
   split-render cache versions bumped (24 / 17).
3. **`__cl_copy` is inline memmove lowering** at every
   aggregate copy site: constant lengths <= 256 B load all
   chunks into SSA values before storing (exact memmove at
   any overlap, loop-free); dynamic lengths use one
   directional word loop + byte tail (forward unless `dst`
   lies strictly inside `(src, src + len)`). No
   `memory_copy` libcall, so no new import on either
   target. Cost, measured: Nova wasm 10,436,153 ->
   16,643,672 bytes (+60%) and native objects 9,587,776 ->
   11,994,640 bytes (+25%) from inlining at ~18k copy
   sites; clean emit 12.9s native / 7.5s wasm on the
   measurement VM (baseline ~11.2s / ~6.2s). A shared
   frontend memmove definition would reclaim most of the
   size if a later batch wants it; batch 2 keeps the
   lowering inline as specified.
4. **Wasm-differential harness** no longer invents
   helper/Bits/div/rem/copy shims on either side, so a pure
   import is a hard failure there; the LFSR override now
   names `__cl_pure_table_coeffs__8`.

Verification: `frontend-bench.py --verify`,
`frontend-oracle.py`, `frontend-oracle.py --split`, and
`wasm-differential/run.py` (9/9 cases) green; synthetic
pure differential over 167 generated symbols (Bits widths
1/7/37/64/65/128/400/512, all ops incl. slice/concat/
zext/sext and out-of-range get/set/slice, i128/u128
div/rem incl. `MIN / -1`) vs a big-int reference,
6,120 checks; Nova driver spot differential vs the
pre-batch emit (exit-42, branch+mem with latencies and
randomized I-cache, 100-iteration sum loop, timeout)
byte-identical in rc/cycles/committed/registers/memory.
Not covered: zero-divisor trap execution (semantics by
construction), `from_bool`/`to_bool` synthetic bodies
(no Nova/stdlib call site reaches them; the differential
fixture's `Bits<1>` helper honest-fell-back before this
batch too), full 482-ELF sweep (spot set only, as in the
status doc).

## Batch 3 slice (implemented)

Canonical layout computation; no shim family removed, no
behavior change. Nova imports unchanged at 3,988
(layout 2,529, runtime 1,099, construction 269, alloc 85,
driver 6), 0 fallbacks native + wasm, 2,477 native
objects, 2,480 wasm defined.

1. **Frontend canonical layout** (`Canon` in
   `frontend/ratchet-frontend/src/layouts.rs`), computed
   from the model type definitions for every plan type:
   size/align, struct/tuple field offsets in declaration
   order, tagged-union variant payload offsets (u32 tag
   at 0, one shared payload offset per enum/Option/
   Result), Pending/Next/Poison/Probe payload+flag
   offsets, PendingBatch entries/len/written, Caller/
   LatencyCaller/CompHandle 16/8 `{id, epoch}`, fat pair
   16/8, Vec/String 24/8 header, Box 8/8, VecDeque/
   HashMap 8/8 arena id — the ABI above, exactly.
   Generic instantiations resolve through the specialized
   mangled definition or by substituting the generic
   definition; bare generic-with-defaults types (99 in
   Nova, e.g. `size_of::<BACV2>()`) substitute their
   defaults, with module-scoped const resolution for
   components (Nova's two `RESPONSE_BUFFER_DEPTH` consts
   are ambiguous model-wide; the defining module's
   imports pin the value).
2. **Per-type transition flag + migrated descriptor
   literals.** A type is `canonical` (migrated) only
   where canonical layout equals rustc layout by
   construction, so its descriptor values can become
   frontend literals while stub shims still produce
   rustc-layout values: scalars, `Bits<N>`, arrays /
   single-field structs / 0–1-tuples thereof, thin/fat
   pointers, and the std Vec/String/Box headers (native
   sizes the differential verifies). Component descriptor
   fields (elem/payload/arg/ret/tuple-field size+align)
   migrate with their component type even when the
   container does not. Everything else is `rustc`:
   computed canonically and exported, descriptor exprs
   unchanged. Nova: 500 migrated types (393 Array,
   81 Struct, 1 StructInst, 10 Int, 9 Vec, 2 Bits, Bool/
   Box/String/Unit), 9,841 rustc types, 6 uncovered.
   Descriptor known values 3,213 -> **5,863** of 39,631;
   canonical values on 39,564 fields. Stub-signature and
   split-render cache versions bumped (25 / 18).
3. **Coverage: 10,341 / 10,347 types.** Uncovered, with
   reasons exported per type in the sidecar: the opaque
   `Sim` type and its containers (`op_Sim`, `o_op_Sim`,
   `s_O3CoreBareMetalTb`, `o_s_O3CoreBareMetalTb` — Sim
   internals are runtime-owned, batch 5), and
   `s_DTLBProbe` + its `Option`, whose const-generic
   default is a const-fn call
   (`{ max_tags_for(LQ_SIZE, SQ_SIZE) }`) the frontend
   const evaluator does not evaluate (batch 6). The
   mangled `DTLBProbe` instantiation used by the TB is
   covered; only the bare defaults form is not.
4. **Sidecar export**: per type `layout_source`
   (canonical/rustc/uncovered), `canonical`
   {size, align, migrated, field_offsets, variants
   [{name, tag, payload_off, field_offsets}]},
   `uncovered_reason`; per descriptor field
   `canonical_value` + `migrated`; a `layout_summary`
   count block. Nova sidecar 12.8 -> 16.8 MB compact.
5. **Layout differential**
   (`scripts/frontend-layout-differential.py`): extracts
   the stub descriptor and compares every canonical value
   against it. Hard failure if any migrated/known-value
   literal differs from the stub value, or a covered type
   has a field without a canonical value. Nova result:
   all 5,863 literals match; of 39,564 canonical fields,
   20,816 agree with rustc and **18,748 diverge**, as
   expected for unmigrated classes — by field kind:
   field_off 9,416, size 7,922, align 721, elem_size 423,
   arg_size 90, payload_size 76, tuple_field_size 56,
   tuple_field_off 25, ret_size 9, tuple_field_align 6,
   elem_align 4; by type kind: Struct 10,103, Option
   6,709, Array 732, Enum 343, Caller 339, Pending 160,
   Tuple 134, PendingBatch 110, Result 38, StructInst 35,
   Next 34, Vec 6 (elem fields only), VecDeque 4,
   HashMap 1. Size diverges for 7,922 types (Option
   6,165 of them — niche packing vs the u32 tag; e.g.
   `Option<ExceptionType>` 12 canonical vs 1 rustc) and
   agrees for 2,419. State-size cost, indicative only
   (sums double-count nested and snapshot types):
   canonical size total over covered types 20,832,301 vs
   rustc 18,442,910 (+13.0%); over component types
   3,490,792 vs 3,297,312 (+5.9%).

Verification: `frontend-bench.py --verify`,
`frontend-oracle.py`, `frontend-oracle.py --split`, and
`wasm-differential/run.py` green; layout differential
above; Nova driver spot differential (exit-42,
branch+mem with latencies and randomized I-cache,
100-iteration sum loop, timeout) byte-identical to the
pre-batch output; unit tests for declaration-order and
tagged-union layout and generic substitution. Descriptor
indices and import set are unchanged; compiled code is
unchanged in behavior because every literal that replaced
a rustc expr has the same value (differential-checked).
Not covered: full 482-ELF sweep (spot set only, as in
the status doc).

Batch 4 scope note, measured here: flipping
enum/Option/Result to canonical layout flips every type
containing one transitively — 7,781 of 10,347 Nova types
(6,922 of them the Option snapshot types, 388 structs,
169 arrays, 38 Pending, 35 tuples, 10 PendingBatch) —
so layout-family inlining cannot flip those types'
descriptor values alone while typed stub shims
(const/cl_new/clone/pending/batch/caller) still construct
and copy rustc-layout values of containing types. Batch
4 needs the descriptor flip for that closure together
with byte-generic copy/construction shims (or a
canonical-bytes boundary) for the still-typed families,
or it must pull the relevant parts of batches 5–6
forward; that choice is the batch-4 design decision.

## Batch 4 slice (layout family inline + closure flip)

Design decision (batch-3 scope note): a conversion boundary
at shim signatures cannot flip the containing-type closure,
because typed stub/runtime code accesses component state
directly at rustc offsets (derive reset/auto-commit/clear
hooks, derived `rdy`, snapshot/trace/register closures,
`cl_new`, wiring, Sim tick/elaborate). So batch 4 makes the
**typed stub/runtime layout itself canonical**: model
structs/enums become `repr(C)` in the emitted stub,
`Option`/`Result`/tuples become canonical runtime types,
and the runtime slot/handle types take their canonical
layout. Typed bytes then equal canonical bytes, remaining
typed shims keep working with no per-type conversion, the
descriptor flips to canonical values for the whole covered
closure, and the layout shims inline against the same
bytes. Sub-batches: 4a runtime canonical types/slots,
4b stub repr(C) + discriminant tracking, 4c canonical
container rewriting + descriptor flip, 4d enum/op_eq
inline, 4e Option/Result inline.

### 4a: runtime canonical slot/handle layout (implemented)

No shim family removed; Nova imports unchanged at 3,988,
0 fallbacks native + wasm.

1. **Canonical container types** (`crates/ratchet/src/
   canon.rs`): `ClOpt<T>` / `ClRes<T, E>` repr(C) tagged
   unions (tag u32 at 0, payload at
   `align_up(4, payload_align)`), `ClTuple1..8` repr(C)
   declaration-order tuples, with std-mirroring APIs and
   conversions. `TraceValue`/`SvLayout` for `ClOpt` and
   `ClTuple*` mirror `Option`/tuple exactly, so FST/SV
   naming is unchanged when the stub rewrites to them
   (4c). Model source never names them.
2. **Slot types repr(C) canonical**: `Pending`/`Next`/
   `Poison` payload `MaybeUninit<T>` at 0 + flag bytes
   (valid-byte encoding 1/0/2 per the ABI above, preserving
   stale-payload tracing); `PendingBatch` entries + len/
   written u64s at the 8-aligned offset. Semantics
   unchanged (faults, consume claim, drain/clear stale
   retention); unit tests pin sizes/offsets/encoding.
3. **Handles 16/8**: `Caller` gains the epoch word
   (repr(C) {binding handle, epoch}); `LatencyCaller` is
   exactly its inner `Caller<A, ()>` — response state and
   info move into `CallerInner` (type-erased; clones share
   them as they shared the old cells, pre-bind clones
   observe the binding); `ContractCaller` repr(C) over its
   inner caller; `Probe` repr(C) two cells, 16/8.
4. **Canon transition sizes**: Caller/LatencyCaller/
   Probe migrate (typed = canonical); Pending/Next/
   Poison/PendingBatch migrate when their payload/elem
   does; CompHandle (24/8), VecDeque (32/8), HashMap
   (48/8) canonical values become the transition blob
   sizes, not yet migrated (descriptor keeps the typed
   expr). PendingBatch len offset corrected to
   `align_up(N * size(T), 8)`.
5. **Codegen local sizing** (`approx_size`/`approx_align`)
   uses the canonical formulas (tagged unions, slots,
   batch, 16-byte callers, struct-inst align), so local
   slots cannot under-size canonical values once the
   descriptor flips. Codegen cache version 38.

Nova: migrated types 500 -> 779, descriptor known values
5,863 -> 6,449 of 39,631; layout differential: all
migrated/known literals match, divergence 18,748 ->
18,338 fields (VecDeque/HashMap/CompHandle transition
sizes now agree with typed). Driver spot differential
byte-identical to the pre-batch baseline.

### 4b: stub repr(C) + discriminant tracking (implemented)

No shim family removed; Nova imports unchanged at 3,988,
0 fallbacks native + wasm.

1. **Model structs/enums are repr(C) in the emitted
   stub** (component structs before derive expansion,
   plain structs, enums; any model repr replaced — Nova's
   two `repr(u8)` fieldless enums become 4/4). Typed
   layout is declaration-order / tagged-union, matching
   canonical wherever field types are already canonical.
   Trace derive input stays the original item.
2. **Discriminant tracking**: `EnumDef` records each
   variant's discriminant (explicit evaluated, else
   previous + 1). Canonical variant tag = discriminant
   bits; unknown/out-of-i32 discriminant makes the enum
   uncovered with the reason exported. Descriptor tag
   exprs are discriminant literals (cast expr for
   fieldless unknown). Stub cache versions bumped
   (module 14, signature 26, split render 19).

Nova layout differential: divergence 18,338 -> 8,455
fields (remaining: Option 6,660, Struct 1,197, Enum 325,
Tuple 91, Result 38 — the container types 4c rewrites,
plus types containing them). Driver spot differential
byte-identical.
The wasm differential's invented `cl_new` shim was
zeroing at its first argument (the first plain-field arg,
not `out`) and never copying plain fields; repr(C) field
offsets exposed the resulting leftover-frame bytes in
the lfsr case. Both harness sides now zero `out` and
copy plain-field args to their field offsets (sidecar
struct export gained field `ty_key`; enum variant `tag`
export is now the discriminant bits).

### 4c: canonical containers + descriptor flip (implemented)

No shim family removed yet; Nova imports unchanged at
3,988, 0 fallbacks native + wasm. The descriptor flips:
migrated types 779 -> 10,341 (every covered type),
descriptor known values 6,449 -> 39,564 of 39,631 (the 67
remaining fields contain the uncovered Sim/DTLBProbe
types). Layout differential: **divergence 8,455 -> 0
fields** — typed stub layout equals canonical layout for
every covered type. Driver spot differential
byte-identical.

1. **Canonical type rewriting in the stub**: model
   struct/enum/component fields, generics, trait and
   cl_impl signatures, consts, type aliases, and pure
   module type definitions rewrite `Option`/`Result`/
   tuples to `ClOpt`/`ClRes`/`ClTupleN`. Derive canonical
   mode encodes caller arg tuples as `ClTupleN`, accepts
   canonical constructors in state defaults, and probes
   embedded handles through `ClOpt`/`ClTupleN`.
2. **Retained-body rewriting**: trait/plain impl bodies,
   pure helpers, fallback actions, interface impls, and
   driver plain fns touching model types get constructor/
   pattern canonicalization (Some/None/Ok/Err, nested
   tuple patterns, assert-macro tokens, `?` desugaring
   for canonical-returning fns, `try_consume`/`try_call`/
   `try_resp` renamed to the runtime `*_canon` ClOpt
   variants). Std-sig boundaries (pure helpers, plain
   methods, plaincall/helper shims, compiled pure/plain
   wrappers) convert container args/returns with
   `conv_expr`, including owned-Vec backing for slices of
   canonical tuples. Heuristics are syntactic: local
   std-typed annotations, tuple destructuring of std
   tuples, and macro bodies other than assert-family can
   still fail stub compilation honestly rather than
   silently mismatch layout.
3. **Migrated = canonical**: struct/enum/tuple/Option/
   Result migrate when their fields do; CompHandle/
   VecDeque/HashMap migrate at transition blob sizes.
   Descriptor exprs stay typed `size_of!`/`offset_of!`
   (now equal to canonical); the layout differential
   hard-checks that equality, which caught pure-module
   type definitions and the Option descriptor expr
   lagging the flip.

### 4d: enum + op_eq inline (implemented)

Enum layout shims and equality shims are gone. Nova
imports 3,988 -> 2,270 (layout 2,529 -> 811, the
remaining layout imports are exactly Option/Result;
runtime 1,099, construction 269, alloc 85, driver 6
unchanged), 0 fallbacks native + wasm. Layout
differential divergence stays 0; driver spot
differential byte-identical.

1. **Enum ops inline**: tag = u32 load at offset 0,
   discriminant cast = sign-extended tag, field address
   = scrutinee + canonical field offset (descriptor
   align formula for uncovered enums), make/from_tag =
   zero the value, store the descriptor tag, copy fields
   to canonical offsets. Stub generation for
   `__cl_enum_*_{tag,disc,from_tag,make,field}` deleted;
   wasm-differential harness enum shim generators
   deleted so a regression import fails loudly.
2. **Equality inline**: struct eq is fieldwise at
   descriptor offsets; payload-enum eq is tag equality
   plus per-variant field equality guarded by the tag.
   This is derived-`PartialEq` semantics — a manual
   `PartialEq` impl would diverge (none in Nova or the
   stdlib; named caveat). Inline expansion recurses into
   field types at each comparison site; Nova's eq types
   are small, but a model comparing large payload enums
   in many places would see codegen growth (the earlier
   4.4 s -> 48 s helper-lowering blowup was exactly
   this expansion before the shim). No budget/shim
   remainder is kept: `__cl_op_eq_*` generation deleted.

### 4e: Option/Result inline (implemented)

Option/Result layout shims are gone; **layout imports
reach 0**. Nova imports 2,270 -> 1,459 (runtime 1,099,
construction 269, alloc 85, driver 6), 0 fallbacks
native + wasm. Layout differential divergence stays 0;
driver spot differential byte-identical.

1. **Tagged-union ops inline**: make = zero + tag store
   (None/Ok = 0, Some/Err = 1) + payload copy to the
   canonical payload offset (descriptor-align formula
   for uncovered types); is_some/is_ok = tag compare;
   payload extraction copies only on tag match,
   preserving the old helper's leave-output-untouched
   semantics; `or`/`and` are whole-value copies of the
   selected side; `unwrap_or` selects payload or
   default. Option equality (scalar and aggregate) is
   tag equality plus both-Some payload equality.
2. Stub generation for `__cl_opt_*` / `__cl_res_*`
   deleted; wasm-differential harness Option shim
   generators deleted (generic.mjs, run.py,
   generic_driver.rs) so a regression import fails
   loudly. The legacy pipeline-specific
   harness.mjs/driver.rs still carry invented
   enum/Option shims but are not used by run.py.

Batch 4 acceptance: layout family 2,529 -> 0, total
Nova imports 3,988 -> 1,459, descriptor canonical for
every covered type (10,341 migrated, 39,564/39,631
known values, layout differential divergence 0).
Next scope is batch 5 (runtime family).

### 5a: Pending/Next/Poison/PendingBatch inline (implemented)

Slot/batch runtime shims are gone. Nova imports
1,459 -> 771 (runtime 1,099 -> 411: caller 332, bind 57,
sim 14, `ratchet_*` 8; construction 269, alloc 85,
driver 6 unchanged), 0 fallbacks native + wasm, 2,477
native objects, 2,480 wasm defined. The drop is exactly
the measured slot/batch families (pending 294, next 25,
batch 369; Poison had no Nova imports).

1. **Slot ops inline** against canonical layout (payload
   at 0, flag bytes at `size(T)`): Pending
   set/valid/consume/peek/consumed/try_consume, Next
   set/valid/peek/take, Poison set/get/is_init/uninit.
   The valid byte keeps its three-state encoding
   (1 valid, 0 stale-invalid with payload retained for
   tracing, 2 no-payload-invalid); `valid()` tests
   `== 1`, set/consume/peek/take/get fault codes are
   unchanged (1/2/3/7/8/9/6, try_consume-twice 12), and
   payload copies are the inline memmove lowering.
   `peek_mut` remains unsupported in codegen (no shim
   existed for it either; a body using it honest-falls
   back, as before). Direct `Pending::new()` /
   `Next::new()` in a body likewise remains a fallback
   (construction, batch 6): compiling it exposed
   `Vec<Pending>` collect in the stdlib arbiters, whose
   `vec_new`/`vec_push` imports the wasm differential
   harness has no invented shim for — that coverage gain
   belongs with the alloc batch, not smuggled into 5a.
2. **Batch ops inline**: entries at 0, `len`/`written`
   u64s at `align_up(N * size(T), 8)`. push (fault 6001
   on full, `written` high-water updated), len/is_empty/
   is_full/capacity/clear (entries + written retained
   stale), as_slice/index/iter/collect/for/fold read the
   contiguous entries directly, drain copies the live
   entries out and zeroes `len`, `new`/`default` zero
   the value. Stub generation for
   `__cl_pending_*`/`__cl_next_*`/`__cl_poison_*`/
   `__cl_batch_*` deleted; cache versions bumped
   (codegen 43, stub signature 28, split render 51).
3. **Wasm-differential harness** invented slot/batch
   shims deleted on both sides (generic.mjs, run.py,
   generic_driver.rs) so a regression import fails
   loudly; the harness commit step now uses canonical
   Next layout (payload at +0, valid byte at +size,
   cleared to 0 with stale payload retained) instead of
   the invented state-byte-at-+0 representation. The
   batch `written` word is now maintained by compiled
   push (the invented shim did not), identically on both
   sides.

Verification: wasm differential 9/9, layout
differential divergence 0 (39,564/39,564 canonical ==
typed), Nova driver spot differential (exit-42,
branch+mem with latencies 2/2 and randomized I-cache,
100-iteration sum loop, timeout) byte-identical in
rc/cycles/committed/pc/registers/memory vs the plain
rustc Nova baseline; `frontend-bench.py --verify`,
`frontend-oracle.py`, and `frontend-oracle.py --split`
green (13 states byte-identical each).

### 5b prep: CompHandle borrow/guard inline (implemented)

`borrow`/`borrow_mut` on a CompHandle no longer import
`ratchet_comp_borrow(_mut)_typed_aligned` /
`ratchet_guard_ptr` / `ratchet_guard_free`: codegen
computes the instance pointer inline from the transition
24/8 handle (`rc` at +16, value at
`align_up(16, align(T)) + max(8, align(T))` in the Rc
allocation) — exactly the abi computation, minus the
boxed guard (`Guard::Raw` carried no RefCell borrow
check to preserve). Nova imports 771 -> 767 (runtime
411 -> 407, `ratchet_*` 8 -> 4: sim_new_into,
sim_set_sched_seed, sim_tick_reset, sim_tick_with_ctx),
0 fallbacks native + wasm. When CompHandle flips to
the 16-byte `{id, epoch}` arena handle this inline
becomes an arena lookup. Driver spot differential
byte-identical vs the rustc baseline; wasm differential
9/9, bench `--verify`, oracle, oracle `--split`, and
layout differential (divergence 0) green.

### 5b step 1: summary derivation + derived-rdy compilation (implemented)

Frontend owns guard/summary derivation and derived-`rdy`
compilation; caller/bind/Sim imports unchanged at 767
(runtime 407: caller 332, bind 57, sim 14, `ratchet_*` 4),
0 fallbacks native + wasm. This is the prerequisite the
5b-prep note named: flipping Caller to the `{id, epoch}`
arena handle needs frontend summaries (elaborate/schedule)
and frontend-compiled rdy (binding-table dispatch target)
before the typed registration can go.

1. **Structured derivation API in ratchet-derive**
   (`DerivedSummary`, `ActionSummary`,
   `derive_impl_summaries`, `derive_action_summary`,
   `derive_pure_fn_ops`): the same Deriver/PureWalk
   `expand_impl`/`expand_pure` run, exposed as data.
   `Derived::summary_tokens` now renders through the
   public form, so registration tokens cannot drift from
   the structured summary. Latency summaries carry the
   synthetic `__latency_<name>` state-field write/read and
   `vis = pipe`, exactly as registration builds them.
   Helper calls stay unresolved descriptor paths in the
   summary; `derive_pure_fn_ops` resolves them (ops +
   push sites, nested descriptors folded by the consumer).
2. **Model carries guard/summary**: `ActionDef` gains
   `guard`, `summary`, `guard_summary`, `callee_vis`,
   `family`, `latency`, `summary_error`; `ComponentDef`
   gains `method_kinds`. Summaries derive at model build
   over materialized bodies (pure-method bodies stay
   blank; only their kind is consulted), clone into
   specialized instantiations, and re-derive on body-hash
   change under resident reuse (guard/family are header
   data). Derivation failure is recorded per action, not
   fatal at parse: stub derive expansion reports the same
   error.
3. **Derived rdy compiled**: one frontend function per
   callee, `__cl_<Comp>___cl_rdy_<action>` (family callees
   take the bind-time index), guard && slot/batch/helper
   checks mirroring derive's `__cl_rdy_<action>` exactly
   (set-writes minus consume-before-set and batch-checked
   fields; batch room/capacity; helper checks from
   resolved descriptor ops). Native object
   `model_rdy_<Comp>_<action>.o`; wasm export. Failures
   land in `rdy_fallbacks` (sidecar `action_summary`),
   never the action fallback set — typed rdy still serves
   caller dispatch until the arena batch. Codegen cache
   version 45.
4. **Sidecar export**: `runtime.actions` (kind, args/ret
   keys, guard tokens, vis, family, latency, summary +
   guard summary, rdy symbol/compiled/fallback) and
   `runtime.action_summary` counts — the input arena
   binding/Sim emission consumes.
5. **Differential** (`scripts/frontend-summary-differential.py`,
   binary `summary-differential-tree[-tb]`): frontend
   summaries vs derive-expansion registration tokens
   (summary, guard summary, vis, family, guard expr) for
   every registered action; latency counted, not
   token-compared (summary built in a variable).
   stdlib 430 actions compared (2 latency skipped),
   Nova 646 compared, 0 mismatches both.
6. **Rdy semantic differential**: bench `--verify` rdy
   fixture (guard, two-push batch room, family lane,
   helper set-write) compares compiled rdy against typed
   `__cl_rdy_*` over slot/batch states: green. Nova:
   571 actions, 476 callees, **476 rdy compiled, 0 rdy
   fallbacks, 0 summary errors**; native objects
   2,477 -> 2,953, wasm defined 2,480 -> 2,956
   (21,162,464 -> 21,416,529 bytes, +1.2%), imports
   unchanged 767, 0 fallbacks. Gates: bench `--verify`
   (incl. rdy fixture), oracle, oracle `--split`, wasm
   differential 9/9, layout differential divergence 0,
   Nova driver spot differential byte-identical vs the
   rustc baseline. Note: `ratchet-derive` unit test
   `divmod_sites_and_assert_note_collected` fails at the
   base commit too (pre-existing, verified by stash).

### 5b step 2: registration-metadata export (implemented)

Frontend owns component registration metadata; caller/bind/
Sim imports unchanged at 767 (runtime 407), 0 fallbacks
native + wasm, Nova wasm bytes unchanged (21,416,529).
Preparatory for arena binding/Sim emission: no import
class flips yet.

1. **Structured registration API in ratchet-derive**
   (`ComponentRegistration`, `FieldRegistration`,
   `ProbeRegistration`, `HookOp`, `ContractRegistration`,
   `derive_component_registration`,
   `derive_interface_contracts`): field table (class, vis,
   shape, next pairing, batch, probe layer/target, default/
   uninit/const_cfg, caller kind, trace contribution,
   wiring types), caller fields, probes (layer, rw target
   field/index/kind, apply point, inner type),
   reset/auto-commit/clear hook operations in declaration
   order, synth class, declared interfaces, and interface
   contract bounds as data. Derivation shares the
   expansion's decision helpers (next pairing, probe-target
   validation, shape/batch/caller-kind classification,
   interface bound parsing), so structured and token forms
   cannot drift in those decisions; `expand_component`
   remains the full validator.
2. **Model carries registration**: `ComponentDef` gains
   `registration` / `registration_error`, derived at model
   build from the component struct item and cloned into
   specialized instantiations.
3. **Sidecar export**: `runtime.components` (per
   non-generic component: fields merged with substituted
   type key + canonical offset, caller fields, probes,
   hooks, plain fields, latencies with synthetic state
   field, implements + impl-side implements + resolved
   contracts), `runtime.contracts`,
   `runtime.registration_summary`. Nova: 52 components,
   326 caller fields, 0 registration errors, 0 probes/
   latencies/contracts (none in the model); stdlib
   contracts 8.
4. **Differential**
   (`scripts/frontend-registration-differential.py`,
   binary `registration-differential-tree[-tb]`):
   structured metadata vs derive-expansion registration
   tokens (`reg.comp`, `FieldInfo` table,
   `reg.caller_field`/`reg.probe`/`reg.interfaces`, hook
   bodies rendered from structured ops, `reg.latency`,
   `ContractInfo::new` bounds). stdlib 95 components /
   600 fields / 27 caller fields / 285 hooks / 2
   latencies / 8 contracts, Nova 61 components / 1,585
   fields / 325 caller fields / 183 hooks, 0 mismatches
   both. Probe coverage is fixture/unit only (no probe
   fields in stdlib or Nova).

Verification: bench `--verify`, oracle, oracle `--split`,
wasm differential 9/9, summary differential (430 stdlib /
646 Nova), registration differential above, layout
differential divergence 0; Nova driver spot differential
byte-identical vs the rustc baseline. `ratchet-derive`
unit tests 68 pass + the pre-existing
`divmod_sites_and_assert_note_collected` failure.

### 5b step 3: pure elaboration core + frontend schedule (implemented)

Preparatory again: imports stay 767. Elaboration
(schedule ordering + every elaboration check) is now a
pure function over summaries + registration metadata +
an explicit instance/binding graph, shared by the typed
runtime and the frontend:

1. **`ratchet_derive::elab`** (new): `elaborate(&ElabInput)
   -> Result<ElabOutput, String>` — registration identity,
   synth closure, binding completeness, summary
   resolution, guard purity, phase, declared-superset,
   interface contracts, call resolution, unique call
   site/consumer, single next writer, commit discipline,
   vis resolution, schedule graph + cycle path,
   reachability/ambiguity, lifecycle, deterministic (or
   seeded) topological order, parallel plan. Ported from
   `Sim::elaborate` with error strings preserved.
   `DerivedSummary` gained charged-summary support
   (`helper_mut_fields`/`helper_writes` + `charge_helper`,
   mirroring registration-time charging).
2. **`Sim::elaborate` delegates**: it converts registrar/
   bindings to `ElabInput` and maps the output back
   (`BOUND_CALLERS` cell-identity checks stay runtime-side;
   error precedence among simultaneous faults can differ
   from the pre-port order). `ratchet` now depends on
   `ratchet-derive` directly. Full `ratchet` +
   `ratchet-stdlib` suites green.
3. **Frontend `schedule[-tree|-tb] <model> <graph.json>`**:
   builds the same input from model summaries (charged
   via helper-op resolution) + registration metadata
   (step 2) + graph JSON (instances, bindings, externals,
   witnesses, seed, vec lengths, handle targets) and
   prints the numbered listing or the elaboration error.
   `elaborate-json <input.json>` elaborates a serialized
   input (sidecar summary format).

Differential (`scripts/frontend-schedule-differential.py`,
fixture `fixtures/schedule.rs`): 12/12 cases match the
typed `Sim` exactly — pipeline, seeded, witness, batch,
family, latency, stdlib IncrStage listings; unbound,
unique-consumer, ambiguous-ordering, contract, and
declared-superset errors. Phase/cycle errors are covered
by `elab` unit tests (the macro rejects the phase shape
in source). Nova: a scratch TB build against local
ratchet dumped its elaboration input (51 comps, 93
actions, 463 methods, 386 caller fields, 5 externals,
seed 42); frontend `elaborate-json` reproduces the
49-node schedule listing identical. That round-trip
validates input conversion/serialization completeness —
both sides run the same core by design; the fixture/
stdlib differential is the metadata/summary check.
Frontend-built Nova graph input still needs construct-
time wiring extraction (hierarchical generic `build()`
code), which lands with construction emission.

### 5c: arena dispatch flip — blocked on construction emission

Not landed; imports stay 767 (runtime 407 = caller 332,
bind 57, sim 14, `ratchet_*` 4). The prerequisites are
in place (compiled actions, derived rdy 476/476,
registration metadata, pure elaboration), but the flip
itself is all-or-nothing coupled with construction
emission (batch 6), for four concrete reasons:

1. **Binding-table population lives in rustc code.**
   Caller/LatencyCaller `{id, epoch}` dispatch needs an
   arena table mapping id -> (target comp ptr, action
   fn, rdy fn, epoch). Entries are created by
   `bind`/`bind_latency`/`bind_declared`/`bind_contract`
   during construction, which is still stub-compiled
   user code (construction 269 imports) resolving to the
   typed runtime (`CallerInner` + `BOUND_CALLERS`
   registry, sim.rs). A dispatch-only flip would require
   the stub's bind calls to write the frontend arena —
   symbol interposition across stub and frontend objects
   — or dual registration keeping both tables in sync
   through rebind/epoch invalidation.
2. **Trace/tap wrapping is on the typed call path.**
   `CallerState::install_trace` wraps `call_fn`
   (summary.rs), taps live in `CallerInner`
   (sim.rs `Sim::tap`), latency response state/info in
   `CallerInner` (latency.rs). Arena dispatch bypassing
   `CallerInner` silently drops trace capture, taps, and
   latency resp state unless the table entry carries the
   wrapper — which is installed after binding, by Sim,
   through the same registry the flip removes.
3. **CompHandle 24/8 -> 16/8 is a layout break** across
   every component embedding a handle plus borrow/guard
   codegen (currently Rc-allocation pointer arithmetic);
   stub-typed handles and arena handles cannot mix in
   one design, so it must flip with construction.
4. **Sim tick emission needs the arena**: schedule order
   is pure now (5b step 3), but tick phases iterate
   comp instances, reset/auto-commit/clear hooks, and
   externals — instance storage and hook dispatch are
   construction-side state.

Unblock order: construction emission (comp arena
allocation + bind writing the arena table + CompHandle
16/8) -> Caller/LatencyCaller dispatch to compiled
actions/rdy with trace/tap entries in the table ->
Sim tick emission over the arena + pure schedule.
Each step differential-verifiable against the typed
runtime once construction is frontend-emitted.

### 6a: const materialization (implemented)

Const shims are gone. Nova imports 767 -> 550
(construction 269 -> 52, exactly the `cl_new` family;
runtime 407, alloc 85, driver 6 unchanged), 0 fallbacks
native + wasm, native objects 2,953 -> 3,180, wasm
defined 2,956 -> 3,183 (22,001,706 bytes).

1. **Frontend-emitted `__cl_const_<key>` definitions**:
   every const a compiled entry references (recorded at
   the call site, interleaved to fixpoint with helper
   instances since an initializer may call a helper or
   reference another const) is compiled by lowering its
   initializer as a synthetic plain-ABI function
   `(0, out, desc) -> i32` in the const's defining
   module (`Model::const_modules`). Aggregate/enum/array
   literals and scalar const-fn calls materialize
   through the same lowering as action bodies; no
   separate const evaluator. Nova: 226 const definitions
   compiled (217 imported at base, the rest referenced
   only from other consts), 0 const fallbacks.
2. **Honest fallback kept**: an initializer that does
   not lower is recorded in `const_fallbacks` (sidecar
   per-const `compiled`/`fallback`) and the stub shim
   serves it under the same name and the new ABI; the
   stub emits no shim for compiled consts. Struct
   literals now resolve duplicate struct names through
   the expected type / module name map
   (`cl::types::TranslateReq` was the one Nova case).
   Cache versions bumped (codegen 46, stub signature
   29, split render 52).

Verification: bench `--verify`, oracle, oracle
`--split`, wasm differential 9/9, layout differential
divergence 0, summary differential (430 stdlib / 646
Nova, 0 mismatches), registration differential (95/61
components, 0 mismatches); Nova driver test
(`o3_core_bare_metal_tb` against the emit) 3/4, the
FST trace_finish leaf-count failure identical at the
base commit (pre-existing, not a const regression;
plain-rustc Nova passes 4/4).

### 6b: cl_new emission + slot/caller constructors (implemented)

Construction imports reach 0. Nova imports 550 -> 492
(construction 52 -> 0, runtime 407 -> 401; alloc 85,
driver 6 unchanged), 0 fallbacks native + wasm, native
objects 3,180 -> 3,253, wasm defined 3,183 -> 3,256
(24,298,020 bytes).

1. **Frontend-emitted `__cl_cl_new_<Comp>` definitions**
   for every component a compiled entry constructs,
   synthesized from registration metadata (field
   class/shape/default/uninit/caller-kind) as field
   assignments through `self` = out on ABI
   `(out, plain..., desc) -> i32` — no whole-component
   local, so large components (FUPool) fit the frame
   budget. Init expressions mirror derive's `init_expr`
   exactly. Interleaved to fixpoint with consts/helper
   instances (defaults reference consts; nested
   construction references other cl_new). Nova: 52/52
   compiled, 0 cl_new fallbacks; const definitions
   compiled rise to 247 (cl_new defaults). Probe fields
   are an honest fallback (typed probe cells are
   runtime-owned); any synthesis/lowering failure keeps
   the stub shim under the same name/ABI, recorded in
   `cl_new_fallbacks` / sidecar `construction_summary`.
2. **Slot constructors inline**: `Pending::new` /
   `Next::new` (and `default`) lower to zeroed payload
   + valid byte 2 via `slot_new_inline`, with turbofish
   type extraction. The stdlib arbiters' `construct`
   bodies now compile (wasm-differential arbiter
   fallbacks 2 -> 0).
3. **One caller-unbound facade**:
   `ratchet_caller_unbound_into(out)` in ratchet-abi
   replaces the per-type `__cl_caller_unbound_*` shims
   (7 Nova imports -> 1) and serves
   Caller/LatencyCaller/ContractCaller construction in
   cl_new bodies without ~100 new per-type imports. All
   caller handles are 16/8 and `CallerInner` size is
   independent of A/R; this is transitional until the
   arena binding table replaces `CallerInner`.
   Cache versions bumped (codegen 47, stub signature
   30, split render 53); bench `--verify` needle updated
   (the stub no longer carries the cl_new turbofish
   shim call); wasm-differential harness shims updated
   for the cl_new ABI, the unbound facade, and invented
   vec_new/vec_push (arbiter construct now compiles).

Verification: bench `--verify`, oracle, oracle
`--split`, wasm differential 9/9 (arbiter fallbacks
2 -> 0; fifo/bits-fifo/param/elastic/crc/m-unit/arith
imports 0), layout differential divergence 0, summary
(430/646) + registration (95/61) differentials
0 mismatches, schedule differential 12/12; Nova driver
test against the emit 3/4 with the same pre-existing
FST trace_finish failure as at base.

### 6c: plaincall body compilation (implemented); arena/Sim blocker updated

Nova imports 492 -> 489 (driver 6 -> 3: plaincall
4 -> 1; runtime 401, alloc 85 unchanged), 0 fallbacks
native + wasm, native objects 3,253 -> 3,256, wasm
defined 3,256 -> 3,259 (24,310,779 bytes).

Generic plain-method instantiations (`__cl_plaincall_*`)
now compile from the generic body at exact generic
arguments (const/type args bound in a synthetic
component, signature substituted at the call site),
interleaved to fixpoint with consts/cl_new/helper
instances. Nova: 3/4 compiled
(`FreeListState::<12|16|24>::initialized`); the one
honest fallback is `O3Core::<1, 32, 16, 16>::build`,
recorded in `plaincall_fallbacks` / sidecar
`construction_summary`: *generic type item `FeT` is not
supported in CL bodies* — the build/wiring bodies use
local generic type aliases, `format!` instance names,
`borrow_mut()` chains, and `bind(.., X::action_ref())`
surface that construct-time wiring extraction must
lower. The stub shim (same name, plain-call ABI now
returning i32) still serves it. Cache versions bumped
(codegen 48, stub signature 31, split render 54).

Verification: bench `--verify`, oracle, oracle
`--split`, wasm differential 9/9, layout differential
divergence 0, summary (430/646) + registration (95/61)
differentials 0 mismatches, schedule differential
12/12; Nova driver test against the emit 3/4 with the
same pre-existing FST trace_finish failure as at base.

**Remaining batch-6/5c blocker, precise.** Construction
emission proper is done (consts, cl_new, slot/caller
constructors, plaincall bodies): construction imports
are 0 and the only driver plaincall left is
`O3Core::build`. Arena instance storage + CompHandle
16/8 `{id, epoch}` + Caller/LatencyCaller arena
dispatch + Sim tick emission remain coupled, now for
three concrete reasons (the 5c list narrowed by 6a-6c):

1. **Wiring bodies are not yet frontend-lowered.**
   `build`/`construct` bodies (the `O3Core::build`
   fallback above) are where `sim.add_named`, `bind`,
   and handle borrows execute; until generic type
   items, `format!` names, `borrow_mut` chains, and
   `*_ref()` bind arguments lower, binding-table
   population still happens in stub-compiled code
   calling the typed runtime (`CallerInner`,
   `BOUND_CALLERS`, sim.rs). An arena dispatch flip
   before that needs dual registration kept in sync
   through rebind/epoch invalidation.
2. **Trace/tap/latency state lives on the typed call
   path** (`CallerState::install_trace` wraps
   `call_fn`; taps and latency response state in
   `CallerInner`). Arena dispatch to compiled
   actions/rdy must carry trace/tap entries in the
   table, installed after binding by Sim through the
   registry the flip removes; bypassing it silently
   drops trace capture (the FST differential is the
   gate, and it already fails pre-existing at base:
   sampled 175,078 leaves for 198,044 signals).
3. **CompHandle 24/8 -> 16/8 is a layout break** across
   every component embedding a handle plus
   borrow/guard codegen (currently Rc-allocation
   pointer arithmetic); typed and arena handles cannot
   mix in one design, so it flips with arena instance
   storage and Sim tick (phases iterate instances,
   reset/auto-commit/clear hooks, externals, probe
   sample/apply, trace capture — schedule order itself
   is already pure, batch 5b step 3).

Unblock order: wiring-body lowering (generic type
items + format!/borrow/bind-ref) -> arena instance
storage + CompHandle 16/8 + bind writing the arena
table -> Caller/LatencyCaller dispatch with trace/tap
table entries -> Sim tick emission over the arena.
Remaining imports after 6c: runtime 401 (caller
call 129 / rdy 114 / try_call 82, bind 57, add_named 7,
declare_external 5, elaborate 1, trace_finish 1,
`ratchet_sim_*` 4, unbound facade 1), alloc 85,
driver 3 (O3Core::build plaincall + 2 pure fallbacks).

Next scope is wiring-body lowering + arena instance storage/CompHandle 16/8 (batch 6 remainder), then 5c (arena binding table
+ Caller/LatencyCaller dispatch + Sim
registration/elaborate/schedule/tick/trace), still
coupled as the 5b-prep note describes, now with the
summary/rdy prerequisites in place. Remaining typed
surface to port, inventoried: `CallerInner`
target/declared/contract + `BOUND_CALLERS` elaboration
checks, trace/tap wrapping on the call path, latency
response state, CompHandle 24/8 -> 16/8, Registrar
records (comp fields/trace fields/reset/auto-commit/
clear hooks, probes, latencies), Sim tick phases
(elaborate/schedule ordering ported in 5b step 3),
trace describe/sample.

### 7a: wiring-body lowering + last driver fallbacks (implemented); arena/Sim still coupled

Nova imports 489 -> 894 (driver 3 -> 0; runtime
401 -> 758, alloc 85 -> 136), 0 fallbacks native +
wasm, native objects 3,256 -> 3,267, wasm defined
3,259 -> 3,270 (24,446,550 bytes). The total rises
because the wiring bodies are now frontend-compiled
and explicitly reference the bind/add_named/format
facade shims that were previously internal to the
rustc stub serving `O3Core::build`; the driver class
is empty and construction is fully frontend-owned
(const 249, cl_new 52, plaincall 9/9, no fallbacks).
The rise is the measured surface the arena flip must
replace: bind 370, add_named 51, caller
call/rdy/try_call 129/114/82, format 55.

Wiring-body lowering: block-local generic and
non-generic type aliases (`type FeT = FrontendV2<...>;`
used as `FeT::<NT>::build(..)`, `BtbT::construct(0)`)
expand at exact generic arguments and shadow module
aliases; generic-component associated calls without
turbofish resolve the exact instantiation instead of
the unspecialized base plain method; `bind` family
arguments may be runtime indices (dynamic `usize`
shim arguments, `dyn` name component) as well as
consts; plaincall thin-reference ABI unified
(pointer-to-pointer at both compiled and stub-shim
boundaries — the two conventions previously differed
and segfaulted once a compiled wiring body took
`&mut Sim`). Let-temp compaction reclaims large
(>64-slot) initializer temp regions so wiring bodies
fit the frame; unrestricted compaction miscompiled
Nova (driver stall) even with wiring forced to
fallback, mechanism not isolated, so compaction stays
restricted to large temp regions — a named caveat,
not proven sound in general.
`RATCHET_FRONTEND_FORCE_FALLBACK` now also names
plaincall functions (bisect knob).

Last driver fallbacks: called non-generic helper
instances compile from their bodies regardless of
pure-module membership (honest shim fallback on
lowering failure), which brought in `ceil_log2` and
`parse_elf64`/`parse_elf64_entry`. The latter needed
`T::from_le_bytes(slice[a..b].try_into().unwrap())`
(and `from_be_bytes`), slice-range references on
slice bases, byte-string literals, slice/str
elementwise equality, `&str.into()` to String, and
tuple/push type inference for `Vec::new()`. Cache
versions bumped (codegen 50, stub signature 33,
split render 56).

Verification: bench `--verify`, oracle, oracle
`--split` (13 states byte-identical each), wasm
differential pass, layout differential migrated/known
values match, summary (430/646) + registration
(95/61) differentials 0 mismatches, schedule
differential 12/12; Nova driver test against a fresh
native emit 3/4, the failure exactly the pre-existing
FST trace_finish leaf count (sampled 175,078 leaves
for 198,044 signals), ELF-loader tests passing with
compiled `parse_elf64`.

**Remaining blocker, precise.** Steps (2)-(4) of the
6c unblock order are not done: arena instance storage
+ CompHandle 16/8 `{id, epoch}` + bind writing the
arena table, Caller/LatencyCaller dispatch to compiled
actions/rdy with trace/tap/latency table entries, and
Sim tick emission must still flip together. Wiring
bodies now execute in frontend code, so the table
population sites are explicit (bind 370 / add_named 51
imports above), but they still call the typed runtime
facade (`CallerInner`, `BOUND_CALLERS`); trace/tap/
latency state still lives on that typed call path
(`CallerState::install_trace`), and CompHandle is
still 24/8 Rc-based, so typed and arena handles cannot
mix and bypassing `CallerInner` would silently drop
trace/taps/latency unless table entries carry that
state installed by Sim after binding. Remaining
imports: runtime 758 (bind 370, call 129, rdy 114,
try_call 82, add_named 51, declare_external 5,
elaborate 1, trace_finish 1, caller_unbound_into 1,
`ratchet_sim_*` 4), alloc 136 (format 55, container
ops/clone/from_str/as_str the rest), driver 0.

### 8a: alloc inline — Vec/String/Box/clone + host allocator (implemented)

Nova imports 894 -> 838 (alloc 136 -> 78, host 0 -> 2,
runtime 758 unchanged), 0 fallbacks. Vec new/push/
len/data/remove/clear, String from_str, `&Vec`/`&String`
fat-pair coercion, Box::new, and clone (Caller/
LatencyCaller/CompHandle refcount bump, Vec/String deep
copy) lower inline against the std header layout
`{cap, ptr, len}` (24/8; word order verified against
rustc — the `{ptr, len, cap}` order sketched earlier in
this doc is not std's and is not adopted, so compiled
values interop with typed stub/driver values during the
transition). Growth: cap 0 -> 4 elems (8 for 1-byte
elems), then doubling, matching std's minimum
allocation; `remove` bounds failure is a dynamic fault
code. Element drop/clone glue is not run: clear/remove/
clone inline only where elements are plain data
(non-plain clear and VecDeque/HashMap clone keep their
shims until 8b), and heap buffers leak into the arena
as before.

Allocation itself is the fixed host import set
`__cl_alloc(size, align)`, `__cl_realloc(ptr, old_size,
new_size, align)` (old_size 0 = fresh alloc, so a
dangling empty-Vec pointer never reaches the
allocator), `__cl_free(ptr, size, align)` (defined,
not yet referenced), classified `host`, not `alloc`.
The native stub defines them over the std allocator in
the fault crate, so buffers interop with typed
Vec/String; wasm hosts provide them over linear memory
(the differential harness bump-allocates and its
invented Vec shims are deleted, so a regression import
fails loudly). Literal `add_named` names no longer go
through a format shim (format 55 -> 54).

Remaining alloc 78: format 54, VecDeque 21 (new 4,
push_back 4, push_front 1, pop_front 4, front 4,
clear 4), HashMap 3 (new, get,
entry_or_insert_with). Next: 8b canonical
ClVecDeque/ClHashMap + inline ops, 8c format emission,
then the arena flip (7a blocker unchanged).

Verification: bench `--verify`, oracle, oracle
`--split` (13 states byte-identical each), wasm
differential 9/9; Nova driver test against a fresh
native emit 3/4, the failure exactly the pre-existing
FST trace_finish leaf count (sampled 175,078 leaves
for 198,044 signals). First Nova run segfaulted in a
format shim: header words were written `{ptr, cap,
len}`; std is `{cap, ptr, len}`. Fixed in codegen,
layout descriptor, and both differential harnesses.

### 8b: canonical ClVecDeque/ClHashMap + inline ops (implemented)

Nova imports 838 -> 815 (alloc 78 -> 54, all remaining
alloc is format; host 2 -> 3 as `__cl_free` is now
referenced; runtime 758 unchanged), 0 fallbacks.
`VecDeque<T>`/`HashMap<K, V>` in model state are now
`::ratchet::ClVecDeque`/`ClHashMap` in the stub (same
rewriting machinery as ClOpt/ClRes/ClTupleN, including
`VecDeque::new()` path rewriting in retained bodies and
std<->canonical conversion via collect at retained-body
boundaries), repr(C) headers `{cap, ptr, len, head}`
and `{cap, ptr, len, tomb}` (32/8; HashMap shrinks
from the 48-byte transition blob). Algorithms are the
contract both sides implement: power-of-two cap,
VecDeque head-index ring (grow 0 -> 4 -> doubling, copy
in ring order, free old), HashMap open addressing with
linear probing from `(hash | 2) & (cap - 1)`, stored
hash word 0 = empty / 1 = tombstone / else `hash | 2`,
grow when `(len + tomb + 1) * 2 > cap` (rehash in
place when tombstones dominate), entry slot
`{hash, key, val}` repr(C). Hashing is a fixed
FxHash-style `ClHasher`, never SipHash, so tables are
interchangeable between compiled and typed code.

Compiled inline: VecDeque new/push_back/push_front/
pop_front/front/len/is_empty/clear (plain-data elem;
non-plain clear keeps the shim) and plain-data clone
(push-order, matching typed Clone cap sequence);
HashMap new/len/is_empty/clear (plain key+val),
plain-data clone (verbatim table copy), and
get/get_mut/contains_key/remove/insert/
entry().or_insert_with for scalar keys (int/bool/char,
replicating the Hash `write_*` sequence). Non-scalar
keys keep the stub shim, which now operates on the
canonical table through the typed API. Element/key
drop glue is not run on the inline paths (same caveat
as 8a).

Verification: canon unit tests (layout + ops incl.
rehash/remove/entry/clone), bench `--verify`, oracle
`--split` 13 states byte-identical, wasm differential
9/9, layout differential migrated/known values match
(canonical vs rustc size totals equal), Nova driver
3/4 with the pre-existing FST trace_finish leaf-count
failure unchanged. Remaining alloc: format 54 (8c);
arena flip blocker (7a) unchanged.

### 8c: format! emission (implemented)

Nova imports 815 -> 762 (alloc 54 -> 1; host 3, runtime
758 unchanged), 0 fallbacks. `format!` lowers inline
when every piece/arg is supported: literal text with
`{{`/`}}` escapes, positional `{}`/`{n}`, specs
`[[fill]align][+][#][0][width][type]` with type Display,
`x`/`X`/`o`/`b`, or `?` for str/String/int/bool; args
`&str`, `String`, `&String`, int (<= 64-bit, signed
decimal with sign, signed hex/oct/bin as the
two's-complement pattern at type width), bool. The
result String is built by appends through the host
allocator (doubling growth; capacity may differ from
std `format!`, observable only via `capacity()`).
Debug for strings is quoted with the common escapes
(`\"`, `\\`, `\n`, `\r`, `\t`); other control/non-ASCII
bytes pass through, a documented divergence from std
Debug for exotic text. Unsupported pieces (floats,
precision, Debug of other types) keep the format shim:
Nova's precise alloc remainder is 1,
`format!("trace_finish failed: {:?}", io::Error)`.

Verification: bench `--verify`, wasm differential 9/9,
Nova driver 3/4 with the pre-existing FST
trace_finish leaf-count failure unchanged (instance
names now built by inline format through wiring).
Alloc family is done modulo that one Debug shim;
remaining surface is runtime 758 (arena flip, 7a
blocker) + host 3.

### 8d: arena flip — precise blocker (alloc done, runtime coupled)

Batch 8 landed alloc (8a-8c): Nova imports 894 -> 762,
alloc 136 -> 1 (Debug of `io::Error`), host 3
(`__cl_alloc`/`__cl_realloc`/`__cl_free`), driver 0,
0 fallbacks. Runtime remains 758: bind 370, call 129,
rdy 114, try_call 82, add_named 51, declare_external
5, elaborate 1, trace_finish 1, caller_unbound_into 1,
`ratchet_sim_*` 4. No verified sub-batch of the arena
flip was landed; the coupling is exact, not a matter
of sequencing:

1. **Bind cannot go inline alone.** A compiled bind
   would write a binding-table entry (instance,
   trampoline, descriptor, target ids), but typed
   `bind` also registers the caller in the thread-local
   `BOUND_CALLERS` list and installs `declared` /
   `contract` / `trace_meta` objects on `CallerInner`;
   typed `Sim::elaborate` verifies every live bound
   caller against registered caller fields through that
   list. Skipping registration makes elaboration fail;
   keeping it means bind still calls typed code.
2. **Dispatch cannot bypass `CallerInner` alone.**
   Trace (`CallerState::install_trace` wraps `call_fn`),
   taps (`CallerInner::taps`), and latency response
   state live on the typed call path. Inline dispatch
   through a table entry needs pre/post hook fields on
   the entry, installed by Sim/tap registration, plus
   per-(component, action, family-index) trampolines
   unpacking the caller arg tuple into the action's
   split-argument ABI (a generic indirect call cannot
   match wasm signatures). Trampoline generation is new
   frontend machinery (synthetic jobs), not a lowering
   tweak.
3. **CompHandle/Caller representation flip is
   crate-wide.** `CompHandle` 24/8 Rc-based -> 16/8
   `{entry, epoch}` and arena instance storage touch
   `crates/ratchet` (Sim, summary/registration,
   snapshot, trace layout), `ratchet-derive` hooks, and
   every typed consumer in the stub/driver; typed and
   arena handles cannot mix during the transition.
4. **add_named is registration.** The 51 imports are
   per-component because `Sim::add_named` runs
   derive-generated `cl_register`/`cl_register_actions`
   (fields, hooks, action/method/probe/latency records
   as typed closures). A synthetic add_named needs the
   registrar to become table-driven from the exported
   registration metadata (5b step 2) plus hook/action
   function pointers — the same table the tick loop
   then executes.
5. **Sim tick/elaborate/trace** execute over those
   typed records (phases, latency advance, probe
   forces, FST sampling through `TraceState`); emitting
   tick requires the table-driven registrar of (4) and
   a host I/O contract for trace output
   (`__cl_host_*`), and must not regress the
   pre-existing FST leaf-count failure (sampled
   175,078 leaves for 198,044 signals at base and at
   every 8x checkpoint; plain-rustc Nova passes 4/4).

Design that unblocks, in order: (a) repr(C) binding
entry in `crates/ratchet` carrying both raw dispatch
fields (instance, trampoline, rdy, descriptor, bound
flag, target ids, trace/tap/latency hooks) and the
typed fields, with `Caller` staying 16/8
`{entry, epoch}`; (b) frontend trampoline synthetic
jobs per bind site; (c) table-driven registrar from
registration metadata, dual-registered against the
typed Sim for differential verification; (d) CompHandle
flip + arena instance storage; (e) Sim
tick/elaborate/declare_external/trace emission over
the tables. Each step is verifiable against the Nova
driver differential (3/4, FST failure identical) and
the summary/registration/schedule differentials, all
green at 8c.

### 9a: repr(C) binding entry (implemented)

Batch 9 step (1) (§8d unblock order (a)). Nova imports
unchanged at 762 (runtime 758, alloc 1, host 3), 0
fallbacks: this is the entry the trampoline/dispatch
steps consume, not an import flip yet.

`CallerInner` is now `BindingEntry<A, R>`, `#[repr(C)]`
with a raw prefix (`RawBinding`, 176/8, all-u64 words:
bound, epoch, instance, call/rdy trampoline, desc,
sim, comp, family index, arg/ret sizes, trace/tap/
latency hook ctx+pre+post triples, registration
descriptor, flags) followed by the typed fields
(target, declared, contract, trace meta, taps, latency
state) elaboration/trace/tap still consume. `Caller`
stays 16/8 `{cell, epoch}`; the entry sits at cell+24
(RcInner counters + RefCell borrow cell), the same
Rc/RefCell layout computation CompHandle borrow
already relies on, unit-tested against the stored Rc
word. `bind` (and the ratchet-abi raw bind) stamps
bound/sim/comp/index, bumps the entry epoch (and the
`Caller` epoch word), clears stale hook/descriptor
words, and installs typed adapter trampolines
(`RawCallTrampoline`/`RawRdyTrampoline` ABI:
`(instance, index, args, out, desc, entry) -> i32`
fault code; rdy `(instance, index, desc, entry) ->
i32` 1/0/negative-fault) that invoke the typed
`call_fn`/`rdy_fn`, so a caller bound only through
the typed path already dispatches through the raw
entry. `Caller::__cl_install_raw` replaces the
adapters with frontend trampolines and sets
`RAW_FLAG_FRONTEND_TRAMPOLINE` (step (2)).

Hooks: `Sim::tap` installs the raw tap hook (pre
clones args into per-tap finishers, post records the
return; cleared when the last receiver drops), and
trace installation installs the raw trace hook
(pre/post arg/ret leaf capture) only when the
trampoline is frontend-emitted — adapter dispatch
goes through the `call_fn` trace wrapper, so exactly
one capture path runs per call. Latency hook words
are reserved; `bind_latency` still installs the
typed adapter and resp state stays typed.

Verification: `ratchet`/`ratchet-abi` unit tests
(entry offsets, cell+24 address, adapter dispatch
through raw words, install/rebind clearing), plus
the standard gates below at each 9x checkpoint.


### 9b: frontend dispatch trampolines (implemented)

Batch 9 step (2). One call + one rdy trampoline per
callee action — `__cl_tramp_<Comp>_<action>` /
`__cl_rdytramp_<Comp>_<action>`, one
`model_tramp_<Comp>_<action>.o` object — rather than
per-(comp, action, index): the family index arrives at
runtime in the binding entry, so per-index objects
would only multiply code. The call trampoline unpacks
the caller argument (unit / single / canonical
ClTupleN declaration-order offsets, computed on demand
from the canonical layout computer) into the compiled
action's per-arg pointers (family index via a stack
slot); the rdy trampoline wraps the derived-rdy
function, mapping fault `c` to `-c` and the bool
out-param to 1/0. Synthetic `JobKind::Tramp` in both
emit paths, cached by comp/action/family/arg/ret keys;
failures land in `tramp_fallbacks` (sidecar
`tramp_compiled`/`tramp_fallback` per action), never
the action fallback set. The stub bind shim installs
the trampolines into the raw entry after the typed
bind (`__cl_install_raw`, descriptor word 0 until the
registrar batch); a caller bound from a retained
(rustc) wiring body keeps the typed adapter
trampolines, which dispatch identically. Dispatch
itself still goes through the typed caller shims
until the flip (9e), so Nova imports are unchanged
at 762 (runtime 758, alloc 1, host 3), 0 fallbacks;
defined wasm functions 3,270 -> 4,222 (+952 = 476
callees x call+rdy, 476/476 trampolines compiled,
0 tramp fallbacks).

Verification: fixture differential invoking the
trampolines directly through the raw ABI (multi-arg
canonical tuple offsets `(u64, u8, u32)`, family index
2, rdy free/full transitions, tick totals equal to
the typed path), plus the standard gates.

### 9c: table-driven registrar, dual-registered (implemented)

Batch 9 step (3). `RawCompDesc` (ratchet crate) is the
table form of derive registration: base+mangled name,
synth class, fields (class/vis/shape/length/canonical
offset+size/batch/paired state), once/commit actions
(kind, exec trampoline, encoded summary refs),
callee/latency methods (family/vis/latency, call+rdy
trampolines, summary + guard refs), caller fields
(offset/elems/stride 16), reset/auto-commit/clear
hook ops, probe names. Summary refs encode as
`kind:field[@elem]` / `kind:name` /
`helper_call:field[@elem]:path` /
`batch_check:field[@elem]:initial:segment_max` /
`call:field[@elem]:Form` (ghost updates omitted: no
typed-summary counterpart). Exec trampolines
(`__cl_exectramp_<Comp>_<action>(instance, desc) ->
i32`, synthetic `JobKind::ExecTramp`, dummy return
slot) give once/commit actions the uniform exec ABI
tick-over-tables needs; Nova 95/95 compiled, 0
fallbacks, defined 4,222 -> 4,317.

The stub generates one descriptor static per
component added or bound through a compiled shim
(from frontend registration metadata; the statics are
rustc-compiled stub data for now — the shape is what
frontend data emission will produce), the add_named
shim dual-registers it (`Sim::__cl_register_raw`
with comp id + instance pointer), and the bind shim
stamps the descriptor address into the binding
entry. `Sim::elaborate` differentially checks every
dual-registered descriptor against the typed
registrar before elaborating: name/synth, field
class/shape/length/batch/vis/paired, action/method
presence+kind/family/vis/latency, caller-field
element counts, probe names exact; summary refs as
subsets (typed summaries have helper charges merged
in; helper calls check against the charged
`helper_mut_fields`; full summary equality remains
the summary differential gate). Components added
only through retained typed bodies have no raw
record yet — coverage is exactly the compiled
add_named sites. Nova imports unchanged at 762,
0 fallbacks. `Sim` approx size in codegen bumped
920 -> 2048 (unit test pins `size_of::<Sim>()`).

### 9d: CompHandle 16/8 flip + arena instance storage (implemented)

Batch 9 step (4). `CompHandle<T>` is now 16/8
`{entry, epoch}`, the same handle shape as `Caller`;
the arena entry `CompEntry<T>` is `repr(C)` with a
raw prefix (instance +0, sim token +8, comp id +16,
descriptor cell +24, epoch +32) and the typed
`Rc<RefCell<T>>` tail. `Sim::add` builds the entry
after typed registration; the add_named shim stamps
the descriptor address into the entry. Compiled
clone copies 16 bytes and bumps the entry Rc at
handle+0 (was 24 bytes, bump at +16); compiled
borrow is `load(load(handle) + 16)` — entry value at
allocation+16 (RcInner counters, no RefCell
wrapper), instance pointer its first word —
replacing the alignment-dependent Rc<RefCell<T>>
offset computation. Canonical layout, codegen
approx size, and the ratchet-abi typed borrow flip
with it (layout differential checks typed ==
canonical at 16/8; abi borrow test fabricates the
new layout). Nova imports unchanged at 762,
0 fallbacks; handle-bearing layouts shrink by
8 bytes per handle.

### 9e: dispatch flip (implemented); bind/add_named blocker

Batch 9 step (5), dispatch half. Compiled
`Caller::call`/`rdy`/`try_call` dispatch inline
through the binding entry: null cell / bound == 0 /
missing trampoline faults 10, rdy trampoline
negative returns fault -code, not-ready call faults
11, call fault propagates. Hooks run from entry
words in typed nesting order (tap, trace, latency
pre; latency, trace, tap post); arg/ret pointers are
always valid (unit uses a dummy slot). Rdy is
evaluated once per call/try_call — the old shim
evaluated it twice on call (shim check + typed
`Caller::call` recheck); guards are pure, so once is
equivalent, and taps/trace now record exactly once
after the single rdy pass, as typed. Stub caller
dispatch shims are no longer generated;
`LatencyCaller` dispatch keeps its shims (resp state
is still typed; Nova has no latency callers).

Nova imports 762 -> 437 (runtime 758 -> 433):
call 129 + rdy 114 + try_call 82 shim imports gone.
Remaining runtime: bind 370, add_named 51,
declare_external 5, elaborate 1, trace_finish 1,
caller_unbound_into 1, sim_new_into 1,
sim_set_sched_seed 1, sim_tick_reset 1,
sim_tick_with_ctx 1; alloc 1 (format), host 3
(alloc/realloc/free); driver 0. Defined 4,317,
0 fallbacks, driver 3/4 with the pre-existing FST
leaf failure unchanged (175078/198044). The wasm
differential harness fabricates binding entries with
invented host trampolines (table-installed on the
wasm side) instead of caller shims; a regression
caller import fails loudly there.

Bind/add_named do not flip in this batch, precisely:
bind shims construct the `MethodRef`, register the
caller in BOUND_CALLERS for elaboration, and install
declared/contract checks plus typed trace
describe/sample closures per action — the descriptor
table (9c) carries summary refs but no trace
describe/sample trampolines, so a generic raw bind
cannot reproduce trace metadata or the declared/
contract elaboration checks yet. add_named shims run
derive registration closures; the 9c descriptor
validates against that registration but cannot yet
replace it (hook/probe/latency/trace closures and
interface records have no table form). Collapsing
either to one generic facade over stub-compiled
registration function pointers would drop the import
count without dropping rustc, so it is not done.

### 9f: tick-over-tables action exec (implemented slice); Sim emission blocker

Batch 9 step (6), verified slice. At elaborate,
after the 9c differential check, `Sim` replaces the
typed exec closure of every once/commit action that
has a frontend exec trampoline (descriptor table,
dual-registered components) with a call through the
table: `exec(instance, layouts)`, faults reported
through the descriptor's new `fault_panic` word
(stub `__cl_fault_panic`, so messages match the
typed path). Schedule, COMMIT phase, and parallel
batches consume the same closure slot, so ordering
is unchanged; the RefCell borrow check the typed
closure performed is skipped, as compiled dispatch
already skips it for callees. Nova: all 95
once/commit actions execute through exec
trampolines in tick; imports unchanged at 437,
0 fallbacks, driver 3/4 with the pre-existing FST
leaf failure unchanged. A ratchet unit test
(`tests/raw_exec.rs`) pins the substitution.

What does not flip, precisely: elaborate, tick
phases, and trace still run in the typed `Sim`
(imports elaborate 1, sim_tick_with_ctx 1,
sim_tick_reset 1, trace_finish 1, sim_new_into 1,
sim_set_sched_seed 1). Remaining typed closures in
tick: auto_commit/clear/reset hooks (descriptor
carries HookOps but no hook trampolines yet), probe
sample/apply/clear-force, latency advance, trace
field/interface sampling, external testbench
closures. Full Sim emission needs, in dependency
order: hook trampolines synthesized from HookOps;
probe/latency raw state + trampolines; trace
describe/sample trampolines + host FST I/O contract
(also the bind-flip prerequisite in 9e); a repr(C)
arena Sim layout compiled wiring can construct and
tick without the typed facade; elaborate input from
raw tables/bindings in compiled code (the pure elab
core already runs in the frontend); external closure
ABI; parallel tick semantics or an explicit
serial-only frontend tick. Bind (370) and add_named
(51) remain per 9e. Remaining Nova imports: runtime
433 (bind 370, add_named 51, declare_external 5,
elaborate/trace_finish/caller_unbound_into/
sim_new_into/sim_set_sched_seed/sim_tick_reset/
sim_tick_with_ctx 1 each), alloc 1 (format), host 3
(alloc/realloc/free), driver 0.

### 10a: hook trampolines from HookOps (implemented)

Batch 10 step (1). The frontend synthesizes each
component's reset/auto-commit/clear hooks from the
registration HookOps (the structured form the
registration differential renders against the derive
expansion) as synthetic actions
`__cl_<Comp>___cl_hook_<kind>`, wrapped by
`__cl_hooktramp_<Comp>_<kind>(instance, desc) -> i32`
(the exec-trampoline ABI); one object per component
(`model_hooks_<Comp>.o`, cache key over fields +
HookOps + defaults, codegen cache 59, stub signature
41). Hook-op lowering is inline against canonical
slot layout: `Pending::__cl_clear_consumed` /
`__cl_invalidate`, `Next::__cl_clear` /
`__cl_invalidate`, `Poison::__cl_clear`,
`PendingBatch::__cl_clear_consumed` (typed no-op) /
`__cl_invalidate` (len + written zeroed) join the
batch-5a slot methods. Array/vec shapes loop by
index (auto-commit stops at the shorter of the
paired lengths, mirroring the typed zip). The
descriptor gains `reset_fn` / `auto_commit_fn` /
`clear_fn` words beside the HookOp lists; at
elaborate, `Sim` replaces the typed hook closures
with the trampolines (`__cl_raw_hook_count`), so
COMMIT auto-commit/clear and reset-tick phases run
the table entries in the same slots/order. A
synthesis failure is an honest fallback (descriptor
words null, typed closures serve), counted in the
sidecar `hook_compiled` / `hook_fallbacks`.

Nova: 52/52 components' hooks compiled, 0 hook
fallbacks, imports unchanged at 437 (runtime 433,
alloc 1, host 3), 0 fallbacks, wasm defined
4,317 -> 4,629 (+312 = 52 x 6 hook functions),
27,464,244-byte module. Driver differential vs
plain-rustc Nova (exit-42, branch+mem, sum loop,
FST): byte-identical rc/halted/exit/committed/pc/
registers; FST trace_finish leaf failure unchanged
in kind (sampled 175,253 leaves for 198,044 signals
on this driver; plain rustc passes). Gates green:
bench `--verify`, oracle + `--split`,
wasm-differential 9/9, layout, summary,
registration, schedule differentials;
`crates/ratchet/tests/raw_hooks.rs` pins the
substitution. Remaining typed tick closures:
probe sample/apply/clear-force, latency advance,
trace field/interface sampling, external
testbench closures (Nova has 0 probes / 0 latency
units; stdlib has 2 latency units).

### 10b: probe/latency raw state + trampolines (implemented)

Batch 10 step (2). Raw state first: probe cells are
`ProbeCell<T>` (repr(C) payload + valid byte at
`size_of::<T>()`, replacing `Cell<Option<T>>` whose
layout was unspecified; the `Probe<T>` field stays
two Rc pointers, sampled +0 / forced +8, data at
allocation +16), and latency queue state is a raw
ring (`LatencyState` repr(C): info/head/len/cap/
entries at 0/8/16/24/32, `LatencyEntry<R>` countdown
u32 + payload, replacing the VecDeque; typed
accept/resp/advance/clear are the same operations
over the ring, clear/drop still drop live payloads
on the typed path). Derive registration passes the
raw `LatencyState` pointer to the registrar
(`latency_raw`).

Frontend synthesis rides the 10a hooks object
(all-or-nothing per component; codegen cache 60,
stub signature 42): per probe,
`__cl_probetramp_<Comp>_<probe>_sample/_apply/
_clear_force` synthesized from the registration
record (sample stores the expression / rw target
read into the raw cell, apply writes a held force
per target kind, clear_force drops it), with inline
`Probe::__cl_store/__cl_store_opt/forced/sample/
__cl_clear_forced` and `Pending::__cl_force_set`
lowering; per latency method,
`__cl_latencytramp_<Comp>_<method>_advance/_clear`
CLIF over the ring with the canonical entry stride
baked in (clear zeroes head/len; payloads are CL
Copy values). The descriptor carries
`RawProbeDesc` tables (name/layer/rw/apply_at_end +
trampolines, replacing the name list) and
`advance_fn`/`clear_fn` method words; at elaborate
`Sim` replaces the typed probe/latency closures
(`__cl_raw_probe_count` / `__cl_raw_latency_count`),
phase points and layer gating unchanged.
`LatencyCaller` dispatch (rdy/call/resp) still goes
through the typed bind_latency state — the ring is
shared, so dispatch and trampolines agree; the
dispatch flip is with bind/add_named.

Nova has 0 probes / 0 latency units: imports
unchanged at 437, 0 fallbacks, wasm defined 4,629,
driver differential unchanged (3/4, FST leaf
failure identical: 175,253/198,044). Stdlib: 17/17
hook objects compiled incl. `FpuLatencyCL`
div/sqrt advance/clear trampolines, 0 fallbacks.
Gates green: bench `--verify`, oracle + `--split`,
wasm-differential 9/9, layout, summary,
registration (visitor accepts `latency_raw`),
schedule differentials; ratchet probe (17) +
latency (7) tests and
`crates/ratchet/tests/raw_probe_latency.rs` pin the
substitution. Remaining typed tick closures: trace
field/interface sampling, external testbench
closures.

### 10c: trace describe/sample tables + host FST I/O contract (implemented)

Batch 10 step (3). First the pre-existing Nova FST
leaf failure, root-caused: the stub canonicalizes
field types to `ClOpt`/`ClTupleN`, but trace dispatch
had no impls for the canonical types, while derive
describe tokens name the written `Option<T>`/tuple —
describe flattened, sample fell back to one opaque
leaf per canonical value (sampled 175,253 leaves for
198,044 described signals; plain rustc 202,654).
`&ClOpt<T>` / `&ClTuple1..8` dispatch impls in
`trace.rs` close it: driver FST is now byte-identical
to plain rustc except the 5 header timestamp bytes
(202,654 signals, 9,005,240 bytes).

Trace tables proper: the frontend generates, per
component, `RawTraceField` sections (1,230 sections /
47,774 leaf rows over Nova's 51 descriptors, all
non-empty) and per method arg/ret/resp
`RawTraceLeaf` tables (463 methods; empty only where
the side is unit/no-arg or a type is uncovered),
from model types + canonical layouts +
`#[derive(ClTrace)]` presence (new model flag).
A leaf is path template (`{0}` repeat placeholders),
width, kind, enum names, offset/byte_len, sample
mode (LE int, BE opaque image, enum tag via
discriminant->index map, flag byte, x, conditional)
and presence conditions (slot valid byte, option/
enum tag, batch written count). Sections repeat
over fixed arrays (multi-dim), vecs (count frozen
at trace start; shrink x-fills, growth ignored —
the typed closures changed leaf count instead), and
pending-batch entries. Generation mirrors derive
describe exactly, including the enum tag leaf at the
enum's own path, family methods excluding the index
argument, arrays of batches, and tuple flattening
only at arity 2..=4 (describe is the contract).
Non-migrated layouts and uncovered types yield an
empty table (typed closures serve).

At elaborate, `Sim` differentially checks every
field section and bound method arg/ret/resp table
against the typed describe (path/width/kind/enum
names; mismatch is an elaboration error), then
`trace_layout` describes and samples fields from
the tables and the raw trace hook captures arg/ret
leaves from the tables (`__cl_raw_trace_count`).
Resp describe comes from the table; resp sample
still reads through the typed latency state (flip
with bind_latency dispatch). Host FST I/O contract:
describe = table expansion with vec counts frozen
at trace start, sample = leaf interpretation over
instance/arg/ret bytes, values ASCII bits MSB
first — a JS/C host driver interprets the same
tables against arena memory; FST container writing
stays host-side (`trace_finish` import remains).

Nova: imports unchanged at 437 (runtime 433, alloc
1, host 3), 0 fallbacks, wasm defined 4,629 /
27,464,244 bytes (tables are stub data; wasm emit
~11.3 s), stdlib wasm 1 import / 0 fallbacks.
Driver differential 4/4 byte-identical including
FST (4 timestamp bytes differ). Gates green: bench
`--verify`, oracle + `--split` (13 states each),
wasm-differential 9/9, layout, summary (430+646),
registration (95/61 comps), schedule 12/12;
`crates/ratchet/tests/raw_trace.rs` pins the
differential, frozen-vec sampling, and mismatch
error. Caveat: an elaborate-time differential
mismatch currently surfaces as a segfault in the
Nova TB shim path (elaborate error not propagated
there), not a clean error — the eprintln in
`defs_eq` names the leaf before returning.

### 10d: arena Sim layout + descriptor-only registration/bind (implemented, runtime half)

Batch 10 steps (4)+(5), runtime half. `RawSimHeader`
/ `RawArenaComp` (repr(C), all-u64 words) define the
arena layout a host driver constructs and ticks:
component rows (instance/descriptor/layouts/name),
serial schedule as action indices into the
concatenated descriptor action tables, cycle, seed.
Elaborate runs in the frontend over the same tables
(pure elab core); the host executes phases.

`Sim::__cl_add_raw_named(name, instance, layouts,
desc)` registers a component purely from its
descriptor — fields, actions (exec trampolines +
summaries decoded from the 9c refs), methods, caller
fields (cells read from instance handle words, entry
type-erased to `((), ())`; raw prefix + target layout
is A/R-independent), hook trampolines, trace fields
from leaf sections — with no derive registration
closure. `Sim::__cl_bind_raw(caller, comp, method,
index, arg_size, ret_size)` is the table form of
typed `bind`: target/trampolines/descriptor/sizes
into the binding entry, trace metadata from the leaf
tables, cell registered for elaboration checks.
Unsupported content is a named error, never partial:
probes (no type/cell table), latency methods (no
state-offset table), unresolved `helper_call`
summary refs (frontend must charge helper ops into
descriptor refs — the wiring-flip prerequisite),
missing trampolines, declared/contract binds (no
table form yet), interface contracts (descriptor
carries none).

`crates/ratchet/tests/raw_register.rs` pins it end
to end: two components registered descriptor-only,
bound raw, elaborated, ticked (COMMIT consumes the
previous cycle's pending; val 41 -> 82, count 1 -> 2),
FST trace finishes; helper-ref rejection pinned.
Full `cargo test -p ratchet` green; Nova driver
differential 4/4 byte-identical incl. FST (5
timestamp bytes). Imports unchanged at 437 — the
frontend wiring flip to two generic host imports
(`add_named`/`bind` over descriptor tables) is the
next batch, gated on helper charging in descriptor
summary refs plus declared/contract/interface table
forms. Remaining rustc share: bind 370 + add_named
51 shims, declare_external 5, elaborate/trace_finish/
sim facade 6, format shim 1; typed Sim tick/elaborate
still executes the phases the arena header describes.

### 10e: helper charging in descriptor summary refs (implemented)

Batch 10 step (5) prerequisite. Descriptor action/
method/guard summary refs now carry checked-helper
ops charged in at emit time (the same
`resolve_helper_ops` + `DerivedSummary::charge_helper`
the frontend schedule elaboration uses; stub
signature 47), instead of unresolved `helper_call:`
refs. Nova descriptor: 0 `helper_call` refs remain,
so `__cl_add_raw_named` can decode every summary
without helper resolution. Unresolvable helpers fall
back to uncharged refs (raw registration errors by
name; the dual-registration differential still
passes). Driver differential 4/4 byte-identical;
imports unchanged at 437, 0 fallbacks, wasm defined
4,629 / 27,464,244 bytes; summary/registration/
schedule differentials green.

### 10f prep: descriptor instance size (implemented); wiring flip blocker

`RawCompDesc.instance_size` (canonical instance
bytes) + `Sim::__cl_id` land as flip prep: generic
`__cl_host_add_named` copies the constructed value
into arena storage of that size and stamps the arena
entry (instance/sim/id/descriptor/epoch).

The wiring flip itself does not land in this batch,
precisely: codegen must emit the two generic host
imports (add_named by mangled-name string, bind by
method-name string + family index + canonical
arg/ret sizes) gated on descriptor completeness
(registration metadata, no probes, no latency
actions, migrated instance layout), the stub must
emit the descriptor table + generic shims and drop
per-component/per-bind shims only where the gate
holds, and the wasm side needs descriptor tables in
module data/sidecar for a host to resolve names —
none of which is verified yet. Handle-entry
allocation (Rc-count words, dummy typed tail) and
compiled CompHandle clone/drop interaction are the
sharp edges to pin with the driver differential.
Until then imports stay 437 and bind/add_named shims
remain the wiring path; everything they need
(hooks, probe/latency, trace tables, charged
summaries, raw registration/bind runtime, arena
layout) is in place and differentially verified.

### 11a: wiring flip — generic host add_named/bind/declare_external (implemented)

Batch 11 step (1). Codegen emits two generic host
imports gated on descriptor completeness predictors
(registration metadata, no probes, no latency
actions, no interface contracts, migrated instance
layout, caller-field offsets known):
`__cl_host_add_named(sim, name, comp, out,
mangled_ptr, mangled_len)` and
`__cl_host_bind(caller, handle, comp_ptr/len,
method_ptr/len, index, arg_size, ret_size,
caller_key_ptr/len)` (family index const or single
dyn; canonical arg/ret sizes). `declare_external`
flips to `__cl_host_declare_external(sim, caller)`.
Per-component/per-bind shims remain only where the
gate fails (probes/latency/interfaces/uncovered
layout, multi-dyn family index).

The stub emits the descriptor table
(`__CL_DESC_TABLE`: mangled name ->
`&'static RawCompDesc` for complete descriptors)
plus the generic shims. Completeness the stub
checks exactly: hook/exec/dispatch trampolines
compiled, trace sections covered, summary refs
charged (no `helper_call`), instance size and
caller offsets known. Complete components register
descriptor-only (`Sim::__cl_add_raw_handle`: copy
the constructed canonical bytes into arena storage,
`__cl_add_raw_named`, write the handle) and bind
through `__cl_bind_raw_entry` (identity from the
handle arena entry words; trace rdy sampling backed
by the rdy trampoline, as typed bind's guard
closure served it). An incomplete descriptor keeps
a typed arm inside the generic shim, so synthesis
fallbacks stay honest without per-bind imports.
The wasm sidecar gains `runtime.descriptors`
(mangled, instance size, method/action trampoline
symbols) + `runtime.wiring_summary` for host
name resolution.

Sharp edge pinned: the arena instance sits behind
a fake `Rc<RefCell<T>>` header (counters + borrow
flag) with a pinned strong count, and the entry's
typed tail points at it — typed
`CompHandle<T>::borrow` returns the arena instance
and typed drop decrements the pinned count instead
of dropping a phantom `T` (a dummy
`Rc<RefCell<()>>` tail segfaulted Nova TB drop).

Nova: imports 437 -> 14 (51 generic add_named,
370 generic binds, 0 per-bind/per-component shims,
declare_external 5 -> 1 generic; remaining:
elaborate 1, trace_finish 1, sim_new/seed/
tick_reset/tick_with_ctx/caller_unbound 5,
format 1, host alloc/realloc/free 3), 0 fallbacks,
wasm defined 4,629 / 27,503,938 bytes, emit ~14 s
release. Driver differential 4/4 byte-identical
including FST (5 timestamp bytes). Gates green:
bench `--verify`, oracle + `--split` (13 states
each), wasm-differential 9/9, layout, summary
(430+646), registration (95/61 comps), schedule
12/12, full `cargo test -p ratchet`;
`crates/ratchet/tests/raw_register.rs` pins generic
handle/bind/declare + typed borrow/drop. Codegen
cache 61, stub signature 48. Remaining rustc:
typed Sim elaborate/tick/trace behind the 14
imports; format shim.

### 11b: generic host elaborate/trace_finish (implemented)

`Sim::elaborate` / `trace_finish` flip from
per-result-type shims to fixed-shape generic host
imports `__cl_host_elaborate(sim, out)` /
`__cl_host_trace_finish(sim, out)` (canonical
`ClRes<(), String>` / `ClRes<(), io::Error>` out).
The external closure ABI is the existing
`ratchet_sim_tick_with_ctx(sim, ctx, fn)`: compiled
tick closures already cross as ctx + function
pointer, no per-closure shim. Nova imports stay 14
(host 7: alloc/realloc/free, add_named, bind is
runtime-classed, declare_external, elaborate,
trace_finish; runtime 6: bind, caller_unbound,
sim_new, set_sched_seed, tick_reset,
tick_with_ctx; alloc 1: format), 0 fallbacks,
wasm 27,503,852 bytes / 4,629 defined, driver
4/4 byte-identical incl. FST (timestamp bytes).
Codegen cache 62, stub signature 49.

### 11c: LatencyCaller raw registration/bind/dispatch + host tick (implemented)

Latency components join the wiring flip. Codegen
synthesizes accept/rdy trampolines beside the batch
10b advance/clear pair: rdy reads the raw ring
(`len < capacity`, pipelined `cycles + 1`, multicycle
1), accept evaluates the compute body at the accept
cycle and enqueues `{countdown = cycles, resp}` at
the descriptor geometry (`resp_size`/`resp_align`/
`entry_stride`/`payload_off` on `RawMethodDesc`).
The descriptor `call`/`rdy` slots point at
accept/rdy when hooks compiled and the resp layout
is canonical; that is the completeness condition
that replaces the 11a latency exclusion in both the
codegen gate and the stub descriptor table.

Raw registration allocates the leaked ring state
(header `info/head/len/cap/entries` + entries),
records `LatencyInfo` on the method, pushes the
advance/clear `LatencyRecord`, and — the sharp edge
this batch pinned — adds the synthetic
`__latency_<method>` queue-state field exactly as
typed `Registrar::latency_raw` does; without it
elaborate rejects the method summary
(`access to unknown field __latency_<method>`),
which compiled `expect` on the elaborate result
surfaced only as a later drop crash in the first
latency TB model. `bind_latency` flips to generic
`__cl_host_bind_latency` (same argument shape as
`__cl_host_bind`); complete components bind through
`__cl_bind_latency_raw_entry`, which raw-binds,
installs the ring pointer as entry `latency_ctx`
(pre/post stay null hook words), and installs resp
trace metadata over the ring + resp leaf table.
Incomplete descriptors keep a typed `bind_latency`
arm (no trampoline install: accept reads
`latency_ctx`, which the typed path does not set).
Compiled `LatencyCaller` dispatch is inline:
rdy/call through the entry trampolines,
resp_valid/resp over the raw ring when
`latency_ctx != 0`, falling back to the per-type
resp shims only for typed-bound callers. Typed
`LatencyCaller::resp()` on a raw-bound caller
remains unsupported (its resp-state cell stays
uninstalled); compiled dispatch is the path.
`Sim::tick` also flips to generic `__cl_host_tick`
(plain tick, no closure; `tick_with` keeps the
ctx ABI), so TB models without an external
interface compile without a dummy closure.

Verification: compiled latency TB model
(pipelined div 3 + multicycle inc 2, generic
add_named/bind_latency/elaborate/tick) returns 42
and drops cleanly;
`crates/ratchet/tests/raw_register.rs` pins raw
latency registration/bind/tick timing (accept t,
resp at t+2, committed t+3) beside the generic
handle/bind/declare tests. Nova unchanged (0
latency units): imports stay 14 (host 7, runtime 6,
alloc 1), 51 generic add_named, 370 generic binds,
0 per-bind shims, 0 fallbacks, wasm 27,503,852
bytes / 4,629 defined, wasm emit 10.4 s release,
native emit-tree-tb 31.1 s release; driver
differential 4/4 byte-identical, FST identical
except 4 timestamp bytes (9,005,240 bytes).
Stdlib tree wasm: 1 import
(`ratchet_caller_unbound_into`), 0 fallbacks,
1,074 defined, accept/rdy/advance/clear
trampolines defined for `FpuLatencyCL` div/sqrt.
Gates green: bench `--verify`, oracle + `--split`
(13 states each), wasm-differential 9/9, layout
(39,564 canonical == rustc fields, 0 diverge),
summary (430+646, 0 mismatches), registration
(95/61 comps, 2 latencies, 0 mismatches), schedule
12/12, full `cargo test -p ratchet`. Codegen cache
64, stub signature 51. Remaining rustc: typed Sim
elaborate/tick/trace behind the generic host
imports, stub descriptor statics + generic shims,
typed fallback arms for probes/interfaces/
uncovered layouts, format shim. Elaborate-from-
raw-tables in compiled code, Sim tick phase
emission, JS/C host drivers, and stub deletion
remain unimplemented (see final batch report for
precise blockers).

### 12a: full descriptor tables in the wasm sidecar (implemented)

Batch 12 step (1) prerequisite: `runtime.descriptors`
now carries the JSON form of the stub's
`__CL_RAW_DESC_<Comp>` statics for every component
wired through the generic host imports — fields
(class/vis/shape/shape_len/offset/size/batch/
paired_state/ty_key), once/commit actions and
callee/latency methods with charged summary refs
(the batch 10e encoding, helper calls folded in),
caller fields (offset/elems/stride), reset/
auto-commit/clear hook ops + trampoline symbols,
probes (layer/rw/apply_at_end + sample/apply/
clear-force symbols), trace leaf sections
(repeat count `null` = vec dimension), latency
geometry (resp size/align, entry stride, payload
offset) and arg/ret/resp trace leaves, plus a
`complete` flag mirroring the stub descriptor-table
gate. `runtime.format_shims` exports each
`__cl_format_*` definition (format string + arg type
keys) and `runtime.plain_methods` the plain-method
signatures (comp/name/self_kind/args/ret/symbol), so
a JS/C host driver registers, binds, elaborates,
ticks, formats and calls TB entry methods from the
sidecar alone, with no rustc type knowledge.

Nova `2a6896b`: imports stay 14, 0 fallbacks, wasm
27,503,852 bytes / 4,629 defined (unchanged);
descriptors 51/51 complete, 1,343 fields, 93
actions, 463 methods, 317 caller fields, 3,317
summary refs (0 `helper_call`), 1,230 trace
sections / 30,763 field leaves, 17,011 method
leaves; sidecar 26,837,575 bytes (1,765,464 gzip
-9). The one format shim is
`trace_finish failed: {:?}` over `io::Error`.

### 12b: JS host driver — elaborate/tick from raw tables (implemented)

`frontend/host/` is a JS host that runs frontend-emitted
wasm with no rustc in the loop, implementing all 14 Nova
imports (allocator, format shim, registration/bind,
declare_external, elaborate, tick/tick_reset/tick_with,
trace_finish, Sim/caller construction):

- `elab.mjs`: line-for-line port of the elab core
  (`crates/ratchet-derive/src/elab.rs`) over descriptor
  tables + live binding entries: registration identity,
  synth closure, declared/derived/contract checks,
  commit discipline, schedule graph, cycle detection,
  observable-pair ambiguity, deterministic + seeded
  topological order, parallel plan (computed, not
  executed). Error strings verbatim. HashMap iteration
  order in the Rust core becomes JS insertion order;
  this affects only which error fires first.
- `ratchet-host.mjs`: `RatchetHost` — bump+free-list
  allocator over exported memory (shadow stack relocated
  to a 64 MiB region via `__cl_sp`), layout table built
  from sidecar canonical values + host-computed canonical
  layouts for uncovered types (`Sim` 64/8 with in-band
  id+magic, `io::Error` 32/8; unspecialized generics stay
  unknown/0), descriptor-only registration (instance copy
  into arena, latency ring state, CompHandle entry raw
  words), raw binding entries (call/rdy = internal
  function indices: imports + sidecar `defined` order,
  *not* the i32 export wrappers), bound-caller check,
  serial tick phases over trampolines exactly as typed
  `tick_inner` (commit/auto-commit/clear, probe forces,
  once schedule with external closure at first external
  node, latency advance, probe sample, trace sample;
  parallel plan documented serial-only), tick_reset,
  probe layers, and a Rust `format!` subset for the
  remaining format shims. Incomplete descriptors are
  rejected by name, except probes-only incompleteness
  (host supports probe trampolines; the stub gate does
  not). Declared/contract bind info is not in the bind
  import, so such models cannot elaborate host-side yet
  (Nova has none).
- `nova-run.mjs`: Nova TB driver mirroring `nova_run`
  standalone mode (config default + overrides, ELF load,
  run_until_halt, cycles/insts/pc/regs).
- `fst.mjs`: descriptor trace-leaf interpretation
  (`raw_leaf_sample` semantics); the FST writer itself
  is batch 12c and currently throws a named error.

Wasm translator fix required to execute Nova build
wiring: frame size is now the full sized-stack-slot
size, not the used `stack_addr` extent + 256. A large
struct/array local accessed through its base
`stack_addr` extends past base+256, so the old frame let
a callee spill into the caller's low locals (bridge/gsh
names and early CompHandles corrupted). Known remaining
translator issue (fixed in batch 13a below): forced
local reuse (`RATCHET_WASM_LOCAL_REUSE=1`) failed the
wasm differential `arith` case (8/9 pass).

Verified 2026-12-29: Nova emit 27,522,910 B wasm,
4,629 defined, 14 imports, 0 fallbacks, 51/51 complete
descriptors. JS host vs rustc `nova_run` (debug
baseline) on 8 riscv-tests ELFs (rv64ui-p-add/addi/sub/
lw/sw/beq/jal/sll): exit code, cycles, and committed
insts identical on all 8 (e.g. add: exit 1, 1,243
cycles, 470 insts). Host timing under Node liftoff
(`--no-wasm-tier-up --no-wasm-dynamic-tiering`;
dynamic tiering OOMs this VM compiling 4,629
functions): instantiate ~0.17 s, TB build ~1.5 s, run
~5–14 s per ELF (~5–11 ms/cycle, liftoff-bound).
Remaining rustc: FST trace writing (12c), native C/ld
host, stub descriptor statics + generic shims for the
rustc-linked path, typed fallback arms for
interfaces/declared binds/uncovered layouts.

### 12c: FST trace in the JS host (implemented)

- Frontend always emits `__cl_trace_pre` /
  `__cl_trace_post` synthetic functions (pure-function
  machinery, native objects and wasm alike): dispatch
  hook ABI `pre(ctx, entry, arg) -> state`,
  `post(ctx, entry, state, ret)`. Capture ctx is
  host-owned u64 words `{gate, fired, arg_buf, ret_buf}`;
  pre copies `arg_size` (entry+72) bytes and sets fired
  when gate is on, post copies `ret_size` (entry+80).
  This is the wasm-side capture the typed
  `install_trace` wrapper performs; JS cannot install
  callbacks into `__cl_table`.
- Host `startTrace` builds the typed trace layout from
  descriptors (field sections with vec counts frozen at
  trace start, vec-shrink/batch presence x-fill;
  interfaces = distinct bound targets sorted by
  (comp, method, index), scope = target path +
  `method[index]`, rdy/call/arg/ret/resp_valid/resp
  leaves), installs hooks on every cell bound to each
  target, and mirrors the capture gate at tick/reset
  start and on `traceEnable`/`traceSetRanges` changes.
  Arg/ret leaves retain last captured values (x until
  first capture); rdy guard faults dump x.
- `fst.mjs` `FstWriter` is a faithful port of
  fst-writer 0.3.2 as driven by
  `trace_fst_filtered_inner`/`trace_sample`: header,
  scope-sorted hierarchy (LZ4 via a port of lz4_flex
  0.13.2 block compression), geometry, SignalBuffer
  frame/dedup semantics, per-signal LZ4 value-change
  sections, flush after 1024 samples or >8 MiB
  buffered, header counts/end-time patched at finish.

Verified 2026-12-29 on Nova rv64ui-p-jal (599 cycles,
202,654 signals, 32,168 scopes): host FST 9,282,528 B
vs rustc `nova_run --fst` 9,282,534 B; byte-identical
except the header date string and the zlib time-table
encoding (Node zlib level 3, 17 B, vs miniz_oxide
level 3, 23 B; decompressed tables identical, section
length differs accordingly). Header/hierarchy/geometry
and all per-signal value-change data are byte-identical.
Host run with trace ~69 s under Node liftoff (sampling
202k leaves/cycle in JS dominates; typed release
baseline 33 s). Remaining rustc: native C/ld host,
stub statics/shims for the rustc-linked path,
interface/declared-bind descriptor forms.

### 13a: wasm local-reuse allocator fix (implemented)

Root cause of the batch 12b forced-reuse `arith`
failure: a definition with no uses has live interval
`[p, p]`, so linear scan expired it at its own start
point and assigned its local to a sibling definition
at the same point. Unused definitions are still
written — block-param parallel copy writes params in
order, multi-result stores write every result — so
in `__cl_u128_div` two unused exit-block params
shared the used result param's local and clobbered
it after it was written. Fix: every interval is
extended to at least `[p, p+1]`, so a definition
never shares with a same-point sibling or a value
live through that point; reuse of a dying argument's
local by an instruction result and of a branch
argument's local by a block param (staged parallel
copy) remain allowed. `RATCHET_WASM_LOCAL_REUSE`
now also accepts a name substring to force reuse for
matching functions only, and
`RATCHET_WASM_REUSE_VERIFY=1` runs a brute-force
interference check (live pairs, result vs live-after,
param vs live-in/param) over the assignment.

Verified 2026-12-29: forced reuse
(`RATCHET_WASM_LOCAL_REUSE=1`) wasm differential
9/9 pass (was 8/9; `arith` image diff 29 B -> 0),
no interference conflicts on `arith`.

### 13b: native C/ld host (implemented)

Native twin of the 12b/12c JS host. With
`RATCHET_FRONTEND_C_HOST=1` (or
`RATCHET_FRONTEND_NO_STUB=1`) native emit also writes
`descriptors.c` next to the model objects
(`chost.rs`): the layout word table finalized in the
frontend, descriptor tables (fields, caller fields,
methods, actions, probes, trace sections, contracts
when present) as C data with direct trampoline/method
function pointers, format-shim definitions forwarding
to the host formatter, plain-method table, type-layout
table (key -> size/align/field offsets, for drivers),
and the fault table. Summary refs are decoded at emit
time into structured `ClSummaryRef` arrays. The host
proper is plain C in `frontend/host/`
(`ratchet-host.h/.c`, `elab.h/.c`, `fst.h/.c`):
zeroing allocator with live-pointer set, add_named /
bind / bind_latency / bind_declared / bind_contract /
declare_external, elaborate (full elab.mjs port),
tick / tick_reset / tick_with_ctx, probe forces and
sampling, latency advance/clear, Rust `format!`
subset, and FST trace with native capture hooks
(same ctx ABI as the compiled wasm hooks; installed
in binding entries, gate refreshed per tick). Plain
methods keep the always-present self slot (NULL for
associated functions), matching codegen and the JS
host. `frontend/host/nova-run.c` mirrors
`nova-run.mjs`. Link is `cc`/`ld` only plus `-lz -lm`;
no rustc, no stub crate in the loop. The sidecar
plain-method list now excludes generic-base and
fallback methods (not compiled objects; mirrors
`method_decl_items`) — previously it named 133
symbols no object defines, invisible to the JS host
which only calls named TB methods.

Verified 2026-12-29 on Nova `2a6896b`: emit 33 s,
3,890 objects, 4,626 defined symbols, exactly the
14 host imports undefined, `descriptors.c` 8.3 MB;
cc link 9.4 s, binary 26 MB. riscv-tests
rv64ui-p-{add,addi,sub,lw,sw,beq,jal,sll} 8/8 PASS
with exit/cycles/insts matching the rustc/JS
baseline (add 1243 cycles/470 insts, jal 599/94),
registers dumped. FST on jal: 9,282,528 B, exactly
the JS host size (typed baseline 9,282,534 B;
difference is header date + zlib time-table
encoding, as in 12c); trace run 20.7 s vs ~69 s JS.
Remaining rustc at 13b: stub crate still emitted by
default, interface/declared-bind lowering, probes
in the stub descriptor gate — addressed in 13d/13e.

### 13d: interfaces/declared binds + probes gate (implemented)

`bind_declared` and `bind_contract` lower to generic
host imports `__cl_host_bind_declared` /
`__cl_host_bind_contract`, same argument shape as
`__cl_host_bind` with the declared/contract info
encoded in the key-string slot (declared:
`set=a,b;consume=c;payload=d;reads=e`, statically
parsed from the `DeclaredSummary` builder chain;
contract: `Interface|method|k=v,k=v`, the unique
interface contract matching the bound method —
ambiguous/absent is an honest fallback). All three
hosts record it: C and JS hosts parse into the bind
record and pass it to elaboration (caller fields and
externals; JS previously passed nulls), the stub
shim records it on the caller cell via
`__cl_set_caller_declared` / `__cl_set_caller_contract`
(method-name check at bind time; summary-bound check
at elaboration, as typed elaboration re-checks).
Descriptor JSON now carries per-component
`contracts` (implements side), consumed by
`descriptors.c` and the JS host (previously
componentsByName only). Probes/contracts are no
longer wiring/completeness exclusions:
`host_wiring_comp` and descriptor `complete` accept
them (probe trampolines + contract tables are host
content); the stub raw-registration gate still
excludes probes (typed arms serve there, raw
registration has no probe table form).
`ContractCaller<M>` dispatch resolves to
`Caller<Arg, Ret>` from the interface trait, its
canonical layout is 16/8, and `cl_new` constructs
probe cells (`Probe::__cl_new` lowering: two zeroed
Rc cells via the host allocator).

Verified 2026-12-29: fixture model (interface +
implements + probe + bind_contract + bind_declared,
NO_STUB native + C host) elaborates, ticks, total
42 as typed; declared-not-superset and
contract-bound-exceeded variants are rejected at
elaborate. Schedule differential 12/12 (contract +
declared cases), registration differential 0
mismatches (8 contracts), summary differential 0
mismatches.

### 13e: stub optional — NO_STUB emit (implemented)

`RATCHET_FRONTEND_NO_STUB=1` native emit produces
objects + `descriptors.c` + `objects.rsp` only: no
stub render, no Cargo.toml/build.rs/tests, no
src/tests dirs. The manifest records the C-host
generated set and the frontend version stamp
includes the C_HOST/NO_STUB mode, so manifest
fast-path and mode switches in one out dir stay
exact. Default emit is unchanged (stub crate for
the rustc-linked path).

Verified 2026-12-29 on Nova `2a6896b`: NO_STUB emit
22 s (vs 33 s with stub), 3,890 objects +
descriptors.c only; cc/ld link with the C host,
riscv-tests add/jal PASS with baseline
cycles/insts (full 8/8 + FST in 13b). Remaining
rustc share: the default stub path itself (typed
fallback arms for incomplete descriptors, per-bind
shims when the generic gate fails), and models
whose plain methods fall back. Complete models
need no rustc at build or run time.


### 13f: host env::var + Result/Option combinators + integer parse (implemented)

Nova `56d27ed` `CacheHierConfig::env_latency`
(`std::env::var(var).ok().and_then(|s|
s.parse::<usize>().ok()).unwrap_or(default).max(1)`) was
the last TB/wasm fallback. Three general lowerings, no
pattern match:

- `std::env::var(key)` → host import
  `__cl_host_env_var(name_ptr, name_len, out_string) ->
  status` (0 Ok + canonical String header, 1 NotPresent,
  2 NotUnicode), provided by the stub shim, the C host
  (`getenv` + UTF-8 validation; `=`/NUL in the key is a
  host fatal, mirroring std's panic), and the JS host
  (`opts.env` override, else `process.env`; absent
  `process.env` reports every var NotPresent, and
  NotUnicode cannot arise from decoded JS strings). The
  `VarError` payload is the canonical discriminant word
  only; the NotUnicode `OsString` contents are dropped
  on every host.
- `Result::ok/err/is_ok/is_err/unwrap/unwrap_err/
  unwrap_or` and `Option::and_then` (closure applied to
  the payload, `None` propagates).
- `str::parse::<int>()` inline: core `FromStr`
  semantics (optional `+`, `-` signed only, digits only,
  overflow/underflow is an error), u128 accumulator with
  precomputed limit/10 + limit%10 checks, all widths
  incl. i128/u128. `ParseIntError` payload is the
  canonical kind word (Empty/InvalidDigit/PosOverflow/
  NegOverflow).

Fixture `fixtures/env_latency.rs` (bench `--verify`:
method objects exist; stub test drives set/unset/
invalid env values and parse edge cases incl.
i64::MIN/MAX and overflow) plus an `env` case in the
wasm differential. Nova `56d27ed`: core 1,992 objects,
TB 2,096 objects, wasm 2,181 defined — **0 fallbacks on
all three**; wasm imports are exactly
`__cl_host_env_var` + `ratchet_caller_unbound_into`.
NO_STUB objects link against the C host (cc/ld, no
rustc); the fixture wasm under the JS host returns the
env-driven latencies for absent/set/invalid values.
Cache version bumped (65): the new lowerings change
compilation of previously-fallback bodies under the
same cache keys.


### 13g: seeded generic TB entry methods + host trace-range/taps (implemented)

Nova `56d27ed` TBs are generic-with-defaults structs
(`O3CoreBareMetalTb<false, 2, CPRED_GSHARE, CPRED_GSHARE>`,
`O3CoreCachehierTb<..>`): at 13f no concrete use named
those instantiations, so the TB entry methods were not
compiled at all and the C/JS host drivers had nothing to
call (the 13f "0 fallbacks" count excluded them). Now,
for the no-rustc hosts only (`RATCHET_FRONTEND_NO_STUB` /
`RATCHET_FRONTEND_C_HOST` native, wasm always):

- Instantiation collection and generic-struct
  specialization seed the default instantiation of
  generic `tb`-module structs, and codegen seeds their
  entry methods as plaincall instances, listed in the
  sidecar/descriptor plain-method table by comp/name
  (the JS driver resolves symbols from that table).
  The rustc stub path does not seed (typed methods serve
  it; seeding creates a split-crate dependency cycle),
  and core emit does not seed (it would pull the whole
  cache hierarchy into the model).
- Host trace-range ops (`Sim::trace_range{,_clear}`,
  `trace_ranges_from_spec`, `trace_range_from_env`) and
  monitor taps (`Sim::tap`, `TapReceiver::drain/len`)
  lower to `__cl_host_*` imports provided by the stub
  shim, the C host, and the JS host, with compiled
  `__cl_tap_pre/post` queue hooks. `Sim`/`TapReceiver`
  get canonical 64-byte host-blob layouts and a
  synthetic `TapEvent<A, R>` definition; tap-drain event
  types are registered in the layout plan from
  `TapReceiver` fields.
- Supporting lowerings found by the seeded bodies:
  module-scoped const resolution in instantiation
  collection (Nova `RESPONSE_BUFFER_DEPTH` is
  `params::=4` vs `lsq_v2::config::=16`), field access
  on uncollected `StructInst` via the generic def,
  `CompHandle` borrow resolving a unique specialization,
  string/byte-string literal match patterns, generic
  plain-method ret layouts in the plan (host plain-call
  ABI), and plan exclusion of alias `CompHandle<..>`
  types with no concrete rust type.

Verified 2026-12-29 on Nova `56d27ed` (this VM,
~1.5-CPU quota): core `emit-tree` 1,992 objects,
0 fallbacks, clean 22.6 s / warm 0.03 s; TB NO_STUB
4,619 objects, 0 fallbacks, no rustc. riscv-tests
sample vs typed `nova_run --bpu-mode 1c-gshare` (the
seeded default instantiation): `-p-` and `-v-` cycles
and insts identical (e.g. `rv64ui-v-add` 27,983/6,667,
`rv64uc-v-rvc` 54,041/14,296). The former +1,487-cycle
`-v-` delta was a frontend literal-typing bug:
`let mut pred_target = 0;` in the BPU defaulted to i32,
truncating then sign-extending the branch target
(0x8000_2920 -> 0xffff_ffff_8000_2920), so every taken
prediction resteered to a sign-extended PC and
re-squashed. Unsuffixed literal lets are now typed by
later assignment/place evidence (deferred-let fixture).
Alias `CompHandle<GshL1T<C, G, H>>` borrow resolves
through the alias fixed arguments to the unique
matching instantiation, so `L1CPredHandle::perf` /
`counter_count` compile (alias-handle fixture); 0
fallbacks native and wasm. Wasm TB: 35,907,403 B,
5,588 defined, 21 imports, 0 fallbacks. JS-host
execution still OOMs in this VM: sidecar parse + host
construction + lazy `WebAssembly.compile` peak at
~294 MB RSS, but execution-triggered Liftoff
compilation of the 5,588-function module dies with
V8 `Fatal process out of memory: Zone` even at
`--max-cycles 10` with `--max-old-space-size=4096
--no-wasm-tier-up --wasm-lazy-validation
--wasm-num-compilation-tasks=1`; the JS host now drops
sidecar sections (types/structs/enums/layout_fields/
actions/consts, export tables) after layout-table
construction. The Nova TB stub crate check improved
from 77 errors across layouts/btb/pl2/l1d crates to
51 errors confined to the TB crate itself: retained
generic `O3CoreBareMetalTb` inherent-impl bodies mix
canonical constructors/patterns with std-typed locals
(E0308); layout, visibility (`pub(super)` widening),
enum-impl, bool const-generic, duplicated module-path,
and const-generic-enum layout-expr errors are fixed.
NO_STUB is the verified execution path for this Nova;
wasm execution is verified only at differential-fixture
scale here.

## Phased plan

Each batch: implement, differential-verify against the
stub reference (bench `--verify`, oracle, wasm
differential, plus a Nova emit whose sidecar import-class
summary shows the family at 0), commit + push. Order is
by dependency: layout ownership unlocks most families.

1. **Inventory + ABI + sidecar export** (this batch).
2. **Pure family** (implemented, above): call sites pass `desc` to
   `__cl_pure_*` directly (delete 1,561 helper forwarders);
   emit Bits ops and i128/u128 div/rem as frontend
   functions (generic over width, from the `[u64; 8]`
   representation); `__cl_copy` → inline memmove lowering.
   Pure → 0. No layout change; lowest risk, biggest count.
3. **Canonical layout computation** (implemented, above):
   frontend layout for all covered types, per-type
   canonical/rustc flag, migrated descriptor literals,
   layout differential with divergence counts.
4. **Layout family**: enum/opt/res make/tag/field/payload
   lowered inline against canonical tagged-union layout
   (tag load/store + payload copy); payload-enum `eq`
   lowered as tag + field equality. Layout → 0. Includes
   the descriptor flip for the containing-type closure
   and the copy/construction-shim boundary that flip
   forces (batch-3 scope note above).
5. **Runtime family**: Pending/Next/Poison/PendingBatch
   ops inline against canonical slot/batch layout (flag
   bytes + payload copy, fault codes unchanged);
   Caller/bind/Sim/`ratchet_*` replaced by the arena
   runtime emit (binding table, schedule, elaborate,
   tick) — the largest single piece; split into
   caller/bind first (dispatch through binding table to
   compiled actions), then Sim schedule/elaborate/tick.
   Runtime → 0.
6. **Construction + consts**: frontend const evaluator
   materializes aggregate consts into data segments /
   arena init from exported definitions (scalar unknown
   consts: extend evaluator to the const-fn calls Nova
   uses, honest-fallback list shrinks to named cases);
   `cl_new` emitted from field classification + defaults
   (derive expansion logic ported, not invoked).
   Construction → 0.
7. **Alloc family**: arena allocator + Vec/String/Box
   header ops inline; VecDeque/HashMap runtime
   implementations behind arena ids; `format!` lowered to
   a frontend formatting runtime for the format specs in
   use (inventory the 8 Nova sites first); clone lowered
   per type (memcpy for plain data, container clone for
   heap types). Alloc → 0.
8. **Driver family**: `O3Core::build` and
   `FreeListState::initialized` compiled by the frontend
   (they are plain bodies that today honest-fallback via
   plaincall — root-cause why, likely Sim/bind/cl_new
   surface, which batches 5–6 remove); `parse_elf64` and
   the driver main/tick loop emitted or host-provided
   behind `__cl_host_*`. Driver → 0.
9. **Stub deletion**: with all classes at 0, the generated
   stub crate, split-crate machinery, and layout-expr
   table are deleted; native emit produces objects + a
   runtime object + descriptor data; wasm emit produces
   the module + sidecar with the fixed import set. The
   482-ELF differential and FST identity checks from the
   status doc are the acceptance gate, re-run at this
   point (not per batch).

Risks / open questions, named now: canonical `Option`
size growth measured at batch 3 (+13.0% summed type
sizes, +5.9% component types; indicative, see above);
Sim schedule/elaborate semantics are the deepest
rustc-runtime surface (batch 5b); `format!` spec coverage
(batch 7); driver I/O contract (batch 8) is the only
place host differences (native vs browser) enter.
