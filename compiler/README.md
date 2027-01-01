# Compiler integration — the Ratchet rustc driver (Route 2)

`ratchet-driver/` is a `rustc_private` driver on a pinned nightly
that enforces what syntactic checking cannot (spec §2, ruled
2026-12-21: "I prefer route 2"). The stable build is untouched:
models build and test on stable with proc macros exactly as before;
the driver is an additional check pass.

## Pinned nightly

**nightly-2026-12-22** (rustc 1.103.0-nightly, bd0fb336e
2026-12-21), pinned in `rust-toolchain.toml` with the `rustc-dev`
component. Why this version: it was the current nightly when the
driver was built, and `rustc_private` APIs (attribute IR, MIR
shapes, `TypingEnv`, driver entrypoint) change between nightlies —
the driver is developed and tested against exactly this one. Bump
deliberately, fixing API drift in the same change, and re-run
`check-fixtures.sh`.

## How it works

The proc macros emit inert marker attributes only under
`--cfg ratchet_driver`:

- `ratchet_cl::component` on component structs
- `ratchet_cl::field_state` / `field_pending` / `field_next` /
  `field_caller` / `field_plain` / `field_probe` on fields
- `ratchet_cl::action_callee` / `action_once` / `action_commit` /
  `action_guard` / `action_rdy` on action and guard/rdy methods,
  `action_probe` on generated probe evaluators
- `ratchet_cl::pure` on checked helpers, `ratchet_cl::descriptor`
  on summary descriptors (exempt)

(The tool is `ratchet_cl`, not `ratchet`: the latter collides with
the extern crate of the same name in attribute resolution.)

The driver runs as a `RUSTC_WORKSPACE_WRAPPER`: every crate
compiles normally, with `--cfg ratchet_driver`, the cfg declared
via `--check-cfg`, and the tool registered via
`-Zcrate-attr=feature(register_tool)` +
`-Zcrate-attr=register_tool(ratchet_cl)`. After analysis, crates
containing markers are checked; other crates pass through.

## Checks

1. **Storage, type-resolved.** Every marked field's resolved type
   is walked transitively (ADT fields, generic arguments, arrays,
   tuples). Rejected: `UnsafeCell` anywhere (the root of
   RefCell/Cell/Mutex/RwLock/atomics/OnceCell — this catches
   alias-hidden `type Hidden = RefCell<u64>` and foreign structs
   with a `RefCell` inside), heap-owning alloc types
   (String/Box/Rc/Arc/Cow/collections), `dyn`, fn pointers, raw
   pointers, references, slices. Ratchet runtime types
   (`Pending`/`PendingBatch`/`Next`/`Poison`/`Caller`/`CompHandle`/`MethodRef`)
   are checked by payload arguments only. `Vec` is allowed only
   as the sanctioned frozen shape
   `Vec<Pending|PendingBatch|Next|Caller|CompHandle<...>>`.
2. **Behavior, MIR-level.** MIR (`mir_drops_elaborated_and_const_checked`,
   pre-inlining) of every marked action/pure fn is walked,
   recursing through the local call graph with trait impls
   resolved to concrete instances (`Instance::try_resolve`), so
   impure `Add`/`==`/index/`Drop`/`Clone` impls and inherent
   methods sharing a whitelisted name reject, naming the impl and
   the root action, with spans. Rejected: static and thread-local
   references (resolved, so consts pass), interior-mutability
   operations, indirect calls, calls to unmarked foreign
   functions. Value constructors (tuple variants, tuple structs)
   are macro-exempt by spelling; constructors lower to MIR
   aggregates, never calls, so a call resolving to a capitalized
   function that is not a marked `#[cl_pure]` helper rejects here.
   `core`/`std`/`alloc` calls are whitelisted except a
   banned list (cell/atomic/sync/fs/io/thread/env/process/net/os,
   `mem::transmute`, raw-pointer writes, `UnsafeCell`). Ratchet
   runtime operations are whitelisted by crate. Closure/fn-item
   types reachable from checked bodies (e.g. passed to iterator
   adapters) are recursed into; a direct local closure call
   (`let f = |x| ..; f(v)`, also through a copied/moved closure
   value) resolves to the closure def and recurses its body,
   while fn-pointer/`dyn Fn` dispatch stays an indirect-call
   rejection. `Type::default()` verifies the resolved `Default`
   impl is derived (`#[automatically_derived]` on the parent
   impl, read from HIR locally and crate metadata for foreign
   impls) or a plain-data core/ratchet impl (numeric/bool/char,
   `Option`, array/tuple elementwise, `PhantomData`,
   `Bits`/`Pending`/`PendingBatch`/`Next`, `ProbeVal<T>` with
   `T` verified); a hand-written `impl Default` or inherent
   `default()` rejects by name (SV/formal/frontend lower the
   derived value only), derived bodies are recursed and
   substituted field types verified (a generic derived struct
   instantiated with a hand-written-Default field type rejects
   at the concrete call site), and a bare generic
   `T::default()` rejects outside a derived impl body, where
   the concrete instantiation is verified at its call site.
   Indirect default construction inside core
   (`unwrap_or_default`, `get_or_insert_default`,
   `core::mem::take`, `Default::default` as a function value)
   verifies the constructed type the same way. Drop terminators
   resolve user `Drop` impls in the dropped type and check them.
3. **Registration.** A `#[cl_component]` type appearing in another
   component's storage — embedded by value, including nested
   inside a plain struct — rejects: registration is explicit
   (`Sim::add`), so an embedded instance would never tick.
   Elaboration catches the direct/container forms (containers
   probed elementwise at registration) and foreign-`Sim`
   bindings/handles/owners; this walk catches nesting, including
   foreign-crate components, detected via their `ClComponent`
   impls (their marker attribute is not in this crate's HIR).
   `CompHandle<T>`'s argument is exempt (the hierarchy link).
4. **Overflow.** Unchecked plain-integer MIR arithmetic
   (`Add`/`Sub`/`Mul`/`Shl`/`Shr`/`Neg` as opposed to the
   `*WithOverflow` checked forms) in checked code rejects, as do
   the overflow-flipping core calls that reach MIR as calls:
   signed-integer `abs`/`pow`, iterator `sum`/`product`, and
   primitive-integer arithmetic called through the trait
   (`<i64 as Add>::add` etc., assign forms included) — the macro
   whitelist rejects those spellings in checked bodies, this
   catches macro-unchecked local trait/`Drop`/`Clone` impls.
   `check.sh` runs the release profile, where a missing
   `overflow-checks = true` pin (spec §1) shows up as unchecked
   ops; `wrapping_*`/`Bits` arithmetic is a call and passes, as
   does float `abs` (IEEE-defined).
5. **Interface-only access** (spec §3). A component reaches
   subcomponents only through a `#[caller]` interface
   (`call`/`try_call`/`rdy`) in action bodies. Storage: wiring
   types (`CompHandle`/`Caller`/`MethodRef`, component types)
   live only in plain hierarchy-link fields (`CompHandle`/
   `MethodRef`) or `#[caller]` fields (`Caller` with plain-data
   argument/return types), never in state/pending/next payload.
   Behavior: MIR places in checked bodies may not project through
   a handle-containing field (alias-hidden and plain-struct-nested
   included), hold a handle/component value, or take/return
   wiring in a marked action/pure signature. The macro layer
   asserts the spelled forms at compile time (field-class const
   assertions per touch form) and elaboration catches alias-hidden
   direct handle fields; this resolved-type walk is the backstop.
   Construct/bind/testbench code is unmarked and unchecked.
6. **Temporaries, fixed-size.** Every MIR local declaration type in
   the same bodies (marked actions/helpers, recursed local callees,
   closure bodies; compiler-generated temporaries included) is
   walked with the storage rules, so temporaries are fixed-size
   plain data too — an alias-hidden `RefCell` local, a local struct
   containing a `Vec`, and a `Vec`/`String` temporary reject naming
   the root action and the local type. Rules that differ from
   storage, and why:
   - **Reference locals are allowed, referent not walked.** A
     reference is itself fixed-size, and field access compiles to
     reference temporaries (`&self.req`, `&table[i]`). The referent
     is checked where it is materialized: component field (check
     1), value local (this check), or static (check 2 rejects
     static access). A reference therefore cannot launder storage
     past the checks.
   - **`core`/`std`/`alloc` ADTs are checked by generic arguments
     only** (iterator adapters, `Option`/`Result`, ranges): their
     internals contain raw pointers (`slice::Iter`) and are std's
     contract, while the arguments are where model types hide
     (`Option<RefCell<_>>` still rejects). Named
     interior-mutability/heap types (`RefCell`/`Cell`/`Mutex`/
     atomics/`Vec`/`String`/`Box`/`Rc`/`Arc`/collections,
     `NonNull`) reject outright — arguments alone would not reveal
     the `UnsafeCell` inside `RefCell<u64>`. `Vec` has no
     sanctioned temporary shape (the frozen-field shape is storage
     only).
   - **User ADTs (local or foreign) are walked field by field**,
     generic arguments included (phantom parameters hide types).
   - **Closure locals**: captures are walked (value capture of a
     `RefCell`/`Vec` rejects; reference captures follow the
     reference rule). Fn-item/fn-pointer locals are allowed — the
     code channel is the call, and indirect calls reject in
     check 2 (macro-generated descriptor references materialize as
     fn-pointer locals). `dyn`, raw pointers, unsized values, and
     coroutine state reject.

7. **Probe layers** (spec §1 Q6-Q9). `Probe<T>` storage lives
   only in `#[probe]` fields; checked bodies (including the
   generated probe evaluator, so a probe expr cannot read
   another probe) may not project through a probe-containing
   field or call probe accessors — observation never feeds
   design logic. Fixtures: `clean-probe`, `probe-read`.

## Invocation

```sh
compiler/check.sh                 # ratchet-stdlib + pipeline
compiler/check.sh -p my-model     # a workspace package
compiler/check.sh --manifest-path path/to/model/Cargo.toml
compiler/check-fixtures.sh        # rejection fixtures + clean model
```

`check.sh` builds the driver on the pinned nightly, exports
`RATCHET_SYSROOT`/`LD_LIBRARY_PATH`, and runs `cargo check
--release` with the driver as workspace wrapper (separate target
dir `compiler/target-check/`, so stable artifacts are untouched;
release because only release MIR exposes a missing overflow pin,
check 4). A relative `--manifest-path` resolves against the
caller's cwd, so an external model crate can be checked from
anywhere: `path/to/ratchet/compiler/check.sh --manifest-path
Cargo.toml`. `templates/model-ci.yml` in the repo root is the
copy-in CI job for downstream model repos, making the check
unskippable there. Model crates outside this workspace should
carry the `unexpected_cfgs` check-cfg lines and the
`overflow-checks` profile pin from the root `Cargo.toml` (README
"Using Ratchet from a model crate"). `RATCHET_DRIVER_DEBUG=1` prints
marker/field discovery per crate. Note cargo does not track
wrapper-binary changes: after rebuilding the driver, touch the
model crate (the fixtures script does this) or clean its package.

## Fixtures

`fixtures/` — each is a model the syntactic layer accepts; the
driver must reject the impure ones and accept the clean ones:
`alias-refcell`, `foreign-struct`, `impure-add`, `impure-drop`,
`impure-clone`, `impure-index`, `whitelisted-name`,
`pure-static-bypass` (unannotated `mod pure` with forged
descriptor), `alias-refcell-local`, `local-struct-vec`,
`vec-local` (heap/interior-mutability temporaries),
`unchecked-arithmetic` (plain `+` with no overflow pin),
`overflow-calls` (`abs`/`pow`/`sum`/`product`/trait-call
arithmetic in a local `Add` impl),
`embedded-component` (component nested in a plain struct field),
`direct-handle-read` (spelled handle read in an action — macro
const assertion), `alias-handle-read`, `nested-handle-struct`,
`foreign-embedded-component` (interface-only access backstops),
`clean-model`, `clean-batch`, `clean-helper`, `clean-hierarchy`,
`clean-probe`, `probe-read` (probe layers), `clean-temporaries` (accumulators, temporary
structs, iterator chain over a fixed array, reference
temporaries).

## What remains unenforced

- Generic type parameters are storage-checked where instantiated
  into concrete component fields (including through
  `CompHandle<Queue<T, N>>`), not at every monomorphization.
  Likewise a generic helper's `T`-typed temporaries are checked in
  generic form (`T` itself passes); the concrete type is checked
  where it is materialized as a field or value local in a checked
  body.
- Unmarked foreign functions reject rather than being checked in
  their own crate; run the driver on that crate too, where its
  `#[cl_pure]` helpers carry markers.
- `unsafe` inside whitelisted `core`/`std` functions is trusted
  as std's contract.
- Typed derivation and compile-time elaboration errors (the other
  two items this directory originally reserved) are not
  implemented; derivation remains syntactic and elaboration
  remains at construction time. A rustc fork remains the option
  only if the formal direction (spec §12) is taken up in earnest.
