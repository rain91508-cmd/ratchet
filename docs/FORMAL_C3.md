# Formal layer C3 — SV refinement + assertion emission

C3 builds on C1/C2 (`docs/FORMAL_C1.md`, `docs/FORMAL_C2.md`,
ledger `docs/FORMAL_C1_LEDGER.md`): assertion SV emission
from the same property AST the SMT monitor compiler uses,
and inductive CL↔SV refinement of the ratchet-sv emitted
module against the formal transition encoding. Tooling:
yosys + SymbiYosys (sby, `smtbmc` engines) are present in
the tool suite; the SMT-LIB subprocess discipline and
two-solver agreement on final verdicts are unchanged
(sby prove/BMC runs per engine, z3 and cvc5, both must
agree; a timeout is `Unknown`, tabled, never green).

Standing discipline unchanged: SVA-style surface primary,
zero new external dependencies (the formal crate gains a
workspace-internal dependency on `ratchet-sv`),
public-generic docs/code, Int-sorted count-like state in
SMT encodings, unsupported shapes refuse by name,
differential gate before proof, negative controls per
discharge class, tool-absent = explicit skip-with-lines
(`RATCHET_FORMAL_REQUIRE_TOOLS=1` makes absence failure,
mirroring `RATCHET_SV_REQUIRE_TOOLS`).

## G1 — assertion SV-emission backend

Leaf binding is the shared substrate. `ratchet-sv` now
returns a leaf-binding table with every emission
(`Emitted::signals`, `EmittedDesign::signals`):
boundary-state leaf (spelled as the formal census spells
it: `count`, `push_req.valid`, `data[0]`, `data.init[0]`,
`push_batch.len`, `req[0].payload`, `val_next.value`,
hierarchy leaves instance-prefixed `pipe_valid.out.valid`)
→ its schedule-versioned SV signals per phase:

- `q`: register during cycle N = boundary state after
  COMMIT of tick N. Absent for slot consumed (no register)
  and `#[next]` fields (no register).
- `v`: end-of-ONCE version of cycle N = boundary state of
  tick N+1. For state fields this is the `q` signal itself
  (ONCE does not write state).
- `c`: end-of-COMMIT version in cycle N's commit comb,
  before the slot-clearing equation
  `valid_d = valid_c & ~consumed_c`.
- `d`: next register value (= `q` of cycle N+1).

Each entry carries its leaf class (state / Poison-init /
slot-valid / slot-consumed / slot-payload / batch-len /
batch-entry / next-valid / next-value) and an `uninit`
flag (register not reset-loaded: uninit state, Poison /
slot / batch / next payloads). Packed-layout slicing
mirrors the lowering (struct/tuple/option/enum MSB-first,
enum payload right-aligned; array/slot/batch/next
elements LSB-first). With `EmitConfig::expose_versions`
/ `DesignConfig::expose_versions` (additive, default
off, schedule derivation and D10 shape untouched) every
phase signal is also an observation output port
`obs_<leaf>_<phase>` — hierarchical references are not
an alternative: yosys silently misbinds them to implicit
wires (checked), and it has no `bind`. Blackbox shells
return an empty table (state is external).

Property-leaf binding (`ratchet_formal::sv::bind_leaf`):

- Boundary-state leaf: *registered* binding. The leaf
  value during tick N is the boundary state at tick
  start, i.e. the `v` version of cycle N−1; the monitor
  samples `obs_<leaf>_v` at the edge ending each cycle
  and presents it during the next, presenting the encoder
  init constant at cycle 0. Binding to `q` instead would
  silently give the post-COMMIT value of the same tick.
- `<m>_called`: combinational fire `m_valid && m_ready`.
- `<m>_arg0` / `<m>_ret` (scalar): the port-group
  `m_arg` / `m_ret`.
- Caller-environment `<f>_site<k>_ok` / `_ret` (scalar):
  the caller port group's `ready` input / `ret` input.

Refused by name: composite (struct/enum/Option/array)
argument/return/caller-return leaves (packed-slice
binding not yet generated), leaves with no version signal
and no port (plain config, blackbox state), emission
without `expose_versions`, unknown leaves, and
caller-site leaves whose site has no SV port group —
concretely ArbiterCL: the encoder records 7 textual
`send` sites, the emitter expands 4 caller instances, so
`send_site4..6_ok` refuse by name (27/30 leaves bind).
That site-count correspondence gap is ledgered, not
papered over; it also bounds G2 for multi-site caller
shapes.

Monitor emission (`emit_monitor`): plain RTL — leaf
registers (registered bindings), a history shift register
over the decision window plus `$past` depth, a
combinational attempt evaluation mirroring
`Prop::eval` exactly (including the bounded
`until`/`delay_range`/`disable_if` forms as the evaluator
defines them), and `bad`/`hit`/`attempt_valid` outputs.
Attempt t is decided at cycle t+window; `bad` is high
during the deciding cycle iff attempt t violates.
Attempts needing `$past` history before cycle 0 are
undecided (`attempt_valid` low), never passes.
`always(p)` decides p per attempt (the evaluator's
`Always` verdict at an attempt is trace-global;
differential comparison unwraps one layer).
Assert/assume/cover statements are emitted under
`RATCHET_FORMAL_ASSERT` for yosys/SymbiYosys — portable
immediate assertions over the monitor RTL, not native
SVA sequences (the yosys SVA subset is weak). Native-SVA
emission for external tools is **deferred**: it is a
second semantics surface needing its own differential
gate (+0.5–1 pw priced in C2 repricing terms), and no
consumer currently requires it; the monitor RTL is the
portable form.

Differential gate (before any formal check): emitted
DUT+monitor simulated under Icarus vs the concrete
evaluator on the same legal stimulus traces, bad/hit/
attempt_valid agreement per cycle — BypassQueueCL
(count≤4, deq provenance P1-class, enq→next-valid,
`$past` variant, cover, planted count≤1 first violating
attempt 3), PipeValidCL/PipeReadyCL (next-valid,
eventually), NormalQueueCL (invariant + planted),
CcFifoCL (Int batch-len leaf, count invariant), and the
BufferValidReadyCL hierarchy top's forwarded-interface
property (enq→next occupied across the two child
instances): 17 property traces, 40–80 attempts each, all
agree. Yosys read/check passes on the exposed emissions
(Bypass/PipeValid/CcFifo/BufferValidReady/TopCL).
SymbiYosys BMC (smtbmc z3, edge-aligned reset assumed):
Bypass count≤4 clean at depth 12, planted count≤1 fails
at depth 10 (counterexample), BVR enq→next-occupied
clean at depth 10.

Judgment calls (G1): observation ports over hierarchical
references/`bind` (yosys misbinds/absent, checked);
registered state-leaf binding over `q` binding (leaf
semantics is boundary state, not post-COMMIT);
monitor-RTL + immediate assertions as the portable form,
native SVA deferred with price; `always(p)` per-attempt
monitor semantics named against the evaluator's
trace-global verdict.
