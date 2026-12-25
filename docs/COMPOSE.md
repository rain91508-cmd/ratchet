# Composition layer — `ratchet-compose`

Elaboration-time parameter negotiation over interface contracts,
Syntheke-shaped, lowering to ordinary Ratchet construct/bind
unchanged. SPEC §14. Rulings 2026-12-25: SoC assembly first (Q1);
every negotiated node carries a `#[cl_interface]` contract (Q2);
per-generator declared specialization sets (Q3); runtime builder
derive-direction checking (Q4); frozen wrappers in scope (Q5);
boundary-only pending (Q6).

## Vocabulary

- **Protocol** — `Down` (outward→inward parameters), `Up`
  (inward→outward), `Edge` (settled connection), `negotiate(down,
  up, check) -> Edge`, plus required `CONTRACT` naming the
  `#[cl_interface]` contract. The contract is the single boundary
  definition; bare caller/callee groups cannot be negotiated.
- **Node** — one directional port of a generator instance:
  `outward_fixed` / `inward_fixed`, `outward_derive` /
  `inward_derive` (parameter derived from opposite-direction
  parameters of the same generator), `boundary_outward` /
  `boundary_inward` (forwarded out of the wrapper; external peer
  parameter absent = pending).
- **GeneratorDef** — nodes, `params` assembly from settled edges,
  `specialization` declared sets, `elaborate` construct closure.
- **Wrapper** — instances + binds (`bind`, `bind_with` wiring
  closure performing today's `bind`/`bind_contract`).
- **FrozenWrapper** — negotiated design sealed as an IP block;
  `place_frozen` keeps boundary directions, interior sealed.

## Negotiation

Structure check (unique names, outward→inward, protocol+contract
match, exactly-one-bind per non-boundary node) → parameter
dependency graph (binds + derive reads, conservative all-opposite
slots) → topological order, cycle is a named error, no fixpoint →
propagate → settle per bind (`check` false rejects naming bind and
values; pending on a non-boundary bind is a named error) → boundary
settle or pending record → parameter assembly → specialization-set
validation (outside set names generator, parameter, value, set;
never silent widening) → `elaborate` constructs generators and runs
bind wiring, today's elaboration unchanged.

Derive direction is runtime-checked: reading a same-direction
parameter inside a derive closure is a named error (Q4).

## Const generics (P1)

Negotiated values are host values. Plain-config parameters feed
construct directly. Const-generic parameters dispatch in the
elaborate closure via `ratchet::specialize!` over the generator's
declared set (≤32); negotiation validates membership before
elaborate, so outside-set is a negotiation error, not a panic.

## Frozen wrappers + pending (P2)

`NegotiatedDesign::freeze` seals settled boundary edges. Placement
re-settles boundary binds in the parent; a re-settled edge differing
from the frozen edge is a named error (`changes the frozen edge`,
both values shown). Pending checks are legal only at boundaries;
a boundary awaiting its peer parameter records pending, and a
pending check surfacing on an internal parent bind is rejected by
name. Interior parameters and edges never re-negotiate.

## Impact

SV/formal/driver/macro: none directly — elaborated design is
today's design; negotiated parameters appear as the
specializations/config they already are. Settled edges are recorded
on the design (`edges()`: bind, protocol, contract, edge value) for
traceability; snapshot/KDB edge records are a follow-up.
Topology-is-config preserved: negotiation output is elaboration
constants. Domains deferred (single clock); address-map allocation
is an ordinary protocol parameter.

Example: `crates/ratchet-compose/examples/soc.rs` (cpu → queue,
depth negotiated + dispatched, `bind_contract` wiring, sim tick).
