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

## Stdlib protocols (P3)

`ratchet_compose::protocols`: queue, bus, and address-map
allocation. Protocols live in ratchet-compose; their
`#[cl_interface]` contracts live in ratchet-stdlib with the
components (`QueueIfc` existing; `BusIfc`, `AddressMapIfc` new) —
stdlib must not depend on the composition layer, and the contract
name plus `bind_contract` wiring is the link negotiation needs.

- **QueueProtocol** (`QueueIfc`): producer requests depth +
  element width, queue states max depth + width; settled depth is
  the request, never widened or clamped.
- **BusProtocol** (`BusIfc`): initiator states data/address
  widths, max tolerated latency, writes-or-not; responder states
  widths, latency, read-only. Widths match exactly — a
  width-converting bridge is a generator with two bus nodes, not a
  protocol fudge. `BusIfc` is claim-shaped (`access` stages one
  claim, `resp`/`resp_valid` polled): callee bodies make no
  interface calls (§2), so leaf and forwarding responders alike
  complete claims in commit/once.
- **AddressMapProtocol** (`AddressMapIfc`): allocator grants a
  window (base may be unassigned only at a boundary, recording
  pending), device requests extent + alignment + optional
  preferred base. Cross-device overlap is invisible to one bind;
  the allocator generator checks all settled edges with
  `check_address_map` in parameter assembly (identical regions =
  allocation broadcast to a decoder, not a conflict).

Base assignment resolves the pending boundary: a device frozen
with base pending (interior consumes only the extent — decode
lives in the interconnect) completes at placement when the parent
allocator assigns a base. Mechanism: `Protocol::frozen_edge_accepts`
(default exact equality), consulted only for boundaries that
recorded pending checks; the protocol asserts its interior does
not consume the completed fields. An assigned frozen base must
not move; still-pending in the parent is the boundary-only error.

## Snapshot / KDB edge records (P3)

Settled edges export at elaborate time (frozen interiors under
their own wrapper name): `Sim::record_compose_edge` →
`DesignSnapshot::compose_edges` (wrapper, bind, protocol,
contract, edge value) → KDB placeholder listing section
(`compose <wrapper>: <bind> [<contract>] <edge>`), following the
probe-record precedent: listing records, not signals, so the
FST/KDB path-match invariant is untouched.

## Impact

SV/driver/macro: none directly — elaborated design is
today's design; negotiated parameters appear as the
specializations/config they already are. Formal: the stdlib
protocols, frozen completion, address allocation, and the
contract-name link are gated in docs/FORMAL_COMPOSE.md
(spec classifiers differentially tied to negotiate, SMT
guarantees pair-required, mutation controls).
Topology-is-config preserved: negotiation output is elaboration
constants. Domains deferred (single clock); address-map allocation
is an ordinary protocol parameter (above).

Example: `crates/ratchet-compose/examples/soc.rs` (cpu → queue +
xbar → ram + frozen uart; depth negotiated + dispatched, bus
ports derived at the xbar, bases assigned by an allocator
generator with overlap check, uart base pending at freeze and
completed at placement, snapshot edges printed, sim tick).
