# Composition formal gate — negotiated parameters/contracts

2026-12-25. Gate over the composition layer P0–P3
(docs/COMPOSE.md, SPEC §14): the stdlib protocols (queue,
bus, address-map), frozen-boundary completion, cross-device
address allocation, and the protocol→contract link.
`crates/ratchet-formal/src/compose_gate.rs` +
`crates/ratchet-formal/tests/compose_gate.rs`.

## Boundary

A user protocol's `negotiate` is arbitrary Rust and is not
encoded. Negotiation structure (unique names, direction,
exactly-one-bind, derive direction, dependency-cycle
rejection, pending-boundary-only at the wrapper level) is
the compose test suite's, not re-proven here. This gate
covers what negotiation settles: the shipped protocols'
accept/pending/reject characterization and settled-edge
guarantees, the contract name each protocol carries, and
the settled parameter reaching assembly/specialization.

## Method

- Concrete spec classifiers (`queue_outcome`, `bus_outcome`,
  `address_outcome`, `frozen_accepts`,
  `address_map_accepts`): `Accept(edge)` / `Pending(edge)` /
  `Reject`, where Reject is a negotiate error or a failed
  settle check — both reject the bind. `Check::failures` /
  `Check::pending_checks` accessors expose the settle
  classification of a direct negotiate call.
- Differential vs the real implementation, exhaustive over
  bounded domains plus boundaries: queue 761 cases
  (incl. `usize::MAX`), bus 5,185, address 1,353
  (incl. region ending exactly at 2^64, wrapping window,
  pending with preferred base), frozen + address-map
  1,037 (pairs and triples, empty/unassigned/wrapping
  regions), wrapper queue 98 (settled depth into parameter
  assembly, specialization set {2,4} rejection, settled
  edge contract/protocol record). 8,434 cases, 0
  divergences.
- Contract link: each protocol `CONTRACT`
  (QueueIfc/BusIfc/AddressMapIfc) names a `#[cl_interface]`
  trait declared exactly once in ratchet-stdlib; bogus-name
  mutation control caught.
- SMT obligations (18) discharge UNSAT pair-required
  (z3+cvc5): settled queue depth is the request within
  bounds (never widened/clamped), settled width exact,
  queue defects reject; bus widths exact, latency bounded,
  no writes to read-only, bus defects reject; accepted
  address region fits window, base aligned and
  preference-honoring, region/window never wrap; pending
  only for unassigned base with no other defect; address
  defects reject and never record pending; frozen assigned
  base/size never move, completion fills only the base,
  size change/unassign rejects; accepted address maps
  assigned, non-wrapping, pairwise identical-or-disjoint
  (pair and triple), proper overlap rejects.
- Mutation controls (8) discharge SAT pair-required:
  clamped depth, widened depth, truncated bus width,
  clamped latency, misaligned region accepted, wrapping
  region accepted, moved frozen base, overlapping map
  accepted.
- Encoding sorts: queue/bus host `usize` parameters are
  only compared, so Int over the nonnegative domain is
  exact. Address `u64` values are BV64 exact with 65-bit
  ends for the no-wrap bound.

## Defect found and fixed

Address allocation at the top of the address space:
`check_address_map` computed region ends in `u64`, so a
wrapping region (base near `u64::MAX`, size crossing the
top) panicked in debug builds and wrapped in release,
aliasing low addresses instead of rejecting; the
address-map protocol likewise accepted a granted window
wrapping past 2^64. Both now reject by name
(`wraps the address space`), ends computed in `u128`; a
region ending exactly at 2^64 stays legal. Empty regions
(size 0, not producible by negotiation) overlap nothing
under the half-open reading. Regression cases are in the
gate differential.

## Verdict

Stdlib protocol negotiation is characterized exactly:
accept/pending/reject and settled-edge values match the
spec classifiers on every differential case, the spec
guarantees hold for all inputs pair-required, and every
mutation control is caught. Solver-absent runs skip the
SMT leg with lines (`solver_gate`); the differential and
contract-link legs always run.
