# formal-lean — Tier 3 spike (Lean discharge)

Lean semantics slice + spec + proof for `BypassQueueCL`,
with a differential gate against the Rust simulator and
the formal encoder. Verdict and measurement:
`docs/FORMAL_TIER3_SPIKE.md`.

Run `./check.sh` (skip-with-lines without a Lean
toolchain; toolchain pinned in `lean-toolchain`).
Lean core only, no Mathlib. CI builds this directory
(lean job: lake build + axiom gate + differential
replay). Workflow: docs/FORMAL_TIER3_WORKFLOW.md.
