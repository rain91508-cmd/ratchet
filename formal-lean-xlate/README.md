# formal-lean-xlate — Tier 3 step 5 translator

DIY Lean-spec fragment translator to SMT-LIB: elaborator
command `#smt_query` in `Xlate/Translate.lean`, acceptance
goals in `Xlate/Goals.lean` (queries committed under
`queries/`), named-refusal goals under `refuse/`.
Fragment definition, trust accounting, and evidence:
`docs/FORMAL_TIER3_TRANSLATOR.md`.

Run `./check.sh` (skip-with-lines without a Lean
toolchain; toolchain pinned in `lean-toolchain`). Lean
core only, no Mathlib. Discharge is pair-required
z3+cvc5 in the Rust formal suite
(`tier3_translator` test); verdict class `lean+smt`.
