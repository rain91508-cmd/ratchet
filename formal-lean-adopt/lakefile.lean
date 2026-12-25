import Lake
open Lake DSL

-- Opt-in lean-smt adoption package. Deliberately NOT in
-- the default build or CI lean job: lean-smt dependency
-- weight measured in the probe (602 jobs, ~811 MB .lake,
-- ~7 min cold). Run check.sh explicitly.
require smt from git "https://github.com/ufmg-smite/lean-smt.git" @ "no_mathlib"
require «ratchet-formal-lean» from ".." / "formal-lean"

package «ratchet-lean-adopt» where

@[default_target]
lean_lib Adopt where
  globs := #[Glob.submodules `Adopt]
