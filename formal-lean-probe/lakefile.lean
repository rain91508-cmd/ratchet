import Lake
open Lake DSL

require smt from git "https://github.com/ufmg-smite/lean-smt.git" @ "no_mathlib"
require «ratchet-formal-lean» from ".." / "formal-lean"

package «ratchet-lean-probe» where

@[default_target]
lean_lib Probe where
  globs := #[Glob.submodules `Probe]
