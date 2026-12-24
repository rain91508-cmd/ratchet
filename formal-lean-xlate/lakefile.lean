import Lake
open Lake DSL

require «ratchet-formal-lean» from ".." / "formal-lean"

package «ratchet-lean-xlate» where

@[default_target]
lean_lib Xlate where
  globs := #[Glob.submodules `Xlate]
