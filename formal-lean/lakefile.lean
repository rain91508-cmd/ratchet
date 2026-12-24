import Lake
open Lake DSL

package «ratchet-formal-lean» where

@[default_target]
lean_lib RatchetFormalLean where

@[default_target]
lean_exe differential where
  root := `Differential

@[default_target]
lean_exe sem_differential where
  root := `SemDifferential

@[default_target]
lean_exe corpus_differential where
  root := `CorpusDifferential
