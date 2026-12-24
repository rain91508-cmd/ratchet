import RatchetFormalLean.CorpusActions

/-!
Tier 3 corpus instantiation (generated; do not edit —
regenerate via `cargo test -p ratchet-formal --test
tier3_corpus -- --nocapture`, byte-compared in the suite).

Every encoded corpus component instantiated over the
general CL semantics census/schedule types: boundary leaf
census (`Cl.Leaf`), derived per-action summaries
(`Cl.Summary` from backward-sliced action bodies over the
extended state+input+output census), schedule
actions/edges/order (derived DAG inputs), per-action
bodies with hypothesis-free schedule invariance where the
decidable edge-completeness check passes, and the tick
step as chunked SSA
functions mirroring encoder `Expr::eval` semantics
(Bool/BV-width/Int, SMT div/rem totalization).

Encoder-derived breadth mechanism: the gate proves
Lean = encoder per component; simulator leg only where
the ledger in `docs/FORMAL_TIER3_CORPUS.md` says gated.
FpDivSqrtCL encodes since the bounded-unroll loop-bound
obligation (2026-12-24) and is instantiated like every
other corpus component.
-/

namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

def toSignedW (w : Nat) (v : Nat) : Int :=
  if w > 0 && v >= 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

def toSigned128 (v : Nat) : Int := toSignedW 128 v

def sdivW (w : Nat) (x y : Nat) : Nat :=
  let sx := toSignedW w x
  let sy := toSignedW w y
  if sy = 0 then (if sx < 0 then 1 else 2 ^ w - 1)
  else (Int.emod (sx / sy) (2 ^ w)).toNat

def sremW (w : Nat) (x y : Nat) : Nat :=
  let sx := toSignedW w x
  let sy := toSignedW w y
  if sy = 0 then x
  else (Int.emod (sx % sy) (2 ^ w)).toNat

def ashrW (w : Nat) (x y : Nat) : Nat :=
  let sx := toSignedW w x
  if y >= w then (if sx < 0 then 2 ^ w - 1 else 0)
  else (Int.emod (Int.ediv sx (2 ^ y)) (2 ^ w)).toNat

def sextW (fromW toW : Nat) (v : Nat) : Nat :=
  if fromW > 0 && v >= 2 ^ (fromW - 1)
  then v + (2 ^ toW - 2 ^ fromW) else v

/-- One corpus instantiation: census + schedule inputs +
tick step (next state, outputs, obligation flags, legal). -/
structure CorpusComp where
  name : String
  init : List Nat
  step : List Nat → List Nat →
    List Nat × List Nat × List Nat × Bool
  stateNames : List String
  inputNames : List String
  outputNames : List String
  obligationNames : List String
  leaves : List Leaf
  summaries : List (String × Summary)
  actions : List String
  edges : List Edge
  order : List Nat
  /-- Per-action bodies over the extended census
  (state, then inputs, then outputs); COMMIT body plus
  ONCE bodies in DAG index order. -/
  commitBody : ActionBody
  actionBodies : List ActionBody
  extSize : Nat
  /-- Named reason schedule invariance is tabled for this
  component, if the derived edge-completeness check fails. -/
  scheduleTabled : Option String


end RatchetFormalLean.Corpus
