import Lean

/-!
Adoption fragment gate for lean-smt (probe verdict:
adopt for Int-class leaf-abstracted goals only).

`#adopt_check <thm>` inspects the theorem statement and
refuses by name anything outside the adopted fragment:
leaf binders `Nat` / `Int` / `Bool`, hypothesis binders
`Prop`, linear arithmetic / Bool connectives over those
leaves, and named spec definitions over leaf parameters.
BitVec goals, VC-shaped goals (State/Option/function/
dependent binders), and division/modulo (probe
reconstruction failure) refuse by name here, before any
`smt` attempt, instead of failing inside lean-smt
translation or silently leaving unsolved goals.

This checker is the adoption boundary, not a translator:
discharge is lean-smt `smt` with cvc5 CPC reconstruction,
kernel-checked, axiom-gated in `check.sh`. Goals outside
this fragment belong to the DIY translator
(`formal-lean-xlate/`, `lean+smt` class) or a Lean proof.
-/

open Lean Elab Command Meta

namespace RatchetFormalLean.Adopt

def refuse {α : Type} (what : String) : MetaM α :=
  throwError "lean-smt-adopt refuse: {what}"

def typeHeadName (ty : Expr) : String :=
  match ty.getAppFn with
  | .const n _ => n.toString
  | .fvar _ => "dependent type variable"
  | .sort _ => "universe (Type/Sort)"
  | .forallE .. => "function type"
  | _ => "non-leaf type"

def isLeafType (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const `Nat _ => true
  | .const `Int _ => true
  | .const `Bool _ => true
  | _ => false

/-- Constants that put a goal outside the adopted fragment
wherever they occur in the statement. -/
def bannedConst? : Name → Option String
  | `BitVec => some "BitVec goal (BV reconstruction partial in probe; use DIY translator)"
  | `Option => some "Option-carrying VC-shaped goal (leaf-abstract before adoption)"
  | `HDiv.hDiv => some "division in goal (probe reconstruction failure; use DIY translator obligations)"
  | `HMod.hMod => some "modulo in goal (probe reconstruction failure; use DIY translator obligations)"
  | `Int.ediv => some "Int.ediv in goal (outside adopted fragment)"
  | `Int.emod => some "Int.emod in goal (outside adopted fragment)"
  | `Nat.div => some "Nat.div in goal (outside adopted fragment)"
  | `Nat.mod => some "Nat.mod in goal (outside adopted fragment)"
  | _ => none

partial def scanExpr (e : Expr) : MetaM Unit := do
  match e with
  | .const n _ =>
    match bannedConst? n with
    | some why => refuse why
    | none =>
      -- Only our spec definitions are type-scanned;
      -- core arithmetic/connective constants are the
      -- fragment vocabulary itself.
      if n.toString.startsWith "RatchetFormalLean" then
        if let some (.defnInfo defn) := (← getEnv).find? n then
          scanType defn.type
  | .app f a => scanExpr f; scanExpr a
  | .lam _ ty body _ => scanType ty; scanExpr body
  | .forallE _ ty body _ => scanType ty; scanExpr body
  | .letE _ ty val body _ => scanType ty; scanExpr val; scanExpr body
  | .proj n _ _ =>
    refuse s!"structure projection `{n}` (VC-shaped goal; leaf-abstract before adoption)"
  | _ => pure ()
where
  scanType (ty : Expr) : MetaM Unit := do
    if isLeafType ty || ty == Expr.sort Level.zero then
      pure ()
    else
      match ty with
      | .forallE _ dom body _ => scanType dom; scanType body
      | _ =>
        if (← isProp ty) then scanExpr ty
        else refuse s!"non-leaf type `{typeHeadName ty}` in goal (leaf-abstract before adoption)"

def checkGoal (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let ty ← match info with
    | .defnInfo defn =>
      if defn.type == Expr.sort Level.zero then pure defn.value
      else pure defn.type
    | _ => pure info.type
  forallTelescope ty fun xs body => do
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let binderTy ← instantiateMVars decl.type
      if ← isProp binderTy then
        scanExpr binderTy
      else if isLeafType binderTy then
        pure ()
      else
        refuse s!"binder `{decl.userName}` of non-leaf type `{typeHeadName binderTy}` (BV/VC-shaped goals are outside the adopted lean-smt fragment; leaf-abstract or use the DIY translator)"
    if !(← isProp body) then
      refuse "goal body is not a proposition"
    scanExpr body

end RatchetFormalLean.Adopt

open RatchetFormalLean.Adopt

/-- `#adopt_check <thm>`: refuse by name if the theorem
statement is outside the adopted lean-smt fragment. -/
syntax "#adopt_check " ident : command

elab_rules : command
  | `(#adopt_check $name:ident) => do
    let declName ← resolveGlobalConstNoOverload name
    liftTermElabM (checkGoal declName)
    logInfo s!"lean-smt-adopt {declName}: in adopted fragment (Nat/Int/Bool leaves)"
