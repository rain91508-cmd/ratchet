import Lean

/-!
Tier 3 step 5: DIY Lean-spec fragment translator to SMT-LIB.

A Lean elaborator command, `#smt_query "queries/<name>" <thm>`,
that translates the *statement* of a theorem (the proof term is
never inspected) into an SMT-LIB query asserting the negation
of the goal, for pair-required discharge by the Rust formal
layer (`SolverConfig::check_smtlib`). Guarded-division side
conditions are emitted as separate obligation queries
`<name>.obl<i>.smt2` (hypotheses assert, guard negated):
obligations are proven, never assumed.

Fragment (anything else refuses by name, never silently
abstracted):

- Leaf binders of sort `Nat`, `Int`, `Bool`, `BitVec w`
  (literal `w`); hypothesis binders of sort `Prop`.
  `Nat` leaves encode as SMT `Int` with a `>= 0` assertion;
  truncated `Nat` subtraction encodes as `ite`.
- `+ - *`, unary `-`/`~`/`!`, `&& || ^^^` on `BitVec`/`Bool`,
  comparisons (`< <= > >= = !=`, `BitVec.ult/ule/slt/sle/...`),
  `ite`, `And/Or/Not/Iff`, implication, `decide`, `==`/`!=`.
- Division/modulo with exact Lean total semantics encoded
  (`x / 0 = 0`, `x % 0 = x`; `Int` Euclidean, matching SMT
  `div`/`mod`; `BitVec` unsigned/signed with the zero guard
  Lean applies and SMT does not). A non-literal divisor also
  generates a named `divisor-nonzero` obligation (plus
  `sdiv-no-overflow` for signed `BitVec` division).
- Bounded quantification, unrolled (cap 1024, as Tier 2):
  `forall i, i < k -> P i`, `forall i, lo <= i /\ i < hi -> P i`,
  and the `Exists` duals, with literal bounds.
- Named spec definitions: a fully applied, non-recursive
  `def` whose parameters and result are leaf sorts (or `Prop`)
  emits an SMT-LIB `define-fun` named
  `spec__<source>__<body-hash>`, mirroring the Tier 2 encoder
  discipline. Division obligations inside a spec body are
  instantiated at the call site with the actual arguments.
- Casts `Int.ofNat` / `Nat.cast` to `Int`, `Int.toNat`,
  `Int.natAbs`, `abs`, `BitVec.signExtend`/`zeroExtend`/
  `setWidth` to a literal width.
- `BitVec.extractLsb`/`extractLsb'` with literal bounds
  (full Lean semantics: out-of-range bits read zero,
  `lo > hi` is the 1-bit zero), `BitVec.append` / `++`
  concat, `BitVec.toNat`/`toInt` as an exact bit-sum over
  `extract` (width cap 128: `bv2nat` is cvc5-only and
  `ubv_to_int` is in neither solver, measured 2026-12-24,
  so the pair-required encoding is the bit-sum).
- Shifts `<<<`/`>>>`, `BitVec.shiftLeft`/`ushiftRight`/
  `sshiftRight` with literal, symbolic-`Nat`, or
  symbolic-`BitVec` amounts. A `Nat` amount encodes as an
  ite chain over `0..w-1` with the Lean fill past the
  width (zero, sign for `sshiftRight`); a `BitVec` amount
  rides `bvshl`/`bvlshr`/`bvashr` directly, widened or
  guarded to the operand width. Symbolic-`Nat` shift
  width cap 128 (chain length).

Refused by name (non-exhaustive): structure/state binders
(`State`, `Option`, any non-leaf type), function binders,
dependent/universe binders, unbounded quantifiers, recursive
definitions, structure projections, partial application,
symbolic extract bounds/widths, `toNat`/`toInt` or
symbolic-`Nat`-shift widths over the 128 cap, `Nat`
bitwise ops, theorems used as terms, metavariables.

Trusted base: this elaborator (statement fidelity), the SMT
solver pair, and the leaf-binding discipline of whoever states
the goal. No proof reconstruction is claimed: a discharged
query is a `lean+smt` verdict (Lean-stated spec, SMT-trusted
discharge), never a `lean` verdict. See
`docs/FORMAL_TIER3_TRANSLATOR.md`.
-/

open Lean Elab Command Meta

namespace RatchetFormalLean.Xlate

/-- Leaf sorts of the fragment. `nat` encodes as SMT `Int`
plus a non-negativity assertion. -/
inductive SSort where
  | nat | int | bool | bv (w : Nat)
deriving BEq, Repr, Inhabited

def SSort.smt : SSort → String
  | .nat => "Int"
  | .int => "Int"
  | .bool => "Bool"
  | .bv w => s!"(_ BitVec {w})"

structure TrState where
  /-- Declared leaf variables, in binder order. -/
  vars : Array (String × SSort) := #[]
  /-- FVarId to SMT name/sort for the current scope. -/
  scope : Array (FVarId × String × SSort) := #[]
  /-- Emitted `define-fun` lines, dependency order. -/
  defs : Array String := #[]
  /-- Spec definition name to mangled SMT name. -/
  defNames : Array (Name × String) := #[]
  /-- Spec definitions currently being translated (recursion). -/
  defining : Array Name := #[]
  /-- Named obligations: (name, guard SMT Bool expression). -/
  obligations : Array (String × String) := #[]
  hasBV : Bool := false
  hasInt : Bool := false
  nonlin : Bool := false

abbrev TrM := StateT TrState MetaM

def refuse {α : Type} (what : String) : TrM α :=
  throwError "smt-translate refuse: {what}"

def noteSort (s : SSort) : TrM Unit := do
  match s with
  | .bv _ => modify fun st => { st with hasBV := true }
  | .nat | .int => modify fun st => { st with hasInt := true }
  | .bool => pure ()

/-- Extract a natural-number literal from an expression
(`OfNat.ofNat` applications and raw literals). -/
partial def natLit? (e : Expr) : Option Nat :=
  match e with
  | Expr.lit (Literal.natVal n) => some n
  | Expr.app .. =>
    let (fn, args) := e.getAppFnArgs
    match fn with
    | `OfNat.ofNat =>
      match args[1]? with
      | some (Expr.lit (Literal.natVal n)) => some n
      | _ => none
    | `HAdd.hAdd | `HSub.hSub | `HMul.hMul | `HPow.hPow =>
      -- Constant width/bound arithmetic (`8 + 8`, `7 - 4 + 1`)
      -- evaluates exactly; a symbolic operand refuses. The
      -- previous fallback recursed into the last argument and
      -- read `hi + 1` as the literal 1.
      if args.size == 6 then
        match natLit? args[4]!, natLit? args[5]! with
        | some a, some b =>
          some (match fn with
            | `HAdd.hAdd => a + b
            | `HSub.hSub => a - b
            | `HMul.hMul => a * b
            | _ => a ^ b)
        | _, _ => none
      else none
    | _ => none
  | _ => none

/-- Classify a type expression as a leaf sort, if it is one. -/
def leafSort? (ty : Expr) : Option SSort :=
  match ty.getAppFn with
  | .const `Nat _ => some .nat
  | .const `Int _ => some .int
  | .const `Bool _ => some .bool
  | .const `BitVec _ =>
    match ty.getAppArgs[0]? >>= natLit? with
    | some w => if w = 0 then none else some (.bv w)
    | none => none
  | _ => none

def typeHeadName (ty : Expr) : String :=
  match ty.getAppFn with
  | .const n _ => n.toString
  | .fvar _ => "dependent type variable"
  | .sort _ => "universe (Type/Sort)"
  | .forallE .. => "function type"
  | _ => "non-leaf type"

/-- SMT-safe symbol from a Lean binder name. -/
def isPropType (ty : Expr) : Bool :=
  ty == Expr.sort Level.zero

def sanitize (n : Name) : String :=
  let s := n.toString
  let s := s.replace "." "_"
  if s.isEmpty || s.front.isDigit then "v_" ++ s else s

def freshVarName (base : String) : TrM String := do
  let st ← get
  if st.vars.all (fun (n, _) => n != base) then
    return base
  else
    let cand := (List.range (st.vars.size + 2)).find? (fun i =>
      i > 0 && st.vars.all (fun (n, _) => n != s!"{base}_{i}"))
    return s!"{base}_{cand.getD (st.vars.size + 1)}"

/-- FNV-1a over the define-fun body, mirroring the Tier 2
encoder's mangled spec names (`spec__<source>__<hash>`). -/
def bodyHash (s : String) : String :=
  let h : UInt64 := s.toList.foldl
    (fun h c => (h ^^^ c.toNat.toUInt64) * 0x100000001b3)
    0xcbf29ce484222325
  let hex := String.ofList (Nat.toDigits 16 h.toNat)
  String.ofList (List.replicate (16 - hex.length) '0') ++ hex

def isLiteralSmt (s : String) : Bool :=
  s.all (fun c => c.isDigit) && !s.isEmpty

mutual

/-- Translate a term; returns its sort and SMT expression. -/
partial def trTerm (e : Expr) : TrM (SSort × String) := do
  let e ← instantiateMVars e
  match e with
  | .fvar id =>
    let st ← get
    match st.scope.find? (fun (i, _, _) => i == id) with
    | some (_, name, sort) => return (sort, name)
    | none =>
      let decl ← id.getDecl
      refuse s!"unbound variable `{decl.userName}` (not a leaf binder)"
  | .lit (.natVal n) => return (.nat, toString n)
  | .lit (.strVal _) => refuse "string literal"
  | .proj structName _ _ =>
    refuse s!"structure projection `{structName}` (state/record access is outside the leaf fragment)"
  | .mvar _ => refuse "metavariable in goal statement"
  | .lam .. => refuse "lambda term (function value)"
  | .forallE .. =>
    -- A Pi type in term position is a proposition: implication
    -- or (bounded) quantification.
    return (.bool, ← trProp e)
  | .sort _ => refuse "universe (Type/Sort) in goal statement"
  | .const name _ => trApp name #[]
  | .app .. =>
    let (fn, args) := e.getAppFnArgs
    if fn == .anonymous then
      match e.getAppFn with
      | .fvar id =>
        let decl ← id.getDecl
        refuse s!"application of variable `{decl.userName}` (function binder)"
      | .proj structName _ _ =>
        refuse s!"structure projection `{structName}` (state/record access is outside the leaf fragment)"
      | _ => refuse "application with non-constant head"
    else
      trApp fn args
  | .letE .. =>
    -- zeta-reduce: substitute and translate the body.
    trTerm (e.letBody!.instantiate1 e.letValue!)
  | .bvar _ => refuse "loose bound variable (internal)"
  | .mdata _ e => trTerm e

partial def trBin (op : String) (a b : Expr) : TrM (SSort × String) := do
  let (sa, xa) ← trTerm a
  let (sb, xb) ← trTerm b
  if sa != sb then
    refuse s!"operator `{op}` on mismatched sorts {repr sa} / {repr sb}"
  noteSort sa
  return (sa, s!"({op} {xa} {xb})")

/-- Arithmetic `+ - *` with fragment sort discipline. -/
partial def trArith (kind : String) (a b : Expr) : TrM (SSort × String) := do
  let (sa, xa) ← trTerm a
  let (sb, xb) ← trTerm b
  if sa != sb then
    refuse s!"`{kind}` on mismatched sorts {repr sa} / {repr sb}"
  noteSort sa
  match sa, kind with
  | .bool, _ => refuse s!"`{kind}` on Bool"
  | .nat, "sub" =>
    -- Truncated subtraction.
    return (.nat, s!"(ite (>= {xa} {xb}) (- {xa} {xb}) 0)")
  | _, "add" => return (sa, s!"({if sa matches .bv _ then "bvadd" else "+"} {xa} {xb})")
  | _, "sub" => return (sa, s!"({if sa matches .bv _ then "bvsub" else "-"} {xa} {xb})")
  | _, "mul" =>
    if !(sa matches .bv _) && !isLiteralSmt xa && !isLiteralSmt xb then
      modify fun st => { st with nonlin := true }
    return (sa, s!"({if sa matches .bv _ then "bvmul" else "*"} {xa} {xb})")
  | _, _ => refuse s!"unknown arithmetic `{kind}`"

/-- Division/modulo: exact Lean total semantics plus a named
nonzero-divisor obligation for non-literal divisors. -/
partial def trDivMod (kind : String) (signed : Bool) (a b : Expr) :
    TrM (SSort × String) := do
  let (sa, xa) ← trTerm a
  let (sb, xb) ← trTerm b
  if sa != sb then
    refuse s!"`{kind}` on mismatched sorts {repr sa} / {repr sb}"
  noteSort sa
  let isDiv := kind == "div"
  if !isLiteralSmt xb then
    modify fun st => { st with nonlin := st.nonlin || !(sa matches .bv _) }
    let zero := match sa with | .bv w => s!"(_ bv0 {w})" | _ => "0"
    modify fun st => { st with obligations :=
      (st.obligations.push (s!"divisor-nonzero ({kind})", s!"(not (= {xb} {zero}))")) }
    if signed && (sa matches .bv _) then
      if let .bv w := sa then
        -- INT_MIN / -1 wraps in both Lean and SMT; the
        -- obligation is the Tier 2 named side condition, so a
        -- verdict never silently relies on the wrap.
        let intMin := s!"(_ bv{2 ^ (w - 1)} {w})"
        let negOne := s!"(_ bv{2 ^ w - 1} {w})"
        modify fun st => { st with obligations :=
          (st.obligations.push ("sdiv-no-overflow",
            s!"(not (and (= {xa} {intMin}) (= {xb} {negOne})))")) }
  match sa with
  | .bool => refuse s!"`{kind}` on Bool"
  | .nat | .int =>
    -- Lean Int division is Euclidean, matching SMT div/mod;
    -- the zero case is total in Lean, unspecified in SMT.
    let op := if isDiv then "div" else "mod"
    let zeroCase := if isDiv then "0" else xa
    return (sa, s!"(ite (= {xb} 0) {zeroCase} ({op} {xa} {xb}))")
  | .bv w =>
    let op := match isDiv, signed with
      | true, true => "bvsdiv"
      | true, false => "bvudiv"
      | false, true => "bvsrem"
      | false, false => "bvurem"
    -- Lean BitVec x / 0 = 0 and x % 0 = x; SMT bvudiv by zero
    -- is all-ones, so the guard is load-bearing.
    let zeroCase := if isDiv then s!"(_ bv0 {w})" else xa
    return (sa, s!"(ite (= {xb} (_ bv0 {w})) {zeroCase} ({op} {xa} {xb}))")

partial def trCmp (kind : String) (a b : Expr) : TrM (SSort × String) := do
  let (sa, xa) ← trTerm a
  let (sb, xb) ← trTerm b
  if sa != sb then
    refuse s!"comparison `{kind}` on mismatched sorts {repr sa} / {repr sb}"
  noteSort sa
  match sa with
  | .bv _ =>
    let op := match kind with
      | "lt" => "bvult" | "le" => "bvule"
      | "gt" => "bvugt" | _ => "bvuge"
    return (.bool, s!"({op} {xa} {xb})")
  | .bool => refuse s!"ordered comparison `{kind}` on Bool"
  | _ =>
    let op := match kind with
      | "lt" => "<" | "le" => "<=" | "gt" => ">" | _ => ">="
    return (.bool, s!"({op} {xa} {xb})")

/-- Exact `BitVec.toNat` as a bit-sum over single-bit
extracts. `bv2nat` discharges on cvc5 only and
`ubv_to_int` on neither solver (measured 2026-12-24), so
pair-required discharge needs this encoding; width is
capped at 128 by the callers. -/
partial def trBitSum (xa : String) (w : Nat) : String :=
  let terms := (List.range w).map fun i =>
    s!"(ite (= ((_ extract {i} {i}) {xa}) (_ bv1 1)) {2 ^ i} 0)"
  if terms.length == 1 then terms[0]!
  else "(+ " ++ String.intercalate " " terms ++ ")"

/-- `BitVec.extractLsb hi lo` with full Lean semantics:
bits at or above the operand width read zero, and
`lo > hi` is the 1-bit zero (result width `hi - lo + 1`
with truncated subtraction). -/
partial def trExtract (hi lo : Nat) (xa : String) (w : Nat) :
    TrM (SSort × String) := do
  let rw := hi - lo + 1
  if rw > 128 then
    refuse s!"BitVec.extractLsb result width {rw} exceeds cap 128"
  noteSort (.bv rw)
  if lo > hi then
    return (.bv 1, "(_ bv0 1)")
  else if lo >= w then
    return (.bv rw, s!"(_ bv0 {rw})")
  else if hi >= w then
    return (.bv rw,
      s!"(concat (_ bv0 {hi - w + 1}) ((_ extract {w - 1} {lo}) {xa}))")
  else
    return (.bv rw, s!"((_ extract {hi} {lo}) {xa})")

/-- Shift with literal, symbolic-`Nat`, or symbolic-`BitVec`
amount. Lean fill past the width: zero for `shl`/`lshr`,
sign for `ashr`. A literal amount is capped at the width
(capping, not wrapping: `x <<< 256` on `BitVec 8` is 0,
not `x`). A symbolic `Nat` amount is an ite chain over
`0..w-1`; a symbolic `BitVec` amount rides the SMT shift
directly, zero-extended to the operand width or, when
wider, guarded so an amount at or above the width fills
instead of wrapping through the extracted low bits. -/
partial def trShift (kind : String) (xa : String) (w : Nat)
    (amt : Expr) : TrM (SSort × String) := do
  noteSort (.bv w)
  let op := match kind with
    | "shl" => "bvshl" | "ashr" => "bvashr" | _ => "bvlshr"
  let fill :=
    if kind == "ashr" then
      s!"(ite (bvslt {xa} (_ bv0 {w})) (_ bv{2 ^ w - 1} {w}) (_ bv0 {w}))"
    else s!"(_ bv0 {w})"
  match natLit? amt with
  | some n =>
    return (.bv w, s!"({op} {xa} (_ bv{min n w} {w}))")
  | none =>
    let (sb, xb) ← trTerm amt
    match sb with
    | .nat =>
      if w > 128 then
        refuse s!"symbolic Nat shift amount on BitVec {w} exceeds width cap 128 (ite-chain encoding)"
      noteSort .nat
      let mut acc := fill
      for i in (List.range w).reverse do
        acc := s!"(ite (= {xb} {i}) ({op} {xa} (_ bv{i} {w})) {acc})"
      return (.bv w, acc)
    | .bv m =>
      noteSort (.bv m)
      if m == w then
        return (.bv w, s!"({op} {xa} {xb})")
      else if m < w then
        return (.bv w, s!"({op} {xa} ((_ zero_extend {w - m}) {xb}))")
      else
        return (.bv w,
          s!"(ite (bvult {xb} (_ bv{w} {m})) ({op} {xa} ((_ extract {w - 1} 0) {xb})) {fill})")
    | _ => refuse s!"shift amount of sort {repr sb} (only Nat or BitVec amounts are in the fragment)"

/-- Bounded-quantifier bound extraction: `i < k` or
`lo <= i /\ i < hi` with literal bounds, `i` = bvar 0. -/
partial def boundRange? (e : Expr) : Option (Nat × Nat) :=
  let ltBound (e : Expr) : Option Nat :=
    let (fn, args) := e.getAppFnArgs
    if fn == `LT.lt && args.size == 4 then
      match args[2]!, args[3]! with
      | .bvar 0, hi => natLit? hi
      | _, _ => none
    else none
  let leBound (e : Expr) : Option Nat :=
    let (fn, args) := e.getAppFnArgs
    if fn == `LE.le && args.size == 4 then
      match args[2]!, args[3]! with
      | lo, .bvar 0 => natLit? lo
      | _, _ => none
    else none
  match ltBound e with
  | some hi => some (0, hi)
  | none =>
    let (fn, args) := e.getAppFnArgs
    if fn == `And && args.size == 2 then
      match leBound args[0]!, ltBound args[1]! with
      | some lo, some hi => some (lo, hi)
      | _, _ => none
    else none

/-- Translate a proposition to an SMT Bool expression. -/
partial def trProp (e : Expr) : TrM String := do
  let e ← instantiateMVars e
  match e with
  | .forallE binderName binderTy body _ =>
    let binderTy ← instantiateMVars binderTy
    if ← isProp binderTy then
      let h ← trProp binderTy
      let c ← trProp body
      return s!"(=> {h} {c})"
    else if leafSort? binderTy == some .nat then
      -- Bounded forall: `forall i, bound i -> P i`, unrolled.
      -- Telescope-introduce i and the bound hypothesis, then
      -- substitute literals for i.
      forallTelescope e fun xs body => do
        if xs.size != 2 then
          refuse s!"unbounded quantifier over `{binderName}` (only `i < k` / `lo <= i /\\ i < hi` with literal bounds unroll)"
        let boundTy ← instantiateMVars (← inferType xs[1]!)
        -- Rewrite the bound with i as bvar 0 for range extraction.
        let boundAbs := boundTy.abstract #[xs[0]!]
        match boundRange? boundAbs with
        | some (lo, hi) =>
          if hi - lo > 1024 then
            refuse s!"bounded quantifier range {hi - lo} exceeds unroll cap 1024"
          let bodyAbs := body.abstract #[xs[0]!]
          let mut parts : Array String := #[]
          for i in [lo:hi] do
            parts := parts.push (← trProp (bodyAbs.instantiate1 (Expr.lit (.natVal i))))
          if parts.isEmpty then return "true"
          if parts.size == 1 then return parts[0]!
          return "(and " ++ String.intercalate " " parts.toList ++ ")"
        | none =>
          refuse s!"unbounded quantifier over `{binderName}` (only `i < k` / `lo <= i /\\ i < hi` with literal bounds unroll)"
    else
      refuse s!"quantifier binder `{binderName}` of non-leaf type `{typeHeadName binderTy}`"
  | _ =>
    let (fn, args) := e.getAppFnArgs
    match fn with
    | `And =>
      if args.size == 2 then
        return s!"(and {← trProp args[0]!} {← trProp args[1]!})"
      else refuse "malformed And"
    | `Or =>
      if args.size == 2 then
        return s!"(or {← trProp args[0]!} {← trProp args[1]!})"
      else refuse "malformed Or"
    | `Not =>
      if args.size == 1 then
        return s!"(not {← trProp args[0]!})"
      else refuse "malformed Not"
    | `Iff =>
      if args.size == 2 then
        return s!"(= {← trProp args[0]!} {← trProp args[1]!})"
      else refuse "malformed Iff"
    | `True => return "true"
    | `False => return "false"
    | `Exists =>
      -- Bounded exists: `Exists fun i => bound /\ P i`.
      if args.size == 2 then
        match args[1]! with
        | .lam _ _ body _ =>
          let (bfn, bargs) := body.getAppFnArgs
          if bfn == `And && bargs.size == 2 then
            match boundRange? bargs[0]! with
            | some (lo, hi) =>
              if hi - lo > 1024 then
                refuse s!"bounded quantifier range {hi - lo} exceeds unroll cap 1024"
              let mut parts : Array String := #[]
              for i in [lo:hi] do
                parts := parts.push (← trProp (bargs[1]!.instantiate1 (Expr.lit (.natVal i))))
              if parts.isEmpty then return "false"
              if parts.size == 1 then return parts[0]!
              return "(or " ++ String.intercalate " " parts.toList ++ ")"
            | none => refuse "unbounded Exists (only literal-bounded `i < k /\\ P i` unrolls)"
          else refuse "unbounded Exists (only literal-bounded `i < k /\\ P i` unrolls)"
        | _ => refuse "Exists with non-lambda predicate"
      else refuse "malformed Exists"
    | _ =>
      let (sort, x) ← trTerm e
      if sort == .bool then return x
      else refuse s!"proposition of non-Bool sort {repr sort}"

/-- Translate a constant application: operators, casts, and
named spec definitions (emitted as `define-fun`). -/
partial def trApp (fn : Name) (args : Array Expr) : TrM (SSort × String) := do
  -- Heterogeneous operators: args are (α β γ inst a b).
  let binOp (kind : String) : TrM (SSort × String) := do
    if args.size != 6 then
      refuse s!"partial application of `{fn}`"
    match kind with
    | "add" | "sub" | "mul" => trArith kind args[4]! args[5]!
    | "div" => trDivMod "div" false args[4]! args[5]!
    | "mod" => trDivMod "mod" false args[4]! args[5]!
    | "and" | "or" | "xor" =>
      let (sa, xa) ← trTerm args[4]!
      let (sb, xb) ← trTerm args[5]!
      if sa != sb then refuse s!"bitwise `{kind}` on mismatched sorts"
      noteSort sa
      match sa with
      | .bv _ => return (sa, s!"(bv{kind} {xa} {xb})")
      | .bool => return (.bool, s!"({kind} {xa} {xb})")
      | _ => refuse s!"bitwise `{kind}` on {repr sa} (no SMT Int bitwise; refused by name)"
    | "shl" | "shr" =>
      let (sa, xa) ← trTerm args[4]!
      match sa with
      | .bv w => trShift (if kind == "shl" then "shl" else "lshr") xa w args[5]!
      | _ => refuse s!"shift on {repr sa}"
    | _ => refuse s!"unknown operator `{fn}`"
  match fn with
  | `HAdd.hAdd => binOp "add"
  | `HSub.hSub => binOp "sub"
  | `HMul.hMul => binOp "mul"
  | `HDiv.hDiv => binOp "div"
  | `HMod.hMod => binOp "mod"
  | `HAnd.hAnd => binOp "and"
  | `HOr.hOr => binOp "or"
  | `HXor.hXor => binOp "xor"
  | `HShiftLeft.hShiftLeft => binOp "shl"
  | `HShiftRight.hShiftRight => binOp "shr"
  | `LT.lt | `LE.le | `GT.gt | `GE.ge =>
    if args.size != 4 then refuse s!"partial application of `{fn}`"
    let kind := match fn with
      | `LT.lt => "lt" | `LE.le => "le" | `GT.gt => "gt" | _ => "ge"
    trCmp kind args[2]! args[3]!
  | `Eq =>
    if args.size != 3 then refuse "partial application of Eq"
    let (sa, xa) ← trTerm args[1]!
    let (sb, xb) ← trTerm args[2]!
    if sa != sb then refuse "equality on mismatched sorts"
    noteSort sa
    return (.bool, s!"(= {xa} {xb})")
  | `Ne =>
    if args.size != 3 then refuse "partial application of Ne"
    let (sa, xa) ← trTerm args[1]!
    let (sb, xb) ← trTerm args[2]!
    if sa != sb then refuse "inequality on mismatched sorts"
    noteSort sa
    return (.bool, s!"(not (= {xa} {xb}))")
  | `BEq.beq | `bne =>
    -- (α inst a b)
    if args.size != 4 then refuse s!"partial application of `{fn}`"
    let (sa, xa) ← trTerm args[2]!
    let (sb, xb) ← trTerm args[3]!
    if sa != sb then refuse "`==` on mismatched sorts"
    noteSort sa
    if fn == `BEq.beq then return (.bool, s!"(= {xa} {xb})")
    else return (.bool, s!"(not (= {xa} {xb}))")
  | `ite =>
    -- (α c inst a b)
    if args.size != 5 then refuse "partial application of ite"
    let c ← trProp args[1]!
    let (sa, xa) ← trTerm args[3]!
    let (sb, xb) ← trTerm args[4]!
    if sa != sb then refuse "ite branches on mismatched sorts"
    noteSort sa
    return (sa, s!"(ite {c} {xa} {xb})")
  | `cond =>
    if args.size != 4 then refuse "partial application of cond"
    let (_, xc) ← trTerm args[1]!
    let (sa, xa) ← trTerm args[2]!
    let (sb, xb) ← trTerm args[3]!
    if sa != sb then refuse "cond branches on mismatched sorts"
    noteSort sa
    return (sa, s!"(ite {xc} {xa} {xb})")
  | `OfNat.ofNat =>
    -- (α literal inst)
    if args.size != 3 then refuse "partial application of OfNat.ofNat"
    let n ← match natLit? args[1]! with
      | some n => pure n
      | none => refuse "non-literal OfNat"
    match leafSort? args[0]! with
    | some .nat => noteSort .nat; return (.nat, toString n)
    | some .int => noteSort .int; return (.int, toString n)
    | some (.bv w) =>
      noteSort (.bv w)
      return (.bv w, s!"(_ bv{n % 2 ^ w} {w})")
    | _ => refuse s!"numeric literal of non-leaf type `{typeHeadName args[0]!}`"
  | `Neg.neg =>
    if args.size != 3 then refuse "partial application of Neg.neg"
    let (sa, xa) ← trTerm args[2]!
    noteSort sa
    match sa with
    | .int => return (.int, s!"(- {xa})")
    | .bv _ => return (sa, s!"(bvneg {xa})")
    | _ => refuse s!"negation on {repr sa}"
  | `Not.not =>
    if args.size != 3 then refuse "partial application of Not.not"
    let (sa, xa) ← trTerm args[2]!
    match sa with
    | .bool => return (.bool, s!"(not {xa})")
    | _ => refuse s!"logical not on {repr sa}"
  | `Complement.complement =>
    if args.size != 3 then refuse "partial application of Complement.complement"
    let (sa, xa) ← trTerm args[2]!
    noteSort sa
    match sa with
    | .bv _ => return (sa, s!"(bvnot {xa})")
    | _ => refuse s!"bitwise complement on {repr sa}"
  | `Bool.and | `Bool.or | `Bool.xor =>
    if args.size != 2 then refuse s!"partial application of `{fn}`"
    let (_, xa) ← trTerm args[0]!
    let (_, xb) ← trTerm args[1]!
    let op := match fn with
      | `Bool.and => "and" | `Bool.or => "or" | _ => "xor"
    return (.bool, s!"({op} {xa} {xb})")
  | `Bool.not =>
    if args.size != 1 then refuse "partial application of Bool.not"
    let (_, xa) ← trTerm args[0]!
    return (.bool, s!"(not {xa})")
  | `decide | `Decidable.decide =>
    if args.size != 2 then refuse "partial application of decide"
    return (.bool, ← trProp args[0]!)
  | `Nat.decLt | `Nat.decLe | `Int.decLt | `Int.decLe =>
    -- decide (a < b) over Nat/Int leaves elaborates to
    -- the decidable instance applied directly; it is the
    -- Bool comparison, not a spec definition. (Found by
    -- the lean-smt adoption differential: breadth enq
    -- readiness conjunct carries decide (count < 4).)
    if args.size != 2 then refuse s!"partial application of `{fn}`"
    let kind := if fn == `Nat.decLt || fn == `Int.decLt then "lt" else "le"
    trCmp kind args[0]! args[1]!
  | `BitVec.ult | `BitVec.ule | `BitVec.slt | `BitVec.sle =>
    -- (w a b) returning Bool
    if args.size != 3 then refuse s!"partial application of `{fn}`"
    let (sa, xa) ← trTerm args[1]!
    let (sb, xb) ← trTerm args[2]!
    if sa != sb then refuse s!"`{fn}` on mismatched sorts"
    noteSort sa
    let op := match fn with
      | `BitVec.ult => "bvult" | `BitVec.ule => "bvule"
      | `BitVec.slt => "bvslt" | _ => "bvsle"
    return (.bool, s!"({op} {xa} {xb})")
  | `BitVec.sdiv | `BitVec.srem =>
    if args.size != 3 then refuse s!"partial application of `{fn}`"
    trDivMod (if fn == `BitVec.sdiv then "div" else "mod") true args[1]! args[2]!
  | `BitVec.udiv | `BitVec.urem =>
    if args.size != 3 then refuse s!"partial application of `{fn}`"
    trDivMod (if fn == `BitVec.udiv then "div" else "mod") false args[1]! args[2]!
  | `BitVec.signExtend | `BitVec.zeroExtend =>
    -- ({w} v x): implicit operand width, explicit target.
    -- (The original code read the implicit width as the
    -- target; no goal exercised it until the widening
    -- setWidth/extract goals. Narrower than the operand
    -- truncates low bits in Lean, for both extends.)
    if args.size != 3 then refuse s!"partial application of `{fn}`"
    match natLit? args[1]! with
    | some v =>
      if v == 0 then refuse s!"`{fn}` to width 0 (BitVec 0 is outside the leaf fragment)"
      let (sa, xa) ← trTerm args[2]!
      match sa with
      | .bv w =>
        noteSort (.bv v)
        if v <= w then
          return (.bv v, s!"((_ extract {v - 1} 0) {xa})")
        else
          let op := if fn == `BitVec.signExtend then "sign_extend" else "zero_extend"
          return (.bv v, s!"((_ {op} {v - w}) {xa})")
      | _ => refuse s!"`{fn}` on {repr sa}"
    | none => refuse s!"`{fn}` to symbolic width"
  | `BitVec.extractLsb =>
    -- ({n} hi lo x)
    if args.size != 4 then refuse "partial application of BitVec.extractLsb"
    match natLit? args[1]!, natLit? args[2]! with
    | some hi, some lo =>
      let (sa, xa) ← trTerm args[3]!
      match sa with
      | .bv w => trExtract hi lo xa w
      | _ => refuse s!"BitVec.extractLsb on {repr sa}"
    | none, _ => refuse "BitVec.extractLsb with symbolic hi bound (only literal bounds are in the fragment)"
    | _, none => refuse "BitVec.extractLsb with symbolic lo bound (only literal bounds are in the fragment)"
  | `BitVec.extractLsb' =>
    -- ({n} start len x)
    if args.size != 4 then refuse "partial application of BitVec.extractLsb'"
    match natLit? args[1]!, natLit? args[2]! with
    | some start, some len =>
      if len == 0 then refuse "BitVec.extractLsb' of length 0 (BitVec 0 is outside the leaf fragment)"
      let (sa, xa) ← trTerm args[3]!
      match sa with
      | .bv w => trExtract (start + len - 1) start xa w
      | _ => refuse s!"BitVec.extractLsb' on {repr sa}"
    | none, _ => refuse "BitVec.extractLsb' with symbolic start (only literal bounds are in the fragment)"
    | _, none => refuse "BitVec.extractLsb' with symbolic length (only literal bounds are in the fragment)"
  | `BitVec.append =>
    -- ({n} {m} x y)
    if args.size != 4 then refuse "partial application of BitVec.append"
    let (sa, xa) ← trTerm args[2]!
    let (sb, xb) ← trTerm args[3]!
    match sa, sb with
    | .bv wa, .bv wb =>
      noteSort (.bv (wa + wb))
      return (.bv (wa + wb), s!"(concat {xa} {xb})")
    | _, _ => refuse s!"BitVec.append on {repr sa} / {repr sb}"
  | `HAppend.hAppend =>
    -- (α β γ inst x y); only BitVec concat is in fragment.
    if args.size != 6 then refuse "partial application of HAppend.hAppend"
    match leafSort? args[0]!, leafSort? args[1]! with
    | some (.bv _), some (.bv _) =>
      let (sa, xa) ← trTerm args[4]!
      let (sb, xb) ← trTerm args[5]!
      match sa, sb with
      | .bv wa, .bv wb =>
        noteSort (.bv (wa + wb))
        return (.bv (wa + wb), s!"(concat {xa} {xb})")
      | _, _ => refuse s!"HAppend (++) on {repr sa} / {repr sb}"
    | _, _ =>
      refuse s!"HAppend (++) on non-BitVec types `{typeHeadName args[0]!}` / `{typeHeadName args[1]!}` (only BitVec concat is in the fragment)"
  | `BitVec.toNat =>
    -- ({w} x)
    if args.size != 2 then refuse "partial application of BitVec.toNat"
    let (sa, xa) ← trTerm args[1]!
    match sa with
    | .bv w =>
      if w > 128 then
        refuse s!"BitVec.toNat on BitVec {w} exceeds width cap 128 (bit-sum encoding)"
      noteSort (.bv w); noteSort .nat
      return (.nat, trBitSum xa w)
    | _ => refuse s!"BitVec.toNat on {repr sa}"
  | `BitVec.toInt =>
    -- ({w} x): bit-sum, minus 2^w when the sign bit is set.
    if args.size != 2 then refuse "partial application of BitVec.toInt"
    let (sa, xa) ← trTerm args[1]!
    match sa with
    | .bv w =>
      if w > 128 then
        refuse s!"BitVec.toInt on BitVec {w} exceeds width cap 128 (bit-sum encoding)"
      noteSort (.bv w); noteSort .int
      let sum := trBitSum xa w
      return (.int,
        s!"(ite (= ((_ extract {w - 1} {w - 1}) {xa}) (_ bv1 1)) (- {sum} {2 ^ w}) {sum})")
    | _ => refuse s!"BitVec.toInt on {repr sa}"
  | `BitVec.setWidth | `BitVec.truncate =>
    -- ({w} v x): zero-extend or extract low bits.
    if args.size != 3 then refuse s!"partial application of `{fn}`"
    match natLit? args[1]! with
    | some v =>
      if v == 0 then refuse s!"`{fn}` to width 0 (BitVec 0 is outside the leaf fragment)"
      let (sa, xa) ← trTerm args[2]!
      match sa with
      | .bv w =>
        noteSort (.bv v)
        if v <= w then
          return (.bv v, s!"((_ extract {v - 1} 0) {xa})")
        else
          return (.bv v, s!"((_ zero_extend {v - w}) {xa})")
      | _ => refuse s!"`{fn}` on {repr sa}"
    | none => refuse s!"`{fn}` to symbolic width"
  | `BitVec.shiftLeft | `BitVec.ushiftRight | `BitVec.sshiftRight =>
    -- ({n} x amt)
    if args.size != 3 then refuse s!"partial application of `{fn}`"
    let (sa, xa) ← trTerm args[1]!
    match sa with
    | .bv w =>
      let kind := match fn with
        | `BitVec.shiftLeft => "shl"
        | `BitVec.sshiftRight => "ashr"
        | _ => "lshr"
      trShift kind xa w args[2]!
    | _ => refuse s!"`{fn}` on {repr sa}"
  | `Int.ofNat =>
    if args.size != 1 then refuse "partial application of Int.ofNat"
    let (sa, xa) ← trTerm args[0]!
    if sa != .nat then refuse "Int.ofNat on non-Nat"
    noteSort .int
    return (.int, xa)
  | `Nat.cast =>
    -- (α inst a)
    if args.size != 3 then refuse "partial application of Nat.cast"
    match leafSort? args[0]! with
    | some .int =>
      let (sa, xa) ← trTerm args[2]!
      if sa != .nat then refuse "Nat.cast on non-Nat"
      noteSort .int
      return (.int, xa)
    | _ => refuse s!"Nat.cast to `{typeHeadName args[0]!}`"
  | `Int.toNat =>
    if args.size != 1 then refuse "partial application of Int.toNat"
    let (sa, xa) ← trTerm args[0]!
    if sa != .int then refuse "Int.toNat on non-Int"
    noteSort .nat
    return (.nat, s!"(ite (>= {xa} 0) {xa} 0)")
  | `Int.natAbs =>
    if args.size != 1 then refuse "partial application of Int.natAbs"
    let (sa, xa) ← trTerm args[0]!
    if sa != .int then refuse "Int.natAbs on non-Int"
    noteSort .nat
    return (.nat, s!"(abs {xa})")
  | `Abs.abs =>
    if args.size != 3 then refuse "partial application of Abs.abs"
    let (sa, xa) ← trTerm args[2]!
    match sa with
    | .int => noteSort .int; return (.int, s!"(abs {xa})")
    | _ => refuse s!"abs on {repr sa}"
  | `Bool.true => return (.bool, "true")
  | `Bool.false => return (.bool, "false")
  | `BitVec.ofNat =>
    -- (w n) literal construction
    if args.size != 2 then refuse "partial application of BitVec.ofNat"
    match natLit? args[0]!, natLit? args[1]! with
    | some w, some n =>
      noteSort (.bv w)
      return (.bv w, s!"(_ bv{n % 2 ^ w} {w})")
    | _, _ => refuse "BitVec.ofNat with symbolic width/value"
  | `And | `Or | `Not | `Iff | `True | `False | `Exists =>
    return (.bool, ← trProp (mkAppN (Expr.const fn []) args))
  | _ => trSpecApp fn args

/-- Named spec definition application -> `define-fun`. -/
partial def trSpecApp (fn : Name) (args : Array Expr) : TrM (SSort × String) := do
  let info ← getConstInfo fn
  match info with
  | .thmInfo _ =>
    refuse s!"theorem `{fn}` used as a term (proofs are not spec definitions)"
  | .defnInfo defn =>
    -- Translate actual arguments first (obligations in
    -- arguments belong to the call site).
    let mut argStrs : Array String := #[]
    let mut argSorts : Array SSort := #[]
    for a in args do
      let (s, x) ← trTerm a
      argSorts := argSorts.push s
      argStrs := argStrs.push x
    let st ← get
    if let some (_, mangled) := st.defNames.find? (fun (n, _) => n == fn) then
      -- Already defined; result sort from the definition type.
      let retSort ← specRetSort fn defn.type args.size
      noteSort retSort
      if argStrs.isEmpty then return (retSort, mangled)
      return (retSort, s!"({mangled} {String.intercalate " " argStrs.toList})")
    if st.defining.contains fn then
      refuse s!"recursive spec definition `{fn}` (recursion without a bound is outside the fragment)"
    -- Recursive definitions compile to `brecOn`/`WellFounded.fix`
    -- over an auxiliary definition (`<fn>._f` etc.), so the
    -- self-reference is not a direct constant occurrence.
    let recursiveAux := defn.value.find? fun e =>
      match e with
      | .const n _ =>
        n == fn || n == `WellFounded.fix ||
        n.toString.endsWith ".brecOn" ||
        ((fn.toString ++ "._").isPrefixOf n.toString)
      | _ => false
    if recursiveAux.isSome then
      refuse s!"recursive spec definition `{fn}` (recursion without a bound is outside the fragment)"
    -- Introduce parameters, translate the body in param scope.
    modify fun st => { st with defining := st.defining.push fn }
    let savedScope := (← get).scope
    let savedObligations := (← get).obligations
    let (paramInfo, retSort, bodySmt) ←
      forallTelescope defn.type fun xs bodyTy => do
        if xs.size != args.size then
          refuse s!"partial application of spec definition `{fn}` ({args.size} of {xs.size} arguments)"
        let mut params : Array (String × SSort) := #[]
        let mut scope : Array (FVarId × String × SSort) := #[]
        for i in [0:xs.size] do
          let x := xs[i]!
          let ty ← inferType x
          match leafSort? ty with
          | some sort =>
            if sort != argSorts[i]! then
              refuse s!"spec definition `{fn}` argument {i} sort {repr argSorts[i]!} != parameter sort {repr sort}"
            let pname := s!"specparam_{fn.components.getLast!}_{i}"
            params := params.push (pname, sort)
            scope := scope.push (x.fvarId!, pname, sort)
          | none =>
            refuse s!"spec definition `{fn}` parameter of non-leaf type `{typeHeadName ty}`"
        modify fun st => { st with scope := scope }
        let body ← instantiateMVars (defn.value.betaRev xs.reverse)
        let retSort : SSort ←
          if isPropType bodyTy then
            pure .bool
          else
            match leafSort? bodyTy with
            | some sort => pure sort
            | none =>
              refuse s!"spec definition `{fn}` result of non-leaf type `{typeHeadName bodyTy}`"
        let bodySmt ←
          if retSort == .bool && isPropType bodyTy then
            trProp body
          else
            let (s, x) ← trTerm body
            if s != retSort then
              refuse s!"spec definition `{fn}` body sort {repr s} != result sort {repr retSort}"
            pure x
        return (params, retSort, bodySmt)
    -- Obligations raised inside the body are instantiated at
    -- this call site with the actual argument expressions.
    let bodyObligations := (← get).obligations.extract savedObligations.size (← get).obligations.size
    modify fun st => { st with
      scope := savedScope
      obligations := savedObligations
      defining := st.defining.filter (· != fn) }
    for (oname, guard) in bodyObligations do
      let mut g := guard
      for i in [0:paramInfo.size] do
        g := g.replace paramInfo[i]!.1 argStrs[i]!
      modify fun st => { st with obligations := st.obligations.push (oname, g) }
    let source := fn.components.getLast!.toString
    let mangled := s!"spec__{source}__{bodyHash bodySmt}"
    let paramDecls := paramInfo.map (fun (p, s) => s!"({p} {s.smt})")
    let defineLine :=
      s!"(define-fun {mangled} ({String.intercalate " " paramDecls.toList}) {retSort.smt} {bodySmt})"
    modify fun st => { st with
      defs := st.defs.push defineLine
      defNames := st.defNames.push (fn, mangled) }
    noteSort retSort
    if argStrs.isEmpty then return (retSort, mangled)
    return (retSort, s!"({mangled} {String.intercalate " " argStrs.toList})")
  | _ =>
    refuse s!"constant `{fn}` (not an operator or spec definition in the fragment)"

partial def specRetSort (fn : Name) (ty : Expr) (nargs : Nat) : TrM SSort := do
  forallTelescope ty fun xs bodyTy => do
    if xs.size != nargs then
      refuse s!"partial application of spec definition `{fn}`"
    if isPropType bodyTy then return .bool
    match leafSort? bodyTy with
    | some sort => return sort
    | none => refuse s!"spec definition `{fn}` result of non-leaf type `{typeHeadName bodyTy}`"

end

/-- Logic selection, mirroring the Rust encoder's `Query`. -/
def logicName (st : TrState) : String :=
  match st.hasInt, st.hasBV, st.nonlin with
  | true, true, true => "QF_AUFBVNIA"
  | true, true, false => "QF_AUFBVLIA"
  | true, false, true => "QF_NIA"
  | true, false, false => "QF_LIA"
  | _, _, _ => "QF_BV"

structure GoalQuery where
  main : String
  obligations : Array (String × String) -- (name, query text)

/-- Translate a theorem statement to a negated-goal SMT-LIB
query plus named obligation queries. -/
def translateGoal (declName : Name) : MetaM GoalQuery := do
  let info ← getConstInfo declName
  -- A proposition-valued definition states a goal directly
  -- (used for negative controls that are false and therefore
  -- cannot be theorems); a theorem's type is the statement.
  let ty ← match info with
    | .defnInfo defn =>
      if isPropType defn.type then pure defn.value else pure defn.type
    | _ => pure info.type
  let (result, st) ← (StateT.run (m := MetaM) (do
    forallTelescope ty fun xs body => do
      let mut hyps : Array String := #[]
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let binderTy ← instantiateMVars decl.type
        if ← isProp binderTy then
          hyps := hyps.push (← trProp binderTy)
        else
          match leafSort? binderTy with
          | some sort =>
            let name ← freshVarName (sanitize decl.userName)
            modify fun st => { st with
              vars := st.vars.push (name, sort)
              scope := st.scope.push (x.fvarId!, name, sort) }
            noteSort sort
          | none =>
            refuse s!"binder `{decl.userName}` of non-leaf type `{typeHeadName binderTy}` (leaf-abstract the goal before translation; state/Option/function/dependent binders are outside the fragment)"
      if !(← isProp body) then
        refuse "goal body is not a proposition"
      let goal ← trProp body
      return (hyps, goal)) {})
  let (hyps, goal) := result
  let logic := logicName st
  let decls := st.vars.map (fun (n, s) => s!"(declare-const {n} {s.smt})")
  let nonneg := st.vars.filterMap (fun (n, s) =>
    if s == .nat then some s!"(assert (>= {n} 0))" else none)
  let header := #[s!"(set-logic {logic})"] ++ decls ++ st.defs ++ nonneg
  let goalExpr :=
    if hyps.isEmpty then goal
    else s!"(=> {if hyps.size == 1 then hyps[0]! else "(and " ++ String.intercalate " " hyps.toList ++ ")"} {goal})"
  let main := String.intercalate "\n"
    (header ++ #[
      s!"; lean+smt query for {declName}: assert negation, UNSAT = goal holds",
      s!"(define-fun lean_goal () Bool {goalExpr})",
      "(assert (not lean_goal))",
      "(check-sat)",
      "(get-model)"]).toList ++ "\n"
  let mut obligations : Array (String × String) := #[]
  let mut seenGuards : Array String := #[]
  for (oname, guard) in st.obligations do
    if seenGuards.contains guard then continue
    seenGuards := seenGuards.push guard
    let hypAsserts := hyps.map (fun h => s!"(assert {h})")
    let text := String.intercalate "\n"
      (header ++ hypAsserts ++ #[
        s!"; obligation {oname} for {declName}: UNSAT = guard holds under hypotheses",
        s!"(assert (not {guard}))",
        "(check-sat)",
        "(get-model)"]).toList ++ "\n"
    obligations := obligations.push (oname, text)
  return { main, obligations }

end RatchetFormalLean.Xlate

open RatchetFormalLean.Xlate

/-- `#smt_query "queries/<name>" <theorem>` writes
`queries/<name>.smt2` plus one `queries/<name>.obl<i>.smt2`
per named obligation. Refusal is an elaboration error naming
the out-of-fragment construct. -/
syntax "#smt_query " str ident : command

elab_rules : command
  | `(#smt_query $path:str $name:ident) => do
    let declName ← resolveGlobalConstNoOverload name
    let q ← liftTermElabM (translateGoal declName)
    let base := path.getString
    liftIO do
      if let some parent := (System.FilePath.mk base).parent then
        IO.FS.createDirAll parent
      IO.FS.writeFile (base ++ ".smt2") q.main
      for i in [0:q.obligations.size] do
        IO.FS.writeFile s!"{base}.obl{i}.smt2" q.obligations[i]!.2
    logInfo s!"smt-translate {declName}: wrote {base}.smt2 ({q.obligations.size} obligation(s){if q.obligations.isEmpty then "" else ": " ++ String.intercalate ", " (q.obligations.map (·.1)).toList})"
