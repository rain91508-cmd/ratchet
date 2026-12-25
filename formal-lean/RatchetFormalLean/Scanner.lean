/-!
# Rust-scanner re-derivation (Tier 3)

Lean mirror of the elaborator summary scanner in
`crates/ratchet-formal/src/encode.rs` (`Scanner::scan_expr`,
`method_summary`, and the schedule-DAG derivation in
`encode`): census field kinds, abstract method/helper ASTs
(exactly the distinctions the Rust scanner makes), summary
scan with caller/plain/helper expansion at depth < 8,
slot-visibility resolution, next-RAW + vis + witness edge
derivation, cycle/ambiguity refusal checks, and
display-tie-break topological order.

The generated corpus modules
(`RatchetFormalLean/ScannerCorpus/*`, byte-compared against
regeneration) carry, per corpus component, the census,
method/helper ASTs, binds, actions, and order witnesses
serialized from the actual Rust scanner inputs, plus the
actual scanner outputs (summaries, slot vis, edges, order).
Each module proves by `decide` that `deriveAll` recomputes
exactly those outputs. A scanner change that alters a
summary or edge without regenerating (or a mirror change
that diverges) fails that theorem or the byte-compare.

Trust boundary, named: census field classification
(`parse_field`: field kind/vis/family/cap from Rust field
declarations and config specialization) and AST
serialization (`expr_ast`: syn -> abstract AST, preserving
exactly scanner distinctions, unhandled kinds as `other`)
are inputs. Everything downstream of census + AST —
summaries, slot vis, DAG edges, ambiguity/cycle refusal,
order — is recomputed here.
-/

namespace RatchetFormalLean.Scanner

inductive Vis where
  | bypass
  | pipe
deriving DecidableEq, Repr

inductive FieldKind where
  | state
  | pending
  | batch
  | next
  | caller
  | plain
  | probe
  | ghost
deriving DecidableEq, Repr

structure CensusField where
  name : String
  kind : FieldKind
  vis : Option Vis
  family : Option Nat
  cap : Option Nat
deriving DecidableEq, Repr

inductive Elem where
  | whole
  | index (n : Nat)
  | family
  | dynamic
deriving DecidableEq, Repr

def Elem.overlaps : Elem → Elem → Bool
  | .index a, .index b => a == b
  | _, _ => true

def Elem.resolve (e : Elem) (familyIdx : Option Nat) : Elem :=
  match e, familyIdx with
  | .family, some i => .index i
  | .family, none => .whole
  | e, _ => e

inductive Op where
  | set
  | consume
  | payloadWrite
  | validTest
  | peek
  | consumedTest
  | controlTest
  | nextWrite
  | nextRead
  | nextTake
deriving DecidableEq, Repr

/-- Observable unordered pair test, mirroring `Op::observable`. -/
def Op.observable (a b : Op) (isBatch : Bool) : Bool :=
  match a, b with
  | .set, _ => true
  | _, .set => true
  | .payloadWrite, .peek => true
  | .peek, .payloadWrite => true
  | .payloadWrite, .payloadWrite => true
  | .payloadWrite, .consume => true
  | .consume, .payloadWrite => true
  | .consume, .consumedTest => true
  | .consumedTest, .consume => true
  | .consume, .controlTest => true
  | .controlTest, .consume => true
  | .consume, .peek => isBatch
  | .peek, .consume => isBatch
  | _, _ => false

structure Touch where
  field : String
  elem : Elem
  op : Op
deriving DecidableEq, Repr

structure Summary where
  touches : List Touch
  stateReads : List String
  stateWrites : List String
deriving DecidableEq, Repr

def Summary.empty : Summary := ⟨[], [], []⟩

def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x < y then x :: y :: ys
      else y :: insertSorted x ys

def Summary.addTouch (s : Summary) (t : Touch) : Summary :=
  if s.touches.contains t then s
  else { s with touches := s.touches ++ [t] }

def Summary.addRead (s : Summary) (f : String) : Summary :=
  { s with stateReads := insertSorted f s.stateReads }

def Summary.addWrite (s : Summary) (f : String) : Summary :=
  { s with stateWrites := insertSorted f s.stateWrites }

def Summary.extend (s o : Summary) : Summary :=
  let s := o.touches.foldl Summary.addTouch s
  let s := o.stateReads.foldl Summary.addRead s
  o.stateWrites.foldl Summary.addWrite s

def Summary.resolved (s : Summary) (familyIdx : Option Nat) : Summary :=
  { s with
    touches := s.touches.map fun t => { t with elem := t.elem.resolve familyIdx } }

/-- Abstract AST, binary-encoded as a single inductive so
the scan is structural recursion and kernel-reducible
(corpus `decide` theorems evaluate; mutual/nested
inductives compile through well-founded recursion and do
not). Lists are `cons`/`nil` chains; statement and arm
nodes are constructors; `noneE`/`someE` encode options.
The Rust serializer (`expr_ast`) distinguishes exactly
these shapes; the generator emits this encoding. -/
inductive Expr where
  | methodCall (method : String) (receiver args : Expr)
  | call (fname : Option String) (args : Expr)
  | field (base : Expr) (member : String)
  | index (base index : Expr)
  | assign (left right : Expr)
  | binary (compoundAssign : Bool) (left right : Expr)
  | ifE (cond thenBlock elseBranch : Expr)
  | matchE (scrut arms : Expr)
  | arm (pattern : String) (guard body : Expr)
  | whileE (cond body : Expr)
  | forLoop (expr body : Expr)
  | loopE (body : Expr)
  | block (body : Expr)
  | paren (expr : Expr)
  | group (expr : Expr)
  | unary (deref : Bool) (expr : Expr)
  | cast (expr : Expr)
  | reference (expr : Expr)
  | returnE (expr : Expr)
  | tuple (elems : Expr)
  | array (elems : Expr)
  | repeat (expr len : Expr)
  | structE (fields rest : Expr)
  | range (start end_ : Expr)
  | letE (expr : Expr)
  | macroE (name : String) (args : Expr)
  | path (name : String) (single : Bool)
  | litInt (n : Nat)
  | other
  | cons (head tail : Expr)
  | nil
  | stmtLocal (init diverge : Expr)
  | stmtExpr (expr : Expr)
  | stmtMacro (name : String) (args : Expr)
  | stmtOther
  | someE (expr : Expr)
  | noneE


inductive MethodKind where
  | callee
  | once
  | commit
  | plain
deriving DecidableEq, Repr

structure Method where
  name : String
  kind : MethodKind
  vis : Option Vis
  family : Bool
  familyParam : Option String
  usable : Bool
  guard : Expr
  block : Expr

structure Helper where
  name : String
  args : List String
  block : Expr

structure Ctx where
  fields : List CensusField
  methods : List Method
  helpers : List Helper
  binds : List (String × String)
  familyParam : Option String
  paramField : List (String × String)

def Ctx.fieldKind (ctx : Ctx) (name : String) : Option FieldKind :=
  (ctx.fields.find? fun f => f.name == name).map CensusField.kind

def Ctx.isBatch (ctx : Ctx) (name : String) : Bool :=
  ctx.fieldKind name == some .batch

/-- Receiver place, mirroring `Scanner::place`. -/
def place (ctx : Ctx) : Expr → Option (String × Elem)
  | .field (.path "self" true) member => some (member, .whole)
  | .index base idx =>
      match place ctx base with
      | none => none
      | some (field, _) =>
          let elem := match idx with
            | .litInt i => Elem.index i
            | .path id _ =>
                if some id == ctx.familyParam then .family else .dynamic
            | _ => .dynamic
          some (field, elem)
  | .path id _ => (ctx.paramField.lookup id).map fun f => (f, .whole)
  | .paren e => place ctx e
  | .group e => place ctx e
  | .reference e => place ctx e
  | .unary true e => place ctx e
  | _ => none

def pendingOp : String → Option Op
  | "set" => some .set
  | "consume" => some .consume
  | "try_consume" => some .consume
  | "peek" => some .peek
  | "peek_mut" => some .payloadWrite
  | "valid" => some .validTest
  | "consumed" => some .consumedTest
  | _ => none

def batchOp : String → Option Op
  | "push" => some .set
  | "drain" => some .consume
  | "clear" => some .consume
  | "len" => some .controlTest
  | "is_empty" => some .controlTest
  | "is_full" => some .controlTest
  | "capacity" => some .controlTest
  | "as_slice" => some .peek
  | "iter" => some .peek
  | _ => none

def nextOp : String → Option Op
  | "set" => some .nextWrite
  | "valid" => some .nextRead
  | "peek" => some .nextRead
  | "take" => some .nextTake
  | _ => none


/-- Decode a `cons`/`nil` chain to a list (helper argument
places, in argument order). -/
def exprList : Expr → List Expr
  | .cons head tail => head :: exprList tail
  | _ => []

/-- Expansion callbacks for one fuel level: caller/plain/
helper body scans at the next lower fuel. Separating the
structural inner scan from fuel recursion keeps `scanExpr`
kernel-reducible, so corpus `decide` theorems evaluate. -/
structure Expand where
  caller : Ctx → Method → Summary
  plain : Ctx → Method → Summary
  helper : Ctx → Helper → Summary

def Expand.none : Expand where
  caller := fun _ _ => Summary.empty
  plain := fun _ _ => Summary.empty
  helper := fun _ _ => Summary.empty

/-- Structural inner scan over the binary AST encoding.
List nodes (`cons`/`nil`), statement nodes, arm nodes, and
option nodes are scanned in place; the traversal order and
touch insertion order mirror `Scanner::scan_expr`. -/
def scanInner (ex : Expand) (ctx : Ctx) : Expr → Summary
  | .methodCall mname receiver args =>
      let s0 : Summary :=
        match place ctx receiver with
        | some (field, elem) =>
            match ctx.fieldKind field with
            | some .pending =>
                match pendingOp mname with
                | some op => Summary.empty.addTouch ⟨field, elem, op⟩
                | none => Summary.empty
            | some .batch =>
                match batchOp mname with
                | some op => Summary.empty.addTouch ⟨field, elem, op⟩
                | none => Summary.empty
            | some .next =>
                match nextOp mname with
                | some op => Summary.empty.addTouch ⟨field, elem, op⟩
                | none => Summary.empty
            | some .state =>
                if mname == "set" then Summary.empty.addWrite field
                else Summary.empty.addRead field
            | some .caller =>
                match ctx.binds.lookup field with
                | none => Summary.empty
                | some calleeName =>
                    match ctx.methods.find? fun m => m.name == calleeName with
                    | none => Summary.empty
                    | some m => ex.caller ctx m
            | _ => Summary.empty
        | none => Summary.empty
      let s1 : Summary :=
        match receiver with
        | .path "self" true =>
            match ctx.methods.find? fun m =>
                m.name == mname && m.kind == .plain && m.usable with
            | some m => s0.extend (ex.plain ctx m)
            | none => s0
        | _ => s0
      (s1.extend (scanInner ex ctx receiver)).extend
        (scanInner ex ctx args)
  | .call fname args =>
      let s0 : Summary :=
        match fname with
        | some fname =>
            match ctx.helpers.find? fun h => h.name == fname with
            | none => Summary.empty
            | some h =>
                let paramField : List (String × String) :=
                  (exprList args).zip h.args |>.filterMap fun (a, pname) =>
                    (place ctx a).map fun (field, _) => (pname, field)
                ex.helper { ctx with paramField := paramField } h
        | none => Summary.empty
      s0.extend (scanInner ex ctx args)
  | .field base member =>
      match place ctx (.field base member) with
      | some (field, _) =>
          match ctx.fieldKind field with
          | some .state => Summary.empty.addRead field
          | _ => Summary.empty
      | none => scanInner ex ctx base
  | .index base idx =>
      match place ctx (.index base idx) with
      | some (field, elem) =>
          let s0 := match ctx.fieldKind field with
            | some .batch => Summary.empty.addTouch ⟨field, elem, .peek⟩
            | some .state => Summary.empty.addRead field
            | _ => Summary.empty
          s0.extend (scanInner ex ctx idx)
      | none => (scanInner ex ctx base).extend (scanInner ex ctx idx)
  | .assign left right =>
      let s0 := match place ctx left with
        | some (field, elem) =>
            match ctx.fieldKind field with
            | some .pending => Summary.empty.addTouch ⟨field, elem, .set⟩
            | some .next => Summary.empty.addTouch ⟨field, elem, .nextWrite⟩
            | some .state => Summary.empty.addWrite field
            | _ => Summary.empty
        | none => scanInner ex ctx left
      s0.extend (scanInner ex ctx right)
  | .binary compound left right =>
      let s0 := if compound then
          match place ctx left with
          | some (field, _) =>
              if ctx.fieldKind field == some .state
              then Summary.empty.addWrite field else Summary.empty
          | none => Summary.empty
        else Summary.empty
      (s0.extend (scanInner ex ctx left)).extend (scanInner ex ctx right)
  | .ifE cond thenBlock elseBranch =>
      ((scanInner ex ctx cond).extend (scanInner ex ctx thenBlock)).extend
        (scanInner ex ctx elseBranch)
  | .matchE scrut arms =>
      (scanInner ex ctx scrut).extend (scanInner ex ctx arms)
  | .arm _ guard body =>
      (scanInner ex ctx guard).extend (scanInner ex ctx body)
  | .whileE cond body =>
      (scanInner ex ctx cond).extend (scanInner ex ctx body)
  | .forLoop expr body =>
      (scanInner ex ctx expr).extend (scanInner ex ctx body)
  | .loopE body => scanInner ex ctx body
  | .block body => scanInner ex ctx body
  | .paren e => scanInner ex ctx e
  | .group e => scanInner ex ctx e
  | .unary _ e => scanInner ex ctx e
  | .cast e => scanInner ex ctx e
  | .reference e => scanInner ex ctx e
  | .returnE e => scanInner ex ctx e
  | .tuple elems => scanInner ex ctx elems
  | .array elems => scanInner ex ctx elems
  | .repeat expr len =>
      (scanInner ex ctx expr).extend (scanInner ex ctx len)
  | .structE fields rest =>
      (scanInner ex ctx fields).extend (scanInner ex ctx rest)
  | .range start end_ =>
      (scanInner ex ctx start).extend (scanInner ex ctx end_)
  | .letE e => scanInner ex ctx e
  | .macroE name args =>
      if name == "ghost" then Summary.empty
      else scanInner ex ctx args
  | .path _ _ => Summary.empty
  | .litInt _ => Summary.empty
  | .other => Summary.empty
  | .cons head tail =>
      (scanInner ex ctx head).extend (scanInner ex ctx tail)
  | .nil => Summary.empty
  | .stmtLocal init diverge =>
      (scanInner ex ctx init).extend (scanInner ex ctx diverge)
  | .stmtExpr e => scanInner ex ctx e
  | .stmtMacro name args =>
      if name == "ghost" then Summary.empty else scanInner ex ctx args
  | .stmtOther => Summary.empty
  | .someE e => scanInner ex ctx e
  | .noneE => Summary.empty

mutual

/-- Summary scan. `fuel` is `8 - depth`: caller/plain/helper
expansion happens exactly when the Rust scanner depth < 8,
at depth + 1. -/
def scanExpr : Nat → Ctx → Expr → Summary
  | 0, ctx, e => scanInner Expand.none ctx e
  | fuel + 1, ctx, e =>
      scanInner
        { caller := fun ctx m =>
            (scanExpr fuel ctx m.guard).extend
              (scanExpr fuel ctx m.block)
          plain := fun ctx m => scanExpr fuel ctx m.block
          helper := fun ctx h => scanExpr fuel ctx h.block }
        ctx e

end


/-- `method_summary`: guard then block, depth 0. -/
def methodSummary (ctx : Ctx) (m : Method) : Summary :=
  let ctx := { ctx with familyParam := m.familyParam, paramField := [] }
  (scanExpr 8 ctx m.guard).extend (scanExpr 8 ctx m.block)


/-- Stable insertion sort. `List.mergeSort` is
well-founded recursion and does not kernel-reduce, which
would block corpus `decide` theorems. -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
      if le x y && !(le y x) then x :: y :: ys
      else y :: insertBy le x ys

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

structure ActionInput where
  method : String
  display : String
  kind : MethodKind
  familyIdx : Option Nat
  site : Nat
deriving DecidableEq, Repr

/-- Slot-vis resolution: field vis, then callee-method vis
sources, then action vis sources; conflicting set vis is
a refusal (`none`), mirroring `encode`. Result sorted by
field (BTreeMap order). -/
def resolveSlotVis (ctx : Ctx) (actions : List ActionInput)
    (summaries : List Summary) : Option (List (String × Vis)) :=
  let initial : List (String × Vis) := ctx.fields.filterMap fun f =>
    match f.kind, f.vis with
    | .pending, some v => some (f.name, v)
    | .batch, some v => some (f.name, v)
    | _, _ => none
  let calleeSources : List (Option Vis × Summary) :=
    (ctx.methods.filter fun m => m.kind == .callee).map fun m =>
      (m.vis, methodSummary ctx m)
  let actionSources : List (Option Vis × Summary) :=
    (actions.zip summaries).map fun (a, s) =>
      ((ctx.methods.find? fun m => m.name == a.method).bind Method.vis, s)
  let step (acc : Option (List (String × Vis)))
      (src : Option Vis × Summary) : Option (List (String × Vis)) :=
    match acc, src.1 with
    | none, _ => none
    | some m, none => some m
    | some m, some v =>
        src.2.touches.foldl (fun acc t =>
          match acc with
          | none => none
          | some m =>
              if t.op != .set then some m
              else match m.lookup t.field with
                | some existing =>
                    if existing == v then some m else none
                | none => some (m ++ [(t.field, v)]))
          (some m)
  ((calleeSources ++ actionSources).foldl step (some initial)).map
    fun m => sortBy (fun a b => a.1 <= b.1) m

/-- Edge derivation: next RAW + vis-generated + witnesses,
sorted dedup (BTreeSet order). Witness naming a missing
action is a refusal (`none`). -/
def deriveEdges (actions : List ActionInput) (summaries : List Summary)
    (slotVis : List (String × Vis))
    (orderBefore : List (String × String)) :
    Option (List (Nat × Nat)) :=
  let n := actions.length
  let idx := List.range n
  let nextEdges : List (Nat × Nat) := idx.flatMap fun i =>
    (summaries.getD i Summary.empty).touches.flatMap fun t =>
      if t.op == .nextWrite then
        idx.filterMap fun j =>
          if (summaries.getD j Summary.empty).touches.any fun t2 =>
              t2.field == t.field && t2.elem.overlaps t.elem &&
                (t2.op == .nextRead || t2.op == .nextTake)
          then some (i, j) else none
      else if t.op == .nextTake then
        idx.filterMap fun j =>
          if (summaries.getD j Summary.empty).touches.any fun t2 =>
              t2.field == t.field && t2.elem.overlaps t.elem &&
                t2.op == .nextRead
          then some (j, i) else none
      else []
  let visEdges : List (Nat × Nat) := slotVis.flatMap fun (field, vis) =>
    idx.flatMap fun s =>
      let setterElems := (summaries.getD s Summary.empty).touches.filterMap
        fun t => if t.field == field && t.op == .set then some t.elem else none
      if setterElems.isEmpty then []
      else idx.filterMap fun o =>
        if o == s then none
        else if (summaries.getD o Summary.empty).touches.any fun t =>
            t.field == field &&
              !(t.op == .nextWrite || t.op == .nextRead || t.op == .nextTake) &&
              setterElems.any fun se => se.overlaps t.elem
        then some (match vis with | .bypass => (s, o) | .pipe => (o, s))
        else none
  let witnessEdges : Option (List (Nat × Nat)) :=
    orderBefore.foldl (fun acc (aName, bName) =>
      match acc with
      | none => none
      | some es =>
          let aNodes := idx.filter fun i =>
            (actions.getD i ⟨"", "", .callee, none, 0⟩).method == aName
          let bNodes := idx.filter fun i =>
            (actions.getD i ⟨"", "", .callee, none, 0⟩).method == bName
          if aNodes.isEmpty || bNodes.isEmpty then none
          else some (es ++ aNodes.flatMap fun a => bNodes.map fun b => (a, b)))
      (some [])
  witnessEdges.map fun we =>
    let sorted := sortBy
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 <= b.2))
      ((nextEdges ++ visEdges ++ we).filter fun e => e.1 != e.2)
    sorted.foldl (fun acc e =>
      if acc.contains e then acc else acc ++ [e]) []

/-- Reachability closure (Floyd-Warshall over lists). -/
def reachable (n : Nat) (edges : List (Nat × Nat)) : Nat → Nat → Bool :=
  let step (reach : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) :=
    reach ++ (reach.filterMap fun (i, kk) =>
      if kk == k then
        some ((reach.filterMap fun (kk2, j) =>
          if kk2 == k then some (i, j) else none))
      else none).flatten
  let closure := (List.range n).foldl step edges
  fun i j => closure.contains (i, j)

/-- Cycle + ambiguity refusal check, mirroring `encode`:
no reachable self-loop, and every unordered pair has no
observable touch pair on a shared slot. -/
def checkDag (ctx : Ctx) (summaries : List Summary)
    (edges : List (Nat × Nat)) : Bool :=
  let n := summaries.length
  let reach := reachable n edges
  let idx := List.range n
  idx.all (fun i => !(reach i i)) &&
  idx.all fun i => idx.all fun j =>
    if i < j && !(reach i j) && !(reach j i) then
      (summaries.getD i Summary.empty).touches.all fun t1 =>
        (summaries.getD j Summary.empty).touches.all fun t2 =>
          !(t1.field == t2.field && t1.elem.overlaps t2.elem &&
            t1.op.observable t2.op (ctx.isBatch t1.field))
    else true

/-- Topological order, smallest display first among ready
actions (the encoder tie-break). -/
def deriveOrder (actions : List ActionInput)
    (edges : List (Nat × Nat)) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | 0, done => done
    | fuel + 1, done =>
        if done.length == actions.length then done
        else
          let ready := (List.range actions.length).filter fun i =>
            !(done.contains i) &&
              !(edges.any fun e => e.2 == i && !(done.contains e.1))
          let ready := sortBy (fun a b =>
            (actions.getD a ⟨"", "", .callee, none, 0⟩).display <=
              (actions.getD b ⟨"", "", .callee, none, 0⟩).display) ready
          match ready with
          | [] => done
          | next :: _ => go fuel (done ++ [next])
  go actions.length []

structure Derivation where
  summaries : List Summary
  slotVis : List (String × Vis)
  edges : List (Nat × Nat)
  order : List Nat
deriving DecidableEq, Repr

/-- Full derivation from census + ASTs + actions. `none`
is a named refusal in the Rust scanner (vis conflict,
missing witness action, cycle, ambiguous order). -/
def deriveAll (fields : List CensusField) (methods : List Method)
    (helpers : List Helper) (binds : List (String × String))
    (actions : List ActionInput)
    (orderBefore : List (String × String)) : Option Derivation := do
  let ctx : Ctx := ⟨fields, methods, helpers, binds, none, []⟩
  let summaries ← actions.mapM fun a => do
    let m ← methods.find? fun m => m.name == a.method
    return (methodSummary ctx m).resolved a.familyIdx
  let slotVis ← resolveSlotVis ctx actions summaries
  let edges ← deriveEdges actions summaries slotVis orderBefore
  if checkDag ctx summaries edges then
    return ⟨summaries, slotVis, edges, deriveOrder actions edges⟩
  else
    none

/-! ## Mutation-control fixtures

The two historical scanner gaps, as theorems: caller calls
inside `assert!(...)` carry schedule touches (macro scan),
and match arms after a bare-`None` arm are scanned
(pattern does not gate arm scanning). -/

def fixtureCtx : Ctx where
  fields := [
    ⟨"req", .caller, none, none, none⟩,
    ⟨"slot", .pending, some .bypass, none, none⟩,
    ⟨"cnt", .state, none, none, none⟩
  ]
  methods := [
    ⟨"set_slot", .callee, some .bypass, false, none, true, .noneE,
      .cons (.stmtExpr (.methodCall "set"
        (.field (.path "self" true) "slot") .nil)) .nil⟩
  ]
  helpers := []
  binds := [("req", "set_slot")]
  familyParam := none
  paramField := []

/-- Macro shape: `assert!(self.req.call(..))` — the bound
caller call inside the macro contributes the callee set
touch. A scanner that drops macro tokens derives no touch
and no vis edge; the mirror must not. -/
theorem macro_caller_call_touch :
    (scanExpr 8 fixtureCtx
      (.macroE "assert"
        (.cons (.methodCall "call" (.field (.path "self" true) "req") .nil)
          .nil))).touches
      = [⟨"slot", .whole, .set⟩] := by decide

/-- Ghost shape: `ghost!(self.cnt = ..)` carries no touches. -/
theorem ghost_macro_no_touch :
    scanExpr 8 fixtureCtx
      (.macroE "ghost"
        (.cons (.assign (.field (.path "self" true) "cnt") .other) .nil))
      = Summary.empty := by decide

/-- Bare-`None` shape: match with bare-ident `None` first
arm — the later arm is scanned. -/
theorem bare_none_later_arm_touch :
    (scanExpr 8 fixtureCtx
      (.matchE (.path "x" true)
        (.cons (.arm "bare-ident:None" .noneE .other)
          (.cons (.arm "tuple-struct:Some" .noneE
            (.methodCall "set" (.field (.path "self" true) "slot") .nil))
            .nil)))).touches
      = [⟨"slot", .whole, .set⟩] := by decide

/-- Ambiguity check soundness, in check form: a passing
`checkDag` has no observable unordered touch pair. -/
theorem checkDag_no_observable_unordered (ctx : Ctx)
    (summaries : List Summary) (edges : List (Nat × Nat))
    (h : checkDag ctx summaries edges = true)
    (i j : Nat) (hi : i < summaries.length) (hj : j < summaries.length)
    (hij : i < j)
    (hreach : reachable summaries.length edges i j = false)
    (hreach' : reachable summaries.length edges j i = false)
    (t1 t2 : Touch)
    (ht1 : t1 ∈ (summaries.getD i Summary.empty).touches)
    (ht2 : t2 ∈ (summaries.getD j Summary.empty).touches) :
    !(t1.field == t2.field && t1.elem.overlaps t2.elem &&
      t1.op.observable t2.op (ctx.isBatch t1.field)) = true := by
  unfold checkDag at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hpair := h.2 i (List.mem_range.mpr hi)
  have hpair := hpair j (List.mem_range.mpr hj)
  have hcond : (decide (i < j) && !(reachable summaries.length edges i j) &&
      !(reachable summaries.length edges j i)) = true := by
    simp [hij, hreach, hreach']
  rw [ite_eq_left] at hpair
  · exact List.all_eq_true.mp ((List.all_eq_true.mp hpair) t1 ht1) t2 ht2
  · exact of_decide_eq_true hcond

end RatchetFormalLean.Scanner
