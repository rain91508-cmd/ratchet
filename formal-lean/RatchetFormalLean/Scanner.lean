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

Census/AST trust closure (2026-12-25): the raw field
declarations (attributes, type shape, config context) and
raw syn expression/statement/pattern shapes are also
serialized, and `classifyField` / `abstractRaw` below
recompute the census kind/vis/family/cap (`parse_field`)
and the abstract AST (`expr_ast`) from them; each corpus
module proves `checkRaw` against the actual census and
ASTs. Syn-parsing trust closure (2026-12-25): token rendering
is re-derived for every predicate classification and
metadata derivation actually consume (`renderTy` /
`renderTokens` agreement in `checkRaw`), method metadata
(kind/vis/family/family-param/guard-presence/usable) is
re-derived from raw attributes and signature resolve
outcomes, and the helper closure selection is re-derived
from the method call graph against the full world-fn
inventory. Syn parsing itself (source text to raw shapes,
macro token re-parse outcome) is differential-gated
against rustc's own AST in the Rust suite
(`tests/tier3_syn_parse.rs`). Remaining boundary, named:
type-resolution success (payload types, the resolve-ok
flags) and hierarchy bind resolution are inputs.
Everything downstream of the raw shapes — classification,
abstraction, metadata, closure, summaries, slot vis, DAG
edges, ambiguity/cycle refusal, order — is recomputed
here.
-/

namespace RatchetFormalLean.Scanner

set_option maxRecDepth 10000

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
deriving DecidableEq, Repr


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
deriving DecidableEq, Repr

structure Helper where
  name : String
  args : List String
  block : Expr
deriving DecidableEq, Repr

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

/-! ## Census/AST re-derivation (raw shapes)

Raw syn shapes transcribed variant-for-variant by the Rust
encoder (`raw_expr`/`raw_field_decl` in `encode.rs`).
`abstractRaw` mirrors `expr_ast`/`stmt_ast`/`pattern_class`
decisions; `classifyField` mirrors `parse_field` census
classification (kind/vis/family/cap) including its shape
refusals. Binary encoding as with `Expr`, so `decide`
evaluates. -/

inductive Raw where
  | methodCall (method : String) (receiver args : Raw)
  | call (func args : Raw)
  | field (base : Raw) (member : String) (named : Bool)
  | index (base idx : Raw)
  | assign (left right : Raw)
  | binary (op : String) (left right : Raw)
  | ifE (cond thenBlock elseBranch : Raw)
  | matchE (scrut arms : Raw)
  | arm (pat guard body : Raw)
  | patIdent (name : String)
  | patPath (segments : Raw)
  | patTupleStruct (segments : Raw)
  | patStruct (segments : Raw)
  | patWild
  | patOr
  | patOther (kind : String)
  | whileE (cond body : Raw)
  | forLoop (expr body : Raw)
  | loopE (body : Raw)
  | block (body : Raw)
  | paren (expr : Raw)
  | group (expr : Raw)
  | unary (op : String) (expr : Raw)
  | cast (expr : Raw)
  | reference (expr : Raw)
  | returnE (expr : Raw)
  | tuple (elems : Raw)
  | array (elems : Raw)
  | repeat (expr len : Raw)
  | structE (fields rest : Raw)
  | structField (name : Option String) (expr : Raw)
  | range (start end_ : Raw)
  | letE (expr : Raw)
  | macroE (name : String) (outcome : Raw)
  | macroSingle (expr : Raw)
  | macroList (args : Raw)
  | macroNone
  | path (segments : Raw) (qself : Bool)
  | seg (name : String)
  | lit (kind text : String)
  | other (kind : String)
  | cons (head tail : Raw)
  | nil
  | stmtLocal (init diverge : Raw)
  | stmtExpr (expr : Raw)
  | stmtMacro (name : String) (outcome : Raw)
  | stmtOther (kind : String)
  | someR (expr : Raw)
  | noneR
deriving DecidableEq, Repr

def lastSeg : Raw → String
  | .cons (.seg n) .nil => n
  | .cons _ tail => lastSeg tail
  | _ => ""

def segCount : Raw → Nat
  | .cons _ tail => segCount tail + 1
  | _ => 0

/-- `pattern_class`: recorded, never gates arm scanning. -/
def patClass : Raw → String
  | .patIdent n => "bare-ident:" ++ n
  | .patPath segs => "path:" ++ lastSeg segs
  | .patTupleStruct segs => "tuple-struct:" ++ lastSeg segs
  | .patStruct segs => "struct:" ++ lastSeg segs
  | .patWild => "wild"
  | .patOr => "or"
  | _ => "other"

def isPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixChars as bs

/-- `LitInt` parse to `usize` as syn `base10_parse` does:
decimal or `0x`/`0o`/`0b` radix digits (underscores
ignored), optional alphabetic suffix, value below 2^64;
anything else is `other` in `expr_ast`. -/
def digitValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' <= c && c <= 'F' then c.toNat - 'A'.toNat + 10
  else 16

def litIntValue (text : String) : Option Nat :=
  let chars := text.toList.filter fun c => c != '_'
  let (radix, body) :=
    if isPrefixChars "0x".toList chars then (16, chars.drop 2)
    else if isPrefixChars "0o".toList chars then (8, chars.drop 2)
    else if isPrefixChars "0b".toList chars then (2, chars.drop 2)
    else (10, chars)
  let digits := body.takeWhile fun c => digitValue c < radix
  if digits.isEmpty then
    none
  else
    let rest := body.drop digits.length
    if rest.all (fun c => c.isAlpha || c.isDigit) &&
        (rest.isEmpty || (rest.head?.map Char.isAlpha).getD false) then
      let v := digits.foldl (fun a c => a * radix + digitValue c) 0
      if v < 18446744073709551616 then some v else none
    else
      none

def compoundAssignOps : List String :=
  ["AddAssign", "SubAssign", "MulAssign", "BitAndAssign",
   "BitOrAssign", "BitXorAssign", "ShlAssign", "ShrAssign"]

/-- `expr_ast` / `stmt_ast` / `macro_args_ast` decisions:
which syn variants map to which abstract shapes, the
compound-assign operator set, path last-segment +
single-segment flag, literal-int parse, struct field
names dropped, macro parse outcome selection, unhandled
variants to `other`. -/
def abstractRaw : Raw → Expr
  | .methodCall m receiver args =>
      .methodCall m (abstractRaw receiver) (abstractRaw args)
  | .call func args =>
      let fname := match func with
        | .path segs _ => some (lastSeg segs)
        | _ => none
      .call fname (abstractRaw args)
  | .field base member _ => .field (abstractRaw base) member
  | .index base idx => .index (abstractRaw base) (abstractRaw idx)
  | .assign left right => .assign (abstractRaw left) (abstractRaw right)
  | .binary op left right =>
      .binary (compoundAssignOps.contains op)
        (abstractRaw left) (abstractRaw right)
  | .ifE cond thenBlock elseBranch =>
      .ifE (abstractRaw cond) (abstractRaw thenBlock)
        (abstractRaw elseBranch)
  | .matchE scrut arms =>
      .matchE (abstractRaw scrut) (abstractRaw arms)
  | .arm pat guard body =>
      .arm (patClass pat) (abstractRaw guard) (abstractRaw body)
  | .patIdent _ => .other
  | .patPath _ => .other
  | .patTupleStruct _ => .other
  | .patStruct _ => .other
  | .patWild => .other
  | .patOr => .other
  | .patOther _ => .other
  | .whileE cond body => .whileE (abstractRaw cond) (abstractRaw body)
  | .forLoop expr body => .forLoop (abstractRaw expr) (abstractRaw body)
  | .loopE body => .loopE (abstractRaw body)
  | .block body => .block (abstractRaw body)
  | .paren e => .paren (abstractRaw e)
  | .group e => .group (abstractRaw e)
  | .unary op e => .unary (op == "Deref") (abstractRaw e)
  | .cast e => .cast (abstractRaw e)
  | .reference e => .reference (abstractRaw e)
  | .returnE e => .returnE (abstractRaw e)
  | .tuple elems => .tuple (abstractRaw elems)
  | .array elems => .array (abstractRaw elems)
  | .repeat expr len => .repeat (abstractRaw expr) (abstractRaw len)
  | .structE fields rest =>
      .structE (abstractRaw fields) (abstractRaw rest)
  | .structField _ e => abstractRaw e
  | .range start end_ => .range (abstractRaw start) (abstractRaw end_)
  | .letE e => .letE (abstractRaw e)
  | .macroE name outcome => .macroE name (abstractRaw outcome)
  | .macroSingle e => .cons (abstractRaw e) .nil
  | .macroList args => abstractRaw args
  | .macroNone => .nil
  | .path segs qself =>
      .path (lastSeg segs) (segCount segs == 1 && !qself)
  | .seg _ => .other
  | .lit kind text =>
      if kind == "int" then
        match litIntValue text with
        | some n => .litInt n
        | none => .other
      else
        .other
  | .other _ => .other
  | .cons head tail => .cons (abstractRaw head) (abstractRaw tail)
  | .nil => .nil
  | .stmtLocal init diverge =>
      .stmtLocal (abstractRaw init) (abstractRaw diverge)
  | .stmtExpr e => .stmtExpr (abstractRaw e)
  | .stmtMacro name outcome => .stmtMacro name (abstractRaw outcome)
  | .stmtOther _ => .stmtOther
  | .someR e => .someE (abstractRaw e)
  | .noneR => .noneE

inductive RawToken where
  | ident (name : String)
  | punct (c : Char)
  | literal (text : String)
  | group (delim : String) (tokens : List RawToken)

structure RawAttr where
  segments : List String
  metaKind : String
  tokens : List RawToken
  tokensText : String

mutual

inductive RawTy where
  | path (segments : List String) (args : List RawArg)
  | array (elem : RawTy) (len : Raw)
  | tuple (elems : List RawTy)
  | reference (elem : RawTy)
  | paren (elem : RawTy)
  | group (elem : RawTy)
  | other (kind : String)

inductive RawArg where
  | typeArg (ty : RawTy)
  | constArg (expr : Raw)
  | otherArg (kind : String)

end

structure RawFieldDecl where
  name : String
  attrs : List RawAttr
  ty : RawTy
  tyText : String
  configValue : Bool
  fieldLen : Option Nat
  substConsts : List (String × Int)

structure ConstEnv where
  cfgConsts : List (String × Int)
  cfgBools : List (String × Bool)
  worldConsts : List (String × Raw)

/-- Substring test over char lists (`String.splitOn` does
not kernel-reduce, which would block corpus `decide`). -/
def containsSub (s sub : String) : Bool :=
  let subChars := sub.toList
  let rec go : List Char → Bool
    | [] => subChars.isEmpty
    | c :: cs => isPrefixChars subChars (c :: cs) || go cs
  go s.toList

def attrName (a : RawAttr) : String :=
  a.segments.getLast?.getD ""

def hasEqToken (tokens : List RawToken) : Bool :=
  tokens.any fun t => match t with
    | .punct '=' => true
    | _ => false

/-- `parse_vis_tokens`: `bypass` substring wins over
`pipe`, wherever they appear in the token text. -/
def parseVisText (text : String) : Option Vis :=
  if containsSub text "bypass" then some .bypass
  else if containsSub text "pipe" then some .pipe
  else none

/-- Attribute fold of `parse_field`: last class attribute
wins; `pending` list tokens set vis (a non-list `pending`
leaves earlier vis); a top-level `=` in `state`/`ghost`
list tokens records a default (its expression parse is
syn parsing, the named boundary). -/
def classStep (st : String × Option Vis × Bool) (a : RawAttr) :
    String × Option Vis × Bool :=
  match attrName a with
  | "state" =>
      ("state", st.2.1,
        st.2.2 || (a.metaKind == "list" && hasEqToken a.tokens))
  | "pending" =>
      ("pending",
        if a.metaKind == "list" then parseVisText a.tokensText else st.2.1,
        st.2.2)
  | "next" => ("next", st.2.1, st.2.2)
  | "caller" => ("caller", st.2.1, st.2.2)
  | "ghost" =>
      ("ghost", st.2.1,
        st.2.2 || (a.metaKind == "list" && hasEqToken a.tokens))
  | "probe" => ("probe", st.2.1, st.2.2)
  | _ => st

/-- `generic_parts`: last path segment, type arguments,
const arguments (including the uppercase single-segment
type-path const shape, `PendingBatch<T, MAX>`). -/
def genericParts : RawTy → Option (String × List RawTy × List Raw)
  | .path segments args =>
      segments.getLast?.map fun outer =>
        let tys := args.filterMap fun a => match a with
          | .typeArg t => some t
          | _ => none
        let consts := args.foldl (fun acc a => match a with
          | .constArg e => acc ++ [e]
          | .typeArg (.path [id] _) =>
              if id.length > 1 &&
                  id.toList.all (fun c =>
                    c.isUpper || c.isDigit || c == '_') then
                acc ++ [.path (.cons (.seg id) .nil) false]
              else acc
          | _ => acc) []
        (outer, tys, consts)
  | _ => none

def asUsize (i : Int) : Nat :=
  (i % 18446744073709551616).toNat

def intBitwise (f : Nat → Nat → Nat) (a b : Int) : Int :=
  let v := f (asUsize a) (asUsize b)
  if v >= 9223372036854775808 then
    (v : Int) - 18446744073709551616
  else
    (v : Int)

/-- `const_eval_int`: literals, const lookup
(subst, then config, then bool config, then world const
recursion), paren/group/cast, negation/not, binary
arithmetic/comparison/logic. Division/remainder by zero
refuse (`none`); the Rust remainder path panics instead,
which no corpus or fixture exercises. -/
def constEval (env : ConstEnv) (subst : List (String × Int)) :
    Nat → Raw → Option Int
  | 0, _ => none
  | _ + 1, .lit kind text =>
      if kind == "int" then
        (litIntValue text).map Int.ofNat
      else if kind == "bool" then
        some (if text == "true" then 1 else 0)
      else
        none
  | fuel + 1, .path segs _ =>
      let id := lastSeg segs
      match subst.lookup id with
      | some v => some v
      | none =>
          match env.cfgConsts.lookup id with
          | some v => some v
          | none =>
              match env.cfgBools.lookup id with
              | some b => some (if b then 1 else 0)
              | none =>
                  (env.worldConsts.lookup id).bind
                    (constEval env subst fuel)
  | fuel + 1, .paren e => constEval env subst fuel e
  | fuel + 1, .group e => constEval env subst fuel e
  | fuel + 1, .cast e => constEval env subst fuel e
  | fuel + 1, .unary op e =>
      (constEval env subst fuel e).bind fun v =>
        match op with
        | "Neg" => some (-v)
        | "Not" => some (if v == 0 then 1 else 0)
        | _ => none
  | fuel + 1, .binary op l r =>
      (constEval env subst fuel l).bind fun a =>
        (constEval env subst fuel r).bind fun b =>
          match op with
          | "Add" => some (a + b)
          | "Sub" => some (a - b)
          | "Mul" => some (a * b)
          | "Div" => if b == 0 then none else some (a.tdiv b)
          | "Rem" => if b == 0 then none else some (a.tmod b)
          | "Shl" => some (a <<< b.toNat)
          | "Shr" => some (a >>> b.toNat)
          | "BitAnd" => some (intBitwise Nat.land a b)
          | "BitOr" => some (intBitwise Nat.lor a b)
          | "BitXor" => some (intBitwise Nat.xor a b)
          | "Eq" => some (if a == b then 1 else 0)
          | "Ne" => some (if a != b then 1 else 0)
          | "Lt" => some (if a < b then 1 else 0)
          | "Le" => some (if a <= b then 1 else 0)
          | "Gt" => some (if a > b then 1 else 0)
          | "Ge" => some (if a >= b then 1 else 0)
          | "And" => some (if a != 0 && b != 0 then 1 else 0)
          | "Or" => some (if a != 0 || b != 0 then 1 else 0)
          | _ => none
  | _, _ => none

/-- Family shape of `parse_pending_field` /
`parse_caller_field`: array length, frozen `Vec` length
from config, or single. -/
def familyOf (env : ConstEnv) (raw : RawFieldDecl) :
    Option (RawTy × Option Nat) :=
  match raw.ty with
  | .array elem len =>
      (constEval env raw.substConsts 64 len).map fun n =>
        (elem, some (asUsize n))
  | ty =>
      (genericParts ty).bind fun (outer, tys, _) =>
        if outer == "Vec" then
          match tys.head?, raw.fieldLen with
          | some inner, some n => some (inner, some n)
          | _, _ => none
        else
          some (ty, none)

/-- `parse_field` census classification. `none` is a named
refusal in the Rust encoder (wrong outer type, missing
ghost default, wiring-typed ghost, plain field without
config value or with a subcomponent handle, negative
batch capacity, unfrozen `Vec` family). Payload type
resolution success remains encoder-side. -/
def classifyField (env : ConstEnv) (raw : RawFieldDecl) :
    Option CensusField :=
  let (klass, vis, hasDefault) :=
    raw.attrs.foldl classStep ("plain", none, false)
  match klass with
  | "state" => some ⟨raw.name, .state, none, none, none⟩
  | "pending" =>
      (familyOf env raw).bind fun (inner, family) =>
        (genericParts inner).bind fun (outer, _, consts) =>
          match outer with
          | "Pending" =>
              some ⟨raw.name, .pending, vis, family, none⟩
          | "PendingBatch" =>
              consts.head?.bind fun capExpr =>
                (constEval env raw.substConsts 64 capExpr).bind
                  fun cap =>
                    if cap < 0 then none
                    else
                      some ⟨raw.name, .batch, vis, family,
                        some cap.toNat⟩
          | _ => none
  | "next" =>
      (genericParts raw.ty).bind fun (outer, tys, _) =>
        if outer == "Next" && !tys.isEmpty then
          some ⟨raw.name, .next, none, none, none⟩
        else
          none
  | "caller" =>
      (familyOf env raw).bind fun (inner, family) =>
        (genericParts inner).bind fun (outer, tys, _) =>
          if outer == "Caller" ||
              (outer == "ContractCaller" && !tys.isEmpty) then
            some ⟨raw.name, .caller, none, family, none⟩
          else
            none
  | "ghost" =>
      if hasDefault &&
          !["CompHandle", "Caller", "Pending", "Next<",
            "Probe", "Poison"].any (containsSub raw.tyText) then
        some ⟨raw.name, .ghost, none, none, none⟩
      else
        none
  | "probe" =>
      (genericParts raw.ty).bind fun (outer, tys, _) =>
        if outer == "Probe" && !tys.isEmpty then
          some ⟨raw.name, .probe, none, none, none⟩
        else
          none
  | _ =>
      if containsSub raw.tyText "CompHandle" || !raw.configValue then
        none
      else
        some ⟨raw.name, .plain, none, none, none⟩


/-! ## Syn-parsing trust: rendering, metadata, closure

Token rendering (`ty_text`, attribute token text) enters
classification and metadata derivation only through
substring predicates. `renderTy`/`renderTokens` recompute
a canonical rendering from the raw shapes; `checkRaw`
asserts predicate agreement with the actual rendered
text for every needle consumed, so a rendering divergence
that could move a decision fails the corpus theorem. -/

/-- Canonical text of a raw expression (const generic
arguments, array lengths): every name/literal the raw
shape carries, so substring predicates see them all. -/
def renderRaw : Raw → String
  | .methodCall m receiver args =>
      renderRaw receiver ++ "." ++ m ++ "(" ++ renderRaw args ++ ")"
  | .call func args =>
      renderRaw func ++ "(" ++ renderRaw args ++ ")"
  | .field base member _ => renderRaw base ++ "." ++ member
  | .index base idx => renderRaw base ++ "[" ++ renderRaw idx ++ "]"
  | .assign l r => renderRaw l ++ "=" ++ renderRaw r
  | .binary op l r => renderRaw l ++ op ++ renderRaw r
  | .ifE c t e => renderRaw c ++ renderRaw t ++ renderRaw e
  | .matchE scrut arms => renderRaw scrut ++ renderRaw arms
  | .arm pat guard body =>
      renderRaw pat ++ renderRaw guard ++ renderRaw body
  | .patIdent n => n
  | .patPath segs => renderRaw segs
  | .patTupleStruct segs => renderRaw segs
  | .patStruct segs => renderRaw segs
  | .patWild => "_"
  | .patOr => "|"
  | .patOther kind => kind
  | .whileE c body => renderRaw c ++ renderRaw body
  | .forLoop e body => renderRaw e ++ renderRaw body
  | .loopE body => renderRaw body
  | .block body => renderRaw body
  | .paren e => "(" ++ renderRaw e ++ ")"
  | .group e => "(" ++ renderRaw e ++ ")"
  | .unary op e => op ++ renderRaw e
  | .cast e => renderRaw e
  | .reference e => "&" ++ renderRaw e
  | .returnE e => renderRaw e
  | .tuple elems => "(" ++ renderRaw elems ++ ")"
  | .array elems => "[" ++ renderRaw elems ++ "]"
  | .repeat e len => "[" ++ renderRaw e ++ ";" ++ renderRaw len ++ "]"
  | .structE fields rest => renderRaw fields ++ renderRaw rest
  | .structField name e => name.getD "" ++ ":" ++ renderRaw e
  | .range a b => renderRaw a ++ ".." ++ renderRaw b
  | .letE e => renderRaw e
  | .macroE name outcome => name ++ renderRaw outcome
  | .macroSingle e => renderRaw e
  | .macroList args => renderRaw args
  | .macroNone => ""
  | .path segs _ => renderRaw segs
  | .seg n => n ++ "::"
  | .lit _ text => text
  | .other kind => kind
  | .cons head tail => renderRaw head ++ "," ++ renderRaw tail
  | .nil => ""
  | .stmtLocal init diverge => renderRaw init ++ renderRaw diverge
  | .stmtExpr e => renderRaw e
  | .stmtMacro name outcome => name ++ renderRaw outcome
  | .stmtOther kind => kind
  | .someR e => renderRaw e
  | .noneR => ""

/-- Canonical type rendering from the raw type shape:
path segments and last-segment generic arguments (the
shape `raw_type` transcribes), array/tuple/reference/
paren/group wrappers. Fuel-bounded so kernel decide
reduces (mutual RawTy/RawArg recursion does not). -/
def renderTyGo : Nat → RawTy → String
  | 0, _ => ""
  | fuel + 1, .path segments args =>
      String.intercalate "::" segments ++
        (if args.isEmpty then ""
         else "<" ++ String.intercalate ","
           (args.map fun a => match a with
             | .typeArg ty => renderTyGo fuel ty
             | .constArg e => renderRaw e
             | .otherArg kind => kind) ++ ">")
  | fuel + 1, .array elem len =>
      "[" ++ renderTyGo fuel elem ++ ";" ++ renderRaw len ++ "]"
  | fuel + 1, .tuple elems =>
      "(" ++ String.intercalate ","
        (elems.map (renderTyGo fuel)) ++ ")"
  | fuel + 1, .reference elem => "&" ++ renderTyGo fuel elem
  | fuel + 1, .paren elem => "(" ++ renderTyGo fuel elem ++ ")"
  | fuel + 1, .group elem => "(" ++ renderTyGo fuel elem ++ ")"
  | _ + 1, .other kind => kind

def renderTy (ty : RawTy) : String := renderTyGo 100 ty

/-- Canonical attribute token rendering from raw tokens.
Fuel-bounded stack expansion so kernel  reduces
(nested-list structural recursion compiles through
well-founded recursion and does not reduce). -/
def renderTokensGo : Nat → List RawToken → String
  | 0, _ => ""
  | _ + 1, [] => ""
  | fuel + 1, .ident n :: rest => n ++ " " ++ renderTokensGo fuel rest
  | fuel + 1, .punct c :: rest =>
      String.singleton c ++ renderTokensGo fuel rest
  | fuel + 1, .literal text :: rest =>
      text ++ " " ++ renderTokensGo fuel rest
  | fuel + 1, .group delim toks :: rest =>
      let (openS, closeS) := match delim with
        | "Parenthesis" => ("(", ")")
        | "Brace" => ("{", "}")
        | "Bracket" => ("[", "]")
        | _ => ("", "")
      openS ++ renderTokensGo fuel
        (toks ++ [.literal closeS] ++ rest)

def renderTokens (toks : List RawToken) : String :=
  renderTokensGo 2000 toks

/-- Needles `classifyField` and hierarchy dispatch test
against `ty_text`. -/
def tyNeedles : List String :=
  ["CompHandle", "Caller", "Pending", "Next<", "Probe", "Poison"]

def renderFieldOk (raw : RawFieldDecl) : Bool :=
  tyNeedles.all fun n =>
    containsSub (renderTy raw.ty) n == containsSub raw.tyText n

/-- Suffix of `s` from the first occurrence of `sub`
(the `text.find "vis"` slice in `parse_method`). -/
def suffixFrom (s sub : String) : String :=
  let subChars := sub.toList
  let rec go : List Char → String
    | [] => ""
    | c :: cs =>
        if isPrefixChars subChars (c :: cs) then
          String.ofList (c :: cs)
        else go cs
  go s.toList

/-- Vis decision from attribute token text, as
`parse_method` derives it: slice from first `vis`, then
`bypass` wins over `pipe`. -/
def visFromText (text : String) : Option Vis :=
  if containsSub text "vis" then parseVisText (suffixFrom text "vis")
  else none

/-- Attribute rendering agreement for every predicate
metadata/classification consume: vis needles, `family`,
and the vis-from-text decision. -/
def renderAttrOk (a : RawAttr) : Bool :=
  -- Only list attributes carry tokens classification or
  -- metadata consume; path/name-value (doc comments)
  -- text is never read for a decision.
  a.metaKind != "list" ||
    (let rendered := renderTokens a.tokens
     ["bypass", "pipe", "family", "vis"].all (fun n =>
       containsSub rendered n == containsSub a.tokensText n) &&
     visFromText rendered == visFromText a.tokensText)

structure RawMethodDecl where
  name : String
  attrs : List RawAttr
  sigArgs : List (String × Option Bool)
  retResolveOk : Bool
  guard : Raw
  block : Raw

/-- Top-level `rdy =` token pair (the guard scan in
`parse_method` reads top-level tokens only). -/
def hasRdyEq : List RawToken → Bool
  | .ident "rdy" :: .punct '=' :: _ => true
  | _ :: rest => hasRdyEq rest
  | [] => false

/-- `parse_method` metadata fold: last kind attribute
wins; `family` sticky, vis overwritten per callee list
attribute, guard presence sticky. -/
def methodMetaStep
    (st : MethodKind × Bool × Option Vis × Bool) (a : RawAttr) :
    MethodKind × Bool × Option Vis × Bool :=
  match attrName a with
  | "callee" =>
      if a.metaKind == "list" then
        (.callee,
         st.2.1 || containsSub a.tokensText "family",
         if containsSub a.tokensText "vis" then
           parseVisText (suffixFrom a.tokensText "vis")
         else st.2.2.1,
         st.2.2.2 || hasRdyEq a.tokens)
      else
        (.callee, st.2.1, st.2.2.1, st.2.2.2)
  | "once" => (.once, st.2.1, st.2.2.1, st.2.2.2)
  | "commit" => (.commit, st.2.1, st.2.2.1, st.2.2.2)
  | _ => st

/-- Derived metadata must equal the actual method's:
kind/vis/family, family parameter (first typed arg when
family), guard presence, and usable (plain methods only
lose usability, on signature resolve failure — the
resolve-ok flags are the named payload boundary). -/
def methodMetaOk (raw : RawMethodDecl) (m : Method) : Bool :=
  let (kind, family, vis, guardPresent) :=
    raw.attrs.foldl methodMetaStep (.plain, false, none, false)
  let familyParam :=
    if family then raw.sigArgs.head?.map Prod.fst else none
  let usable :=
    kind != .plain ||
      (raw.sigArgs.all (fun a => a.2 != some false) &&
        raw.retResolveOk)
  kind == m.kind && family == m.family && vis == m.vis &&
    familyParam == m.familyParam && usable == m.usable &&
    guardPresent == (m.guard != .noneE) &&
    raw.attrs.all renderAttrOk

/-- Call names in an abstract AST (`collect_call_names`). -/
def collectCallNames : Expr → List String
  | .methodCall _ receiver args =>
      collectCallNames receiver ++ collectCallNames args
  | .call fname args =>
      (match fname with | some f => [f] | none => []) ++
        collectCallNames args
  | .field base _ => collectCallNames base
  | .index base idx => collectCallNames base ++ collectCallNames idx
  | .assign l r => collectCallNames l ++ collectCallNames r
  | .binary _ l r => collectCallNames l ++ collectCallNames r
  | .ifE c t e =>
      collectCallNames c ++ collectCallNames t ++ collectCallNames e
  | .matchE scrut arms =>
      collectCallNames scrut ++ collectCallNames arms
  | .arm _ guard body => collectCallNames guard ++ collectCallNames body
  | .whileE c body => collectCallNames c ++ collectCallNames body
  | .forLoop e body => collectCallNames e ++ collectCallNames body
  | .loopE body => collectCallNames body
  | .block body => collectCallNames body
  | .paren e => collectCallNames e
  | .group e => collectCallNames e
  | .unary _ e => collectCallNames e
  | .cast e => collectCallNames e
  | .reference e => collectCallNames e
  | .returnE e => collectCallNames e
  | .tuple elems => collectCallNames elems
  | .array elems => collectCallNames elems
  | .repeat e len => collectCallNames e ++ collectCallNames len
  | .structE fields rest =>
      collectCallNames fields ++ collectCallNames rest
  | .range a b => collectCallNames a ++ collectCallNames b
  | .letE e => collectCallNames e
  | .macroE _ args => collectCallNames args
  | .path _ _ => []
  | .litInt _ => []
  | .other => []
  | .cons head tail => collectCallNames head ++ collectCallNames tail
  | .nil => []
  | .stmtLocal init diverge =>
      collectCallNames init ++ collectCallNames diverge
  | .stmtExpr e => collectCallNames e
  | .stmtMacro _ args => collectCallNames args
  | .stmtOther => []
  | .someE e => collectCallNames e
  | .noneE => []

/-- Helper closure selection re-derivation: names wanted
from method guards/blocks, expanded through the selected
helpers' own call names (fuel-bounded fixpoint), must
select exactly the actual helpers from the full world-fn
inventory (first definition wins, sorted by name). An
omitted reachable helper or an extra selected helper
fails. -/
def helperClosureOk (methods : List Method) (helpers : List Helper)
    (allHelpers : List (String × List String)) : Bool :=
  let wanted0 := methods.flatMap fun m =>
    collectCallNames m.guard ++ collectCallNames m.block
  let expand : List String → List String := fun names =>
    names ++ helpers.flatMap (fun h =>
      if names.contains h.name then collectCallNames h.block else [])
  let closure := (List.range (helpers.length + 1)).foldl
    (fun names _ => expand names) wanted0
  let found := (allHelpers.filterMap fun (n, _) =>
    if closure.contains n then some n else none).foldl
      (fun acc n => insertSorted n acc) []
  found == helpers.map Helper.name &&
    helpers.all fun h =>
      (allHelpers.find? fun (n, _) => n == h.name).map Prod.snd
        == some h.args

/-- Whole raw check: classification reproduces the census,
abstraction reproduces every method guard/block and helper
block abstract AST, rendering predicates agree, method
metadata re-derives, and helper closure selection
re-derives against the world-fn inventory. -/
def checkRaw (env : ConstEnv) (rawFields : List RawFieldDecl)
    (fields : List CensusField)
    (rawBodies : List RawMethodDecl) (methods : List Method)
    (rawHelpers : List Raw) (helpers : List Helper)
    (allHelpers : List (String × List String)) : Bool :=
  (rawFields.mapM (classifyField env) == some fields) &&
  rawFields.all renderFieldOk &&
  rawFields.all (fun f => f.attrs.all renderAttrOk) &&
  rawBodies.length == methods.length &&
  (rawBodies.zip methods).all (fun (b, m) =>
    abstractRaw b.guard == m.guard &&
    abstractRaw b.block == m.block &&
    methodMetaOk b m) &&
  rawHelpers.length == helpers.length &&
  (rawHelpers.zip helpers).all (fun (b, h) =>
    abstractRaw b == h.block) &&
  helperClosureOk methods helpers allHelpers


/-! Syn-parsing mutation-control fixtures: rendering
predicate agreement, metadata derivation, and closure
selection shapes whose mis-derivation would silently move
the census or the scanner input. -/

/-- Rendering: nested `Next<Pending<..>>` and a handle
type agree on every consumed needle; a mutated actual
text claiming `CompHandle` disagrees. -/
theorem render_ty_predicates :
    renderFieldOk ⟨"n", [],
      .path ["Next"] [.typeArg (.path ["Pending"]
        [.typeArg (.path ["u8"] [])])],
      "Next<Pending<u8>>", false, none, []⟩ &&
    renderFieldOk ⟨"h", [],
      .path ["CompHandle"] [.typeArg (.path ["Queue"] [])],
      "CompHandle<Queue>", false, none, []⟩ &&
    !renderFieldOk ⟨"h", [], .path ["Queue"] [],
      "CompHandle<Queue>", false, none, []⟩ := by decide

/-- Metadata: family callee with vis and guard derives
kind/vis/family/family-param; plain method with a failed
signature resolve derives unusable. -/
theorem method_meta_derivation :
    methodMetaOk
      ⟨"enq",
       [⟨["callee"], "list",
          [.ident "family", .punct ',',
           .ident "vis", .punct '=', .ident "bypass", .punct ',',
           .ident "rdy", .punct '=', .ident "self"],
          "family , vis = bypass , rdy = self"⟩],
       [("idx", none), ("v", some true)], true,
       .someR (.path (.cons (.seg "self") .nil) false), .nil⟩
      ⟨"enq", .callee, some .bypass, true, some "idx", true,
       .someE (.path "self" true), .nil⟩ &&
    methodMetaOk
      ⟨"make", [], [("cfg", some false)], false, .noneR, .nil⟩
      ⟨"make", .plain, none, false, none, false, .noneE, .nil⟩ &&
    !methodMetaOk
      ⟨"make", [], [("cfg", some false)], false, .noneR, .nil⟩
      ⟨"make", .plain, none, false, none, true, .noneE, .nil⟩ := by
    decide

/-- Closure: a helper reachable only through another
helper is selected; omitting it or selecting an
unreachable helper fails. -/
theorem helper_closure_selection :
    let callA : Expr :=
      .cons (.stmtExpr (.call (some "helper_a") .nil)) .nil
    let callB : Expr :=
      .cons (.stmtExpr (.call (some "helper_b") .nil)) .nil
    let methods : List Method :=
      [⟨"m", .callee, none, false, none, true, .noneE, callA⟩]
    let helpers : List Helper :=
      [⟨"helper_a", ["x"], callB⟩, ⟨"helper_b", [], .nil⟩]
    let all : List (String × List String) :=
      [("helper_a", ["x"]), ("helper_b", []), ("unused", [])]
    helperClosureOk methods helpers all &&
    !helperClosureOk methods [⟨"helper_a", ["x"], callB⟩] all &&
    !helperClosureOk methods
      (helpers ++ [⟨"unused", [], .nil⟩]) all := by decide

/-! Census/AST mutation-control fixtures: the shapes whose
misclassification or mis-abstraction would silently move
the census or the scanner input. -/

def fixtureEnv : ConstEnv where
  cfgConsts := [("MAX", 4)]
  cfgBools := []
  worldConsts := [("CAP2", .binary "Add"
    (.lit "int" "2") (.lit "int" "3"))]

def fixtureAttr (name metaKind text : String)
    (tokens : List RawToken) : RawAttr :=
  ⟨[name], metaKind, tokens, text⟩

/-- Batch capacity through the uppercase const shape and a
world const: `PendingBatch<u8, CAP2>` caps at 5. -/
theorem classify_batch_world_const :
    classifyField fixtureEnv
      ⟨"b", [fixtureAttr "pending" "list" "vis = pipe" []],
        .path ["PendingBatch"]
          [.typeArg (.path ["u8"] []),
           .typeArg (.path ["CAP2"] [])],
        "PendingBatch<u8,CAP2>", false, none, []⟩
      = some ⟨"b", .batch, some .pipe, none, some 5⟩ := by decide

/-- Frozen `Vec` family length comes from config, and
`bypass` wins the vis substring test. -/
theorem classify_vec_family_vis :
    classifyField fixtureEnv
      ⟨"slots",
        [fixtureAttr "pending" "list" "vis = pipe bypass" []],
        .path ["Vec"]
          [.typeArg (.path ["Pending"] [.typeArg (.path ["u8"] [])])],
        "Vec<Pending<u8>>", false, some 3, []⟩
      = some ⟨"slots", .pending, some .bypass, some 3, none⟩ := by
    decide

/-- Last class attribute wins; a default recorded under
`state` carries into `ghost`. -/
theorem classify_last_attr_wins :
    classifyField fixtureEnv
      ⟨"g",
        [fixtureAttr "state" "list" "default = 0"
           [.ident "default", .punct '=', .literal "0"],
         fixtureAttr "ghost" "path" "" []],
        .path ["u64"] [], "u64", false, none, []⟩
      = some ⟨"g", .ghost, none, none, none⟩ := by decide

/-- Ghost without a default and plain without a config
value refuse. -/
theorem classify_refusals :
    classifyField fixtureEnv
      ⟨"g", [fixtureAttr "ghost" "path" "" []],
        .path ["u64"] [], "u64", false, none, []⟩ = none &&
    classifyField fixtureEnv
      ⟨"p", [], .path ["u64"] [], "u64", false, none, []⟩ = none &&
    classifyField fixtureEnv
      ⟨"n", [fixtureAttr "next" "path" "" []],
        .path ["Pending"] [.typeArg (.path ["u8"] [])],
        "Pending<u8>", false, none, []⟩ = none := by decide

/-- Abstraction decisions: compound assign, multi-segment
path, float literal, struct field name dropped, macro
list outcome. -/
theorem abstract_decisions :
    abstractRaw (.binary "AddAssign"
        (.field (.path (.cons (.seg "self") .nil) false) "cnt" true)
        (.lit "int" "1"))
      = .binary true (.field (.path "self" true) "cnt") (.litInt 1) &&
    abstractRaw (.path (.cons (.seg "a") (.cons (.seg "b") .nil)) false)
      = .path "b" false &&
    abstractRaw (.lit "float" "1.5") = .other &&
    abstractRaw (.lit "int" "0xB") = .litInt 11 &&
    abstractRaw (.lit "int" "0b101usize") = .litInt 5 &&
    abstractRaw (.structE
        (.cons (.structField (some "x") (.lit "int" "7")) .nil) .noneR)
      = .structE (.cons (.litInt 7) .nil) .noneE &&
    abstractRaw (.macroE "assert"
        (.macroList (.cons (.lit "int" "1")
          (.cons (.lit "str" "\"m\"") .nil))))
      = .macroE "assert" (.cons (.litInt 1) (.cons .other .nil)) := by
    decide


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
