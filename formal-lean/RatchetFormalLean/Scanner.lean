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
(`tests/tier3_syn_parse.rs`). Type-resolution/hierarchy
trust closure (2026-12-25): field payload types and
method signature resolve-ok/resolved types are recomputed
by `resolveTy` from the raw type shapes and the
collection-order world definition inventory, and hierarchy
bind resolution (instance discovery/substitution, the
construct variable mapping, bind extraction and per-bind
resolution into internal/forwarded maps) is recomputed
from the raw top declarations and construct statements.
Body-renaming trust closure (2026-12-25): subcomponent
body/guard/contract token renaming is recomputed from
the pre-rename token trees (`renameTokens`, map tied to
the flattened census), and every body-local
type-resolution decision recorded during lowering —
casts, struct-literal generic inference, enum-variant
selection, associated consts, let ascriptions, helper
alias/inference/return/coercion resolution — is
recomputed from the raw type shapes, ambient
substitutions, and inference inputs (`bodySiteOk` /
`helperSiteOk`). Trust-inputs closure (2026-12-25):
reparse shape preservation is recomputed (`renameRaw`
on the pre/post raw shapes), helper signature shapes are
re-derived from the raw world-fn inventory, and lowered
value types feeding inference are recomputed from
derivation trees (`typeOfDeriv`) against the census,
payloads, signature inventory, type environment, ambient
substitution, and the recorded local-type snapshot.
Local-snapshot closure (2026-12-25): every site snapshot
is re-derived by replaying its dependency-closed binding
provenance (`localSnapshotOk` — declared, value, pattern,
iterator, parameter, previous, array-upgrade origins
recomputed against the replay state, alias binds applied,
snapshot reconstructed in BTree/alias order). Syn shape
transcription is differential-gated in the Rust suite: an
independent re-derivation from syn nodes compares every
expression/type/pattern transcription detail over the
corpus sources, and syn parsing against rustc. Remaining
boundary, named: syn parsing/transcription themselves
(differential-gated, not Lean-recomputed). Everything
downstream of the raw shapes —
classification, abstraction, metadata, closure,
payload/signature resolution, bind resolution, renaming,
body-local resolution, summaries, slot vis, DAG edges,
ambiguity/cycle refusal, order — is recomputed here.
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

/-- Resolved value type (`Ty` in the encoder), binary
cons-encoded so `decide` kernel-reduces. -/
inductive TyRes where
  | bool
  | int (width : Nat) (signed bits : Bool)
  | unit
  | struct (name : String) (fields : TyRes)
  | field (name : String) (ty : TyRes)
  | tuple (elems : TyRes)
  | array (elem : TyRes) (len : Nat)
  | option (elem : TyRes)
  | enum (name : String) (variants : TyRes)
  | variant (name : String) (elems : TyRes)
  | cons (head tail : TyRes)
  | nil
deriving DecidableEq, Repr

/-- `Ty::describe`: the shape string bind resolution
compares. Cons lists describe comma-joined. -/
def describeTy : Nat → TyRes → String
  | 0, _ => ""
  | _ + 1, .bool => "bool"
  | _ + 1, .int w signed bits =>
      if bits then "Bits<" ++ toString w ++ ">"
      else if signed then "i" ++ toString w
      else "u" ++ toString w
  | _ + 1, .unit => "()"
  | _ + 1, .struct n _ => n
  | fuel + 1, .field _ t => describeTy fuel t
  | fuel + 1, .tuple elems => "(" ++ describeTy fuel elems ++ ")"
  | fuel + 1, .array t n =>
      "[" ++ describeTy fuel t ++ "; " ++ toString n ++ "]"
  | fuel + 1, .option t => "Option<" ++ describeTy fuel t ++ ">"
  | _ + 1, .enum n _ => n
  | fuel + 1, .variant _ elems => "(" ++ describeTy fuel elems ++ ")"
  | fuel + 1, .cons h t =>
      describeTy fuel h ++
        (match t with
         | .cons _ _ => ", " ++ describeTy fuel t
         | _ => "")
  | _ + 1, .nil => ""

def describe (t : TyRes) : String := describeTy 100 t

structure RawFieldDecl where
  name : String
  attrs : List RawAttr
  ty : RawTy
  tyText : String
  configValue : Bool
  fieldLen : Option Nat
  substConsts : List (String × Int)
  substTypes : List (String × TyRes)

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
  sigArgTys : List RawTy
  sigRetTy : Option RawTy
  resolvedArgs : List TyRes
  resolvedRet : TyRes
  substTypes : List (String × TyRes)
  substConsts : List (String × Int)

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

/-! ## Type-resolution trust: `resolve_ty` mirror

Field payload types and method signature resolve-ok flags
were the named payload boundary. `resolveTy` mirrors
`resolve_ty` over the raw type shapes: substitution then
config type parameters (single-segment paths), builtin
scalars, `Bits<W>` width bounds, `Option`/`Poison`/`Const`
transparency, and world struct/enum expansion with
generic substitution (first definition of a name wins,
from the collection-order inventory). `none` is a named
refusal in the Rust encoder. -/

structure RawStructDef where
  name : String
  params : List (String × String)
  fields : List (String × RawTy)
  tupleFields : Option (List RawTy)
  typeDefaults : List (Option RawTy)
  constDefaults : List (Option Raw)

structure RawEnumDef where
  name : String
  params : List (String × String)
  variants : List (String × List RawTy)
  variantFields : List (List (Option String))
  typeDefaults : List (Option RawTy)
  constDefaults : List (Option Raw)

structure RawInterfaceDef where
  name : String
  typeParams : List String
  methods : List (String × List RawTy × RawTy)

structure TypeEnv where
  cfgTypes : List (String × Option RawTy)
  structs : List RawStructDef
  enums : List RawEnumDef
  interfaces : List RawInterfaceDef

def paramsOf (kind : String) (params : List (String × String)) :
    List String :=
  params.filterMap fun (k, n) => if k == kind then some n else none

def consTyRes (items : List TyRes) : TyRes :=
  items.foldr .cons .nil

/-- Const generic argument values as `resolve_ty` collects
them: const expressions const-evaluate; a single-segment
type path names a substitution/config const (world consts
and bool config do not count here). -/
def constArgsOf (env : ConstEnv) (sc : List (String × Int)) :
    List RawArg → List Int
  | [] => []
  | .constArg e :: rest =>
      (match constEval env sc 64 e with
       | some v => [v]
       | none => []) ++ constArgsOf env sc rest
  | .typeArg (.path [id] _) :: rest =>
      (match sc.lookup id with
       | some v => [v]
       | none =>
           match env.cfgConsts.lookup id with
           | some v => [v]
           | none => []) ++ constArgsOf env sc rest
  | _ :: rest => constArgsOf env sc rest

/-- Const parameter binds as `resolve_ty` collects them:
provided values in order; an omitted trailing argument
with a declared default (angle-bracketed instantiation
only) const-evaluates against the binds so far, and a
failed evaluation binds nothing. -/
def constBinds (env : ConstEnv) (sc : List (String × Int))
    (hasAngle : Bool) :
    List String → List Int → List (Option Raw) →
      List (String × Int) → List (String × Int)
  | [], _, _, acc => acc
  | p :: ps, v :: vs, _ :: ds, acc =>
      constBinds env sc hasAngle ps vs ds ((p, v) :: acc)
  | p :: ps, [], (some d) :: ds, acc =>
      if hasAngle then
        match constEval env (acc ++ sc) 64 d with
        | some v => constBinds env sc hasAngle ps [] ds ((p, v) :: acc)
        | none => constBinds env sc hasAngle ps [] ds acc
      else constBinds env sc hasAngle ps [] ds acc
  | _ :: ps, vs, _ :: ds, acc =>
      constBinds env sc hasAngle ps vs ds acc
  | _ :: ps, v :: vs, [], acc =>
      constBinds env sc hasAngle ps vs [] acc
  | _ :: ps, [], [], acc =>
      constBinds env sc hasAngle ps [] [] acc

def intTyOf : String → Option TyRes
  | "bool" => some .bool
  | "u8" => some (.int 8 false false)
  | "i8" => some (.int 8 true false)
  | "u16" => some (.int 16 false false)
  | "i16" => some (.int 16 true false)
  | "u32" => some (.int 32 false false)
  | "i32" => some (.int 32 true false)
  | "u64" => some (.int 64 false false)
  | "usize" => some (.int 64 false false)
  | "i64" => some (.int 64 true false)
  | "isize" => some (.int 64 true false)
  | "u128" => some (.int 128 false false)
  | "i128" => some (.int 128 true false)
  | _ => none

/-- `resolve_ty`. Fuel bounds struct/enum/config-param
expansion depth; corpus payloads nest far below it, and
exhaustion refuses (`none`) rather than diverging. List
resolution folds inside the single fuel function so
kernel `decide` reduces (mutual/where auxiliaries compile
through well-founded recursion and block it). -/
def resolveTy (env : ConstEnv) (tenv : TypeEnv) :
    Nat → List (String × TyRes) → List (String × Int) →
      RawTy → Option TyRes
  | 0, _, _, _ => none
  | fuel + 1, st, sc, .reference e => resolveTy env tenv fuel st sc e
  | fuel + 1, st, sc, .paren e => resolveTy env tenv fuel st sc e
  | fuel + 1, st, sc, .group e => resolveTy env tenv fuel st sc e
  | fuel + 1, st, sc, .tuple elems =>
      if elems.isEmpty then some .unit
      else (elems.foldl (fun acc t => acc.bind fun rs =>
          (resolveTy env tenv fuel st sc t).map (rs ++ [.]))
        (some [])).map fun ts => .tuple (consTyRes ts)
  | fuel + 1, st, sc, .array elem len =>
      (constEval env sc 64 len).bind fun n =>
        if n < 0 then none
        else (resolveTy env tenv fuel st sc elem).map fun t =>
          .array t n.toNat
  | fuel + 1, st, sc, .path segments args =>
      match segments.getLast? with
      | none => none
      | some name =>
          if segments.length == 1 &&
              (st.lookup name).isSome then
            st.lookup name
          else if segments.length == 1 &&
              (tenv.cfgTypes.lookup name).isSome then
            match tenv.cfgTypes.lookup name with
            | some (some raw) => resolveTy env tenv fuel st sc raw
            | _ => none
          else
            let typeArgs := args.filterMap fun a => match a with
              | .typeArg t => some t
              | _ => none
            let constArgs := constArgsOf env sc args
            let hasAngle := !args.isEmpty
            match intTyOf name with
            | some t => some t
            | none =>
                if name == "Bits" then
                  constArgs.head?.bind fun w =>
                    if 1 <= w && w <= 128 then
                      some (.int w.toNat false true)
                    else none
                else if name == "Option" then
                  typeArgs.head?.bind fun t =>
                    (resolveTy env tenv fuel st sc t).map .option
                else if name == "Poison" || name == "Const" then
                  typeArgs.head?.bind fun t =>
                    resolveTy env tenv fuel st sc t
                else
                  match tenv.structs.find?
                      (fun d => d.name == name) with
                  | some defn =>
                      (((paramsOf "type" defn.params).foldl
                          (fun state p => match state with
                            | (t :: ts, _ :: ds, some acc) =>
                                (ts, ds, (resolveTy env tenv fuel
                                    st sc t).map (fun r => (p, r) :: acc))
                            | ([], (some d) :: ds, some acc) =>
                                if hasAngle then
                                  ([], ds, (resolveTy env tenv fuel
                                      (acc ++ st) sc d).map
                                    (fun r => (p, r) :: acc))
                                else ([], ds, some acc)
                            | (ts, _ :: ds, some acc) => (ts, ds, some acc)
                            | (t :: ts, [], some acc) =>
                                (ts, [], (resolveTy env tenv fuel
                                    st sc t).map (fun r => (p, r) :: acc))
                            | ([], [], some acc) => ([], [], some acc)
                            | (ts, ds, none) => (ts, ds, none))
                          (typeArgs, defn.typeDefaults, some [])).2.2).bind fun newSt =>
                        let st' := newSt ++ st
                        let sc' := constBinds env sc hasAngle
                          (paramsOf "const" defn.params)
                            constArgs defn.constDefaults [] ++ sc
                        match defn.tupleFields with
                        | some tfs =>
                            (tfs.foldl (fun acc t =>
                                acc.bind fun rs =>
                                  (resolveTy env tenv fuel
                                      st' sc' t).map (rs ++ [.]))
                              (some [])).map fun ts =>
                                .tuple (consTyRes ts)
                        | none =>
                            (defn.fields.foldl (fun acc (n, t) =>
                                acc.bind fun rs =>
                                  (resolveTy env tenv fuel
                                      st' sc' t).map
                                    (fun r => rs ++
                                      [TyRes.field n r]))
                              (some [])).map fun fs =>
                                .struct name (consTyRes fs)
                  | none =>
                      match tenv.enums.find?
                          (fun d => d.name == name) with
                      | some defn =>
                          (((paramsOf "type" defn.params).foldl
                              (fun state p => match state with
                                | (t :: ts, _ :: ds, some acc) =>
                                    (ts, ds, (resolveTy env tenv fuel
                                        st sc t).map (fun r => (p, r) :: acc))
                                | ([], (some d) :: ds, some acc) =>
                                    if hasAngle then
                                      ([], ds, (resolveTy env tenv fuel
                                          (acc ++ st) sc d).map
                                        (fun r => (p, r) :: acc))
                                    else ([], ds, some acc)
                                | (ts, _ :: ds, some acc) => (ts, ds, some acc)
                                | (t :: ts, [], some acc) =>
                                    (ts, [], (resolveTy env tenv fuel
                                        st sc t).map (fun r => (p, r) :: acc))
                                | ([], [], some acc) => ([], [], some acc)
                                | (ts, ds, none) => (ts, ds, none))
                              (typeArgs, defn.typeDefaults, some [])).2.2).bind
                            fun newSt =>
                              let st' := newSt ++ st
                              let sc' := constBinds env sc hasAngle
                                (paramsOf "const" defn.params)
                                  constArgs defn.constDefaults [] ++ sc
                              (defn.variants.foldl
                                  (fun acc (n, ts) =>
                                    acc.bind fun vs =>
                                      (ts.foldl (fun acc2 t =>
                                          acc2.bind fun rs =>
                                            (resolveTy env tenv
                                                fuel st' sc' t).map
                                              (rs ++ [.]))
                                        (some [])).map fun rs =>
                                          vs ++ [TyRes.variant n
                                            (consTyRes rs)])
                                (some [])).map fun vs =>
                                  .enum name (consTyRes vs)
                      | none => none
  | _ + 1, _, _, .other _ => none

def resolveTyTop (env : ConstEnv) (tenv : TypeEnv)
    (st : List (String × TyRes)) (sc : List (String × Int))
    (ty : RawTy) : Option TyRes :=
  resolveTy env tenv 100 st sc ty

/-- CamelCase of a snake_case method name
(`contract_arg_ret` marker matching). -/
def camelGo : List Char → Bool → String
  | [], _ => ""
  | '_' :: cs, _ => camelGo cs true
  | c :: cs, cap =>
      String.singleton (if cap then c.toUpper else c) ++
        camelGo cs false

def camelName (m : String) : String := camelGo m.toList true

/-- Interface selection: first definition wins, then
BTreeMap (name-sorted) iteration order. -/
def selectedInterfaces (tenv : TypeEnv) : List RawInterfaceDef :=
  sortBy (fun a b => a.name <= b.name)
    (tenv.interfaces.foldl
      (fun acc d =>
        if acc.any (fun e => e.name == d.name) then acc
        else acc ++ [d]) [])

/-- `contract_arg_ret`: first matching interface method
decides; a resolve failure there refuses, it does not
fall through to a later match. Outer `none` = no match
yet, `some none` = matched but refused. -/
def contractSearchMethods (env : ConstEnv) (tenv : TypeEnv)
    (st : List (String × TyRes)) (sc : List (String × Int))
    (segs : List String) (markerArgs : List RawTy)
    (iname : String) (tparams : List String) :
    List (String × List RawTy × RawTy) →
      Option (Option (TyRes × TyRes))
  | [] => none
  | (mname, margs, mret) :: rest =>
      let last := segs.getLast?.getD ""
      if last == iname ++ camelName mname ||
          (segs.length >= 2 && last == camelName mname) then
        some (((tparams.foldl
            (fun state p => match state with
              | (t :: ts, some acc) =>
                  (ts, (resolveTyTop env tenv st sc t).map
                    (fun r => (p, r) :: acc))
              | ([], acc) => ([], acc)
              | (ts, none) => (ts, none))
            (markerArgs, some [])).2).bind fun newSt =>
          let st' := newSt ++ st
          let arg : Option TyRes := match margs with
            | [] => some .unit
            | [a] => resolveTyTop env tenv st' sc a
            | _ =>
                (margs.foldl (fun acc t => acc.bind fun rs =>
                    (resolveTyTop env tenv st' sc t).map
                      (rs ++ [.]))
                  (some [])).map fun ts => .tuple (consTyRes ts)
          arg.bind fun a =>
            (resolveTyTop env tenv st' sc mret).map fun r => (a, r))
      else
        contractSearchMethods env tenv st sc segs markerArgs
          iname tparams rest

def contractSearch (env : ConstEnv) (tenv : TypeEnv)
    (st : List (String × TyRes)) (sc : List (String × Int))
    (segs : List String) (markerArgs : List RawTy) :
    List RawInterfaceDef → Option (TyRes × TyRes)
  | [] => none
  | d :: rest =>
      match contractSearchMethods env tenv st sc segs markerArgs
          d.name d.typeParams d.methods with
      | some r => r
      | none => contractSearch env tenv st sc segs markerArgs rest

def contractArgRet (env : ConstEnv) (tenv : TypeEnv)
    (st : List (String × TyRes)) (sc : List (String × Int))
    (marker : RawTy) : Option (TyRes × TyRes) :=
  match marker with
  | .path segs _ =>
      let markerArgs := match genericParts marker with
        | some (_, tys, _) => tys
        | none => []
      contractSearch env tenv st sc segs markerArgs
        (selectedInterfaces tenv)
  | _ => none

/-- Field payload derivation (`parse_field` branches):
state/ghost/plain resolve the declared type; pending/
batch resolve the payload argument (unit when absent);
next/probe resolve the inner argument; caller resolves
arg/ret (unit when absent, interface-derived for
`ContractCaller`). Refusal shapes are `none`, as in
`classifyField`. -/
def deriveFieldPayloads (env : ConstEnv) (tenv : TypeEnv)
    (raw : RawFieldDecl) : Option (List TyRes) :=
  let (klass, _, _) :=
    raw.attrs.foldl classStep ("plain", none, false)
  let st := raw.substTypes
  let sc := raw.substConsts
  match klass with
  | "state" =>
      (resolveTyTop env tenv st sc raw.ty).map fun t => [t]
  | "pending" =>
      (familyOf env raw).bind fun (inner, _) =>
        (genericParts inner).bind fun (outer, tys, _) =>
          if outer == "Pending" || outer == "PendingBatch" then
            match tys.head? with
            | some t =>
                (resolveTyTop env tenv st sc t).map fun r => [r]
            | none => some [.unit]
          else none
  | "next" =>
      (genericParts raw.ty).bind fun (outer, tys, _) =>
        if outer == "Next" then
          tys.head?.bind fun t =>
            (resolveTyTop env tenv st sc t).map fun r => [r]
        else none
  | "caller" =>
      (familyOf env raw).bind fun (inner, _) =>
        (genericParts inner).bind fun (outer, tys, _) =>
          if outer == "ContractCaller" then
            tys.head?.bind fun marker =>
              (contractArgRet env tenv st sc marker).map
                fun (a, r) => [a, r]
          else if outer == "Caller" then
            let arg : Option TyRes := match tys.head? with
              | some t => resolveTyTop env tenv st sc t
              | none => some .unit
            let ret : Option TyRes := match tys[1]? with
              | some t => resolveTyTop env tenv st sc t
              | none => some .unit
            arg.bind fun a => ret.map fun r => [a, r]
          else none
  | "ghost" =>
      (resolveTyTop env tenv st sc raw.ty).map fun t => [t]
  | "probe" =>
      (genericParts raw.ty).bind fun (outer, tys, _) =>
        if outer == "Probe" then
          tys.head?.bind fun t =>
            (resolveTyTop env tenv st sc t).map fun r => [r]
        else none
  | _ =>
      if raw.configValue then
        (resolveTyTop env tenv st sc raw.ty).map fun t => [t]
      else none

def fieldPayloadsOk (env : ConstEnv) (tenv : TypeEnv)
    (rawFields : List RawFieldDecl)
    (payloads : List (List TyRes)) : Bool :=
  rawFields.length == payloads.length &&
    (rawFields.zip payloads).all fun (raw, ps) =>
      deriveFieldPayloads env tenv raw == some ps

/-- Signature resolve re-derivation: family parameter
skipped, every other arg/return resolves to the recorded
type with resolve-ok set, or refuses with resolve-ok
clear, unit recorded, plain kind only. -/
def sigArgsOk (env : ConstEnv) (tenv : TypeEnv)
    (raw : RawMethodDecl) (kind : MethodKind) :
    Bool → List (String × Option Bool) → List RawTy →
      List TyRes → Bool
  | _, [], [], [] => true
  | true, (_, ok) :: rest, _ :: tys, actual =>
      ok == none &&
        sigArgsOk env tenv raw kind false rest tys actual
  | false, (_, ok) :: rest, ty :: tys, a :: actual =>
      (match resolveTyTop env tenv raw.substTypes
          raw.substConsts ty with
       | some r => ok == some true && r == a
       | none => ok == some false && a == .unit && kind == .plain) &&
        sigArgsOk env tenv raw kind false rest tys actual
  | _, _, _, _ => false

def methodSigOk (env : ConstEnv) (tenv : TypeEnv)
    (raw : RawMethodDecl) (_m : Method) : Bool :=
  let (kind, family, _, _) :=
    raw.attrs.foldl methodMetaStep (.plain, false, none, false)
  sigArgsOk env tenv raw kind family raw.sigArgs raw.sigArgTys
      raw.resolvedArgs &&
    (match raw.sigRetTy with
     | none => raw.retResolveOk && raw.resolvedRet == .unit
     | some ty =>
         match resolveTyTop env tenv raw.substTypes
             raw.substConsts ty with
         | some r => raw.retResolveOk && r == raw.resolvedRet
         | none =>
             !raw.retResolveOk && raw.resolvedRet == .unit &&
               kind == .plain)

/-! ## Hierarchy bind-resolution trust

Bind resolution was the remaining hierarchy input:
instance discovery from the top declarations, instance
generic substitution, the `construct()` variable mapping
(`cl_new` positional args, top variable), bind-call
extraction, and per-bind resolution (target instance,
callee existence/kind, caller field, arg/return shape by
`describe`, family agreement, internal-vs-forwarded
classification, duplicate refusal) are recomputed here
from the raw shapes. Subcomponent body token renaming
remains an input, named in the ELAB addendum. -/

inductive RawConstructStmt where
  | local (pat : Option String) (init : Option Raw)
      (hasClNew : Bool)
  | expr (e : Raw)
  | other (kind : String)

structure RawHierarchy where
  component : String
  topFields : List RawFieldDecl
  instances : List (String × RawTy)
  construct : List RawConstructStmt

/-- Structural equality on raw type shapes (nested-list
`DecidableEq` deriving does not apply to the mutual
`RawTy`/`RawArg`). -/
def rawTyEq : Nat → RawTy → RawTy → Bool
  | 0, _, _ => false
  | fuel + 1, .path segs args, .path segs' args' =>
      segs == segs' && rawArgsEq fuel args args'
  | fuel + 1, .array e len, .array e' len' =>
      rawTyEq fuel e e' && len == len'
  | fuel + 1, .tuple es, .tuple es' => rawTysEq fuel es es'
  | fuel + 1, .reference e, .reference e' => rawTyEq fuel e e'
  | fuel + 1, .paren e, .paren e' => rawTyEq fuel e e'
  | fuel + 1, .group e, .group e' => rawTyEq fuel e e'
  | _ + 1, .other k, .other k' => k == k'
  | _ + 1, _, _ => false
where
  rawTysEq : Nat → List RawTy → List RawTy → Bool
    | _, [], [] => true
    | fuel, t :: ts, t' :: ts' =>
        rawTyEq fuel t t' && rawTysEq fuel ts ts'
    | _, _, _ => false
  rawArgsEq : Nat → List RawArg → List RawArg → Bool
    | _, [], [] => true
    | fuel, .typeArg t :: rest, .typeArg t' :: rest' =>
        rawTyEq fuel t t' && rawArgsEq fuel rest rest'
    | fuel, .constArg e :: rest, .constArg e' :: rest' =>
        e == e' && rawArgsEq fuel rest rest'
    | fuel, .otherArg k :: rest, .otherArg k' :: rest' =>
        k == k' && rawArgsEq fuel rest rest'
    | _, _, _ => false

def instancesEq (a b : List (String × RawTy)) : Bool :=
  a.length == b.length &&
    (a.zip b).all fun ((n, t), (n', t')) =>
      n == n' && rawTyEq 100 t t'

/-- Instance discovery: a top field whose type text
contains `CompHandle` must be `CompHandle<Inner>`. -/
def deriveInstances :
    List RawFieldDecl → Option (List (String × RawTy))
  | [] => some []
  | f :: rest =>
      if containsSub f.tyText "CompHandle" then
        (genericParts f.ty).bind fun (outer, tys, _) =>
          if outer == "CompHandle" then
            tys.head?.bind fun inner =>
              (deriveInstances rest).map ((f.name, inner) :: .)
          else none
      else deriveInstances rest

/-- Instance generic substitution (`instance_subst`):
positional over the struct generic parameters; type
arguments resolve under the empty substitution (config
type parameters still apply), const arguments
const-evaluate or name a config const. -/
def instanceSubstFold (env : ConstEnv) (tenv : TypeEnv) :
    List (String × String) → List RawArg →
      List (String × TyRes) × List (String × Int) →
        Option (List (String × TyRes) × List (String × Int))
  | [], _, acc => some acc
  | _ :: _, [], acc => some acc
  | (kind, p) :: ps, a :: args, acc =>
      match kind, a with
      | "type", .typeArg t =>
          (resolveTyTop env tenv [] [] t).bind fun r =>
            instanceSubstFold env tenv ps args ((p, r) :: acc.1, acc.2)
      | "type", _ => instanceSubstFold env tenv ps args acc
      | "const", .constArg e =>
          (constEval env [] 64 e).bind fun v =>
            instanceSubstFold env tenv ps args (acc.1, (p, v) :: acc.2)
      | "const", .typeArg t =>
          (env.cfgConsts.lookup (renderTy t)).bind fun v =>
            instanceSubstFold env tenv ps args (acc.1, (p, v) :: acc.2)
      | "const", _ => none
      | _, _ => instanceSubstFold env tenv ps args acc

def instanceSubst (env : ConstEnv) (tenv : TypeEnv)
    (inner : RawTy) :
    Option (List (String × TyRes) × List (String × Int)) :=
  (genericParts inner).bind fun (typeName, _, _) =>
    (tenv.structs.find? (fun d => d.name == typeName)).bind
      fun defn =>
        let args := match inner with
          | .path _ args => args
          | _ => []
        instanceSubstFold env tenv defn.params args ([], [])

def sortSubstTypes (st : List (String × TyRes)) :
    List (String × TyRes) :=
  sortBy (fun a b => a.1 <= b.1) st

def sortSubstConsts (sc : List (String × Int)) :
    List (String × Int) :=
  sortBy (fun a b => a.1 <= b.1) sc

/-- Expected substitution for a flattened field/method
name: the instance substitution under its `inst__`
prefix, empty otherwise. -/
def expectedSubst (env : ConstEnv) (tenv : TypeEnv)
    (hier : RawHierarchy) (name : String) :
    Option (List (String × TyRes) × List (String × Int)) :=
  match hier.instances.find? (fun (inst, _) =>
      isPrefixChars (inst ++ "__").toList name.toList) with
  | some (_, inner) => instanceSubst env tenv inner
  | none => some ([], [])

def substConsistencyOk (env : ConstEnv) (tenv : TypeEnv)
    (hier : RawHierarchy) (rawFields : List RawFieldDecl)
    (rawBodies : List RawMethodDecl) : Bool :=
  rawFields.all (fun f =>
    match expectedSubst env tenv hier f.name with
    | some (st, sc) =>
        sortSubstTypes f.substTypes == sortSubstTypes st &&
          sortSubstConsts f.substConsts == sortSubstConsts sc
    | none => false) &&
  rawBodies.all (fun m =>
    match expectedSubst env tenv hier m.name with
    | some (st, sc) =>
        sortSubstTypes m.substTypes == sortSubstTypes st &&
          sortSubstConsts m.substConsts == sortSubstConsts sc
    | none => false)

/-- One extracted bind call: caller var/field, target var,
callee method (`_ref` suffix stripped). -/
def stripRefSuffix (s : String) : String :=
  if isPrefixChars "_ref".toList (s.toList.drop (s.length - 4)) &&
      s.length >= 4 then
    String.ofList (s.toList.take (s.length - 4))
  else s

def callerPlace : Raw → Option (String × String)
  | .reference e => callerPlace e
  | .paren e => callerPlace e
  | .field base member named =>
      if !named then none
      else
        match base with
        | .methodCall _ receiver _ =>
            match receiver with
            | .path segs _ => some (lastSeg segs, member)
            | _ => none
        | .path segs _ => some (lastSeg segs, member)
        | _ => none
  | _ => none

def bindTargetVar : Raw → Option String
  | .reference (.path segs _) => some (lastSeg segs)
  | .path segs _ => some (lastSeg segs)
  | _ => none

def bindMethod : Raw → Option String
  | .call (.path segs _) _ => some (stripRefSuffix (lastSeg segs))
  | .path segs _ => some (stripRefSuffix (lastSeg segs))
  | _ => none

def parseBindArgs : Raw → List (String × String × String × String)
  | .cons a (.cons b (.cons c .nil)) =>
      match callerPlace a, bindTargetVar b, bindMethod c with
      | some (cv, cf), some tv, some m => [(cv, cf, tv, m)]
      | _, _, _ => []
  | _ => []

/-- `collect_binds` walk: call/method-call/block/if/
reference/paren/group recursion only; a `bind` call with
three arguments that parses records a bind, and its
arguments are still walked. -/
def collectBinds : Raw → List (String × String × String × String)
  | .call func args =>
      (match func with
       | .path segs _ =>
           if lastSeg segs == "bind" then parseBindArgs args
           else []
       | _ => []) ++ collectBinds args
  | .methodCall _ receiver args =>
      collectBinds receiver ++ collectBinds args
  | .block body => collectBinds body
  | .ifE cond thenBlock elseBranch =>
      collectBinds cond ++ collectBinds thenBlock ++
        collectBinds elseBranch
  | .reference e => collectBinds e
  | .paren e => collectBinds e
  | .group e => collectBinds e
  | .cons h t => collectBinds h ++ collectBinds t
  | .stmtLocal init _ => collectBinds init
  | .stmtExpr e => collectBinds e
  | .someR e => collectBinds e
  | _ => []

def constructBindCalls (hier : RawHierarchy) :
    List (String × String × String × String) :=
  hier.construct.flatMap fun stmt => match stmt with
    | .local _ (some init) _ => collectBinds init
    | .expr e => collectBinds e
    | _ => []

/-- `cl_new` variable mapping: positional arguments map
to handle fields in declaration order; a variable named
as the instance field maps to itself. -/
def exprVar : Raw → Option String
  | .path segs _ => some (lastSeg segs)
  | .methodCall _ receiver _ => exprVar receiver
  | .reference e => exprVar e
  | _ => none

def applyClNewArgs (varMap : List (String × String)) :
    List (String × RawTy) → Raw → List (String × String)
  | (inst, _) :: rest, .cons a args =>
      let varMap' := match exprVar a with
        | some var => (var, inst) :: varMap
        | none => varMap
      applyClNewArgs varMap' rest args
  | _, _ => varMap

def collectClNewWalk (hier : RawHierarchy)
    (varMap : List (String × String)) : Raw → List (String × String)
  | .call func args =>
      let varMap' := match func with
        | .path segs _ =>
            if lastSeg segs == "cl_new" then
              applyClNewArgs varMap hier.instances args
            else varMap
        | _ => varMap
      collectClNewWalk hier varMap' args
  | .methodCall _ receiver args =>
      collectClNewWalk hier
        (collectClNewWalk hier varMap receiver) args
  | .cons h t =>
      collectClNewWalk hier (collectClNewWalk hier varMap h) t
  | _ => varMap

def deriveVarInstance (hier : RawHierarchy) :
    List (String × String) :=
  hier.construct.foldl
    (fun varMap stmt => match stmt with
      | .local _ (some init) _ =>
          collectClNewWalk hier varMap init
      | .expr e => collectClNewWalk hier varMap e
      | _ => varMap)
    (hier.instances.map fun (inst, _) => (inst, inst))

def deriveTopVar (hier : RawHierarchy) : Option String :=
  hier.construct.foldl
    (fun topVar stmt => match stmt with
      | .local (some pat) (some _) true => some pat
      | _ => topVar)
    none

/-- The `cl_new` token-text predicate agrees with the
rendered raw initializer shape. -/
def constructClNewOk (hier : RawHierarchy) : Bool :=
  hier.construct.all fun stmt => match stmt with
    | .local _ (some init) has =>
        containsSub (renderRaw init) "cl_new" == has
    | .local _ none has => !has
    | _ => true

/-- Per-bind resolution fold. `none` is a broken-bind
named refusal in the Rust encoder. -/
def deriveBinds (hier : RawHierarchy)
    (fields : List CensusField)
    (payloads : List (List TyRes))
    (methods : List Method)
    (rawBodies : List RawMethodDecl) :
    Option (List (String × String) × List (String × String)) :=
  let varMap := deriveVarInstance hier
  let topVar := deriveTopVar hier
  let topRaw := (rawBodies.zip methods).filter
    (fun (_, m) => !containsSub m.name "__")
  let internalTop : String → Bool := fun field =>
    topRaw.any fun (raw, _) =>
      -- Rendered path segments carry a `::,` suffix in
      -- `renderRaw`, so `self.field` renders `self::,.field`.
      containsSub (renderRaw raw.guard ++ renderRaw raw.block)
        ("self::,." ++ field)
  let step : Option (List (String × String) ×
        List (String × String)) →
      (String × String × String × String) →
        Option (List (String × String) × List (String × String))
    | none, _ => none
    | some (binds, forwarded),
        (callerVar, callerField0, targetVar, method) =>
        (varMap.lookup targetVar).bind fun targetInst =>
          let calleeName := targetInst ++ "__" ++ method
          ((rawBodies.zip methods).find? (fun (_, m) =>
              m.name == calleeName && m.kind == .callee)).bind
            fun (calleeRaw, callee) =>
                let isTop := topVar == some callerVar ||
                  (varMap.lookup callerVar).isNone
                let callerField := if isTop then callerField0
                  else (varMap.lookup callerVar).getD "" ++
                    "__" ++ callerField0
                ((fields.zip payloads).find? (fun (f, _) =>
                    f.name == callerField)).bind fun (field, ps) =>
                  if field.kind != .caller then none
                  else
                    match ps with
                    | [arg, ret] =>
                        let argOk := match
                            calleeRaw.resolvedArgs.head?, arg with
                          | none, .unit => true
                          | some t, a => describe t == describe a
                          | _, _ => false
                        if !argOk ||
                            describe calleeRaw.resolvedRet !=
                              describe ret then
                          none
                        else if field.family.isSome !=
                            callee.family then
                          none
                        else if isTop && !internalTop callerField then
                          if forwarded.any
                              (fun (f, _) => f == callerField) then
                            none
                          else
                            some (binds,
                              (callerField, calleeName) :: forwarded)
                        else
                          if binds.any
                              (fun (f, _) => f == callerField) then
                            none
                          else
                            some ((callerField, calleeName) :: binds,
                              forwarded)
                    | _ => none
  (constructBindCalls hier).foldl step (some ([], [])) |>.map
    fun (binds, forwarded) =>
      (sortBy (fun a b => a.1 <= b.1) binds,
       sortBy (fun a b => a.1 <= b.1) forwarded)

def hierarchyOk (env : ConstEnv) (tenv : TypeEnv)
    (hier : RawHierarchy) (fields : List CensusField)
    (payloads : List (List TyRes)) (methods : List Method)
    (rawFields : List RawFieldDecl)
    (rawBodies : List RawMethodDecl)
    (binds forwarded : List (String × String)) : Bool :=
  (match deriveInstances hier.topFields with
     | some insts => instancesEq insts hier.instances
     | none => false) &&
    hier.topFields.all renderFieldOk &&
    constructClNewOk hier &&
    (let topNonHandle := hier.topFields.filter
        (fun f => !containsSub f.tyText "CompHandle")
     (rawFields.take topNonHandle.length).map
         (fun f => (f.name, f.tyText)) ==
       topNonHandle.map (fun f => (f.name, f.tyText))) &&
    substConsistencyOk env tenv hier rawFields rawBodies &&
    deriveBinds hier fields payloads methods rawBodies ==
      some (binds, forwarded)


/-! ## Body-renaming / body-local resolution trust

Subcomponent token renaming (`rename_self_tokens`) and
body-local type resolution during lowering were the last
named inputs. The derivation now exposes, per flattened
method, the rename map and pre/post token trees of body,
guard, and contracts, and every deduplicated body-local
resolution site (cast, struct literal, enum variant,
associated const, let ascription) plus helper-inlining
site (alias resolution, generic inference in argument
order, return and coercion resolution). The mirror
recomputes the post token trees and every resolution
outcome from the raw shapes. The trust-inputs closure
below additionally recomputes reparse shape preservation
(`renameRaw`), helper signature shapes from the raw
world-fn inventory, and lowered value types from
derivation trees (`typeOfDeriv`), and each site local-type
snapshot from its binding provenance (`localSnapshotOk`);
syn parsing/transcription remain differential-gated in
the Rust suite, the named boundary. -/

structure RawRename where
  method : String
  rename : List (String × String)
  blockPre : List RawToken
  blockPost : List RawToken
  guardPre : Option (List RawToken)
  guardPost : Option (List RawToken)
  requiresPre : Option (List RawToken)
  requiresPost : Option (List RawToken)
  ensuresPre : Option (List RawToken)
  ensuresPost : Option (List RawToken)
  blockPreShape : Raw
  blockPostShape : Raw
  guardPreShape : Option Raw
  guardPostShape : Option Raw
  requiresPreShape : Option Raw
  requiresPostShape : Option Raw
  ensuresPreShape : Option Raw
  ensuresPostShape : Option Raw

/-- `rename_self_tokens`: `self.<name>` for names in the
map, recursing into groups; string literals are single
tokens and untouched. The `none` arm rescans from the
dot, exactly as the Rust loop advances one token. Fuel
bounds the recursion path (nested-list structural
recursion compiles through well-founded recursion and
blocks kernel `decide`). -/
def renameTokens : Nat → List (String × String) →
    List RawToken → List RawToken
  | 0, _, _ => []
  | fuel + 1, rename,
      .ident "self" :: .punct '.' :: .ident n :: rest =>
      match rename.lookup n with
      | some new =>
          .ident "self" :: .punct '.' :: .ident new ::
            renameTokens fuel rename rest
      | none =>
          .ident "self" ::
            renameTokens fuel rename
              (.punct '.' :: .ident n :: rest)
  | fuel + 1, rename, .group d toks :: rest =>
      .group d (renameTokens fuel rename toks) ::
        renameTokens fuel rename rest
  | fuel + 1, rename, t :: rest =>
      t :: renameTokens fuel rename rest
  | _ + 1, _, [] => []

def renameTokensTop (rename : List (String × String))
    (toks : List RawToken) : List RawToken :=
  renameTokens 100000 rename toks

/-- Token-tree equality with fuel (nested-list
`DecidableEq` does not derive). -/
def tokensEq : Nat → List RawToken → List RawToken → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | fuel + 1, .ident a :: xs, .ident b :: ys =>
      a == b && tokensEq fuel xs ys
  | fuel + 1, .punct a :: xs, .punct b :: ys =>
      a == b && tokensEq fuel xs ys
  | fuel + 1, .literal a :: xs, .literal b :: ys =>
      a == b && tokensEq fuel xs ys
  | fuel + 1, .group d ts :: xs, .group d' ts' :: ys =>
      d == d' && tokensEq fuel ts ts' && tokensEq fuel xs ys
  | _, _, _ => false

def tokensEqTop (a b : List RawToken) : Bool :=
  tokensEq 100000 a b

def optTokensEq (rename : List (String × String)) :
    Option (List RawToken) → Option (List RawToken) → Bool
  | none, none => true
  | some pre, some post =>
      tokensEqTop (renameTokensTop rename pre) post
  | _, _ => false


/-- Rename applied to a raw syn shape: `self.<name>` field
access and `self.<name>(..)` method calls for map names,
recursing everywhere else. Macro outcomes are raw shapes
of the re-parsed macro tokens, so renaming inside macro
bodies is shape-checked the same way. Reparse shape
preservation: the post-rename shape must recompute
exactly from the pre-rename shape. -/
def renameRaw (rename : List (String × String)) :
    Nat → Raw → Raw
  | 0, r => r
  | fuel + 1, .field (.path segs qself) member named =>
      if segCount segs == 1 && lastSeg segs == "self" then
        match rename.lookup member with
        | some new =>
            .field (.path segs qself) new named
        | none => .field (.path segs qself) member named
      else
        .field (renameRaw rename fuel (.path segs qself))
          member named
  | fuel + 1, .methodCall method receiver args =>
      let method' := match receiver with
        | .path segs _ =>
            if segCount segs == 1 && lastSeg segs == "self" then
              (rename.lookup method).getD method
            else method
        | _ => method
      .methodCall method' (renameRaw rename fuel receiver)
        (renameRaw rename fuel args)
  | fuel + 1, .call func args =>
      .call (renameRaw rename fuel func)
        (renameRaw rename fuel args)
  | fuel + 1, .field base member named =>
      .field (renameRaw rename fuel base) member named
  | fuel + 1, .index base idx =>
      .index (renameRaw rename fuel base)
        (renameRaw rename fuel idx)
  | fuel + 1, .assign l r =>
      .assign (renameRaw rename fuel l)
        (renameRaw rename fuel r)
  | fuel + 1, .binary op l r =>
      .binary op (renameRaw rename fuel l)
        (renameRaw rename fuel r)
  | fuel + 1, .ifE c t e =>
      .ifE (renameRaw rename fuel c)
        (renameRaw rename fuel t) (renameRaw rename fuel e)
  | fuel + 1, .matchE scrut arms =>
      .matchE (renameRaw rename fuel scrut)
        (renameRaw rename fuel arms)
  | fuel + 1, .arm pat guard body =>
      .arm pat (renameRaw rename fuel guard)
        (renameRaw rename fuel body)
  | fuel + 1, .whileE c body =>
      .whileE (renameRaw rename fuel c)
        (renameRaw rename fuel body)
  | fuel + 1, .forLoop e body =>
      .forLoop (renameRaw rename fuel e)
        (renameRaw rename fuel body)
  | fuel + 1, .loopE body =>
      .loopE (renameRaw rename fuel body)
  | fuel + 1, .block body =>
      .block (renameRaw rename fuel body)
  | fuel + 1, .paren e => .paren (renameRaw rename fuel e)
  | fuel + 1, .group e => .group (renameRaw rename fuel e)
  | fuel + 1, .unary op e =>
      .unary op (renameRaw rename fuel e)
  | fuel + 1, .cast e => .cast (renameRaw rename fuel e)
  | fuel + 1, .reference e =>
      .reference (renameRaw rename fuel e)
  | fuel + 1, .returnE e =>
      .returnE (renameRaw rename fuel e)
  | fuel + 1, .tuple elems =>
      .tuple (renameRaw rename fuel elems)
  | fuel + 1, .array elems =>
      .array (renameRaw rename fuel elems)
  | fuel + 1, .repeat e len =>
      .repeat (renameRaw rename fuel e)
        (renameRaw rename fuel len)
  | fuel + 1, .structE fields rest =>
      .structE (renameRaw rename fuel fields)
        (renameRaw rename fuel rest)
  | fuel + 1, .structField name e =>
      .structField name (renameRaw rename fuel e)
  | fuel + 1, .range a b =>
      .range (renameRaw rename fuel a)
        (renameRaw rename fuel b)
  | fuel + 1, .letE e => .letE (renameRaw rename fuel e)
  | fuel + 1, .macroE name outcome =>
      .macroE name (renameRaw rename fuel outcome)
  | fuel + 1, .macroSingle e =>
      .macroSingle (renameRaw rename fuel e)
  | fuel + 1, .macroList args =>
      .macroList (renameRaw rename fuel args)
  | fuel + 1, .stmtLocal init diverge =>
      .stmtLocal (renameRaw rename fuel init)
        (renameRaw rename fuel diverge)
  | fuel + 1, .stmtExpr e =>
      .stmtExpr (renameRaw rename fuel e)
  | fuel + 1, .stmtMacro name outcome =>
      .stmtMacro name (renameRaw rename fuel outcome)
  | fuel + 1, .someR e => .someR (renameRaw rename fuel e)
  | fuel + 1, .cons h t =>
      .cons (renameRaw rename fuel h)
        (renameRaw rename fuel t)
  | _ + 1, r => r

def renameRawTop (rename : List (String × String))
    (r : Raw) : Raw :=
  renameRaw rename 100000 r

def optRenameRawOk (rename : List (String × String)) :
    Option Raw → Option Raw → Bool
  | none, none => true
  | some pre, some post => renameRawTop rename pre == post
  | _, _ => false

def renameOk (r : RawRename) : Bool :=
  tokensEqTop (renameTokensTop r.rename r.blockPre) r.blockPost &&
  optTokensEq r.rename r.guardPre r.guardPost &&
  optTokensEq r.rename r.requiresPre r.requiresPost &&
  optTokensEq r.rename r.ensuresPre r.ensuresPost &&
  renameRawTop r.rename r.blockPreShape == r.blockPostShape &&
  optRenameRawOk r.rename r.guardPreShape r.guardPostShape &&
  optRenameRawOk r.rename r.requiresPreShape
    r.requiresPostShape &&
  optRenameRawOk r.rename r.ensuresPreShape
    r.ensuresPostShape

/-- Rename-map derivation: for the instance owning the
method, map keys are exactly its flattened census fields
plus flattened methods (prefix stripped), and every
value is `instance__key`. -/
def stripPrefix (pre s : String) : Option String :=
  if isPrefixChars pre.toList s.toList then
    some (String.ofList (s.toList.drop pre.length))
  else none

def renamesOk (hier : Option RawHierarchy)
    (fields : List CensusField) (methods : List Method)
    (renames : List RawRename) : Bool :=
  match hier with
  | none => renames.isEmpty
  | some h =>
      renames.all fun r =>
        r.rename.all (fun (k, v) =>
          h.instances.any fun (inst, _) =>
            v == inst ++ "__" ++ k &&
            (stripPrefix (inst ++ "__") r.method).isSome) &&
        h.instances.any fun (inst, _) =>
          (stripPrefix (inst ++ "__") r.method).isSome &&
          (sortBy (fun a b => a <= b) (r.rename.map Prod.fst) ==
            sortBy (fun a b => a <= b)
              ((fields.filterMap fun f =>
                  stripPrefix (inst ++ "__") f.name) ++
               (methods.filterMap fun m =>
                  stripPrefix (inst ++ "__") m.name))) &&
        renameOk r

inductive ValueTyDeriv where
  | lit (kind text : String)
  | path (segments : List String) (bitsWidth : Option Raw)
  | field (base : ValueTyDeriv) (member : String)
      (named : Bool)
  | methodCall (method : String) (receiver args : ValueTyDeriv)
      (turbo : List Raw)
  | call (func args : ValueTyDeriv) (turbo : List Raw)
  | index (base idx : ValueTyDeriv)
  | binary (op : String) (left right : ValueTyDeriv)
  | unary (op : String) (expr : ValueTyDeriv)
  | cast (expr : ValueTyDeriv) (ty : RawTy)
  | reference (expr : ValueTyDeriv)
  | paren (expr : ValueTyDeriv)
  | group (expr : ValueTyDeriv)
  | tuple (elems : ValueTyDeriv)
  | array (elems : ValueTyDeriv)
  | repeat (expr : ValueTyDeriv) (len : Raw)
  | struct (ty : RawTy) (fields : ValueTyDeriv)
      (rest : Option ValueTyDeriv)
  | structField (name : Option String) (expr : ValueTyDeriv)
  | range (start end_ : Option ValueTyDeriv)
  | ifE (thenBlock : ValueTyDeriv)
      (elseBranch : Option ValueTyDeriv)
  | matchE (arms : ValueTyDeriv)
  | arm (body : ValueTyDeriv)
  | block (body : ValueTyDeriv)
  | stmtExpr (expr : ValueTyDeriv)
  | stmtLocal
  | stmtMacro (name : String) (outcome : ValueTyDeriv)
  | stmtOther (kind : String)
  | macroE (name : String) (outcome : ValueTyDeriv)
  | macroSingle (expr : ValueTyDeriv)
  | macroList (args : ValueTyDeriv)
  | macroNone
  | returnE
  | letE (expr : ValueTyDeriv)
  | whileE
  | forLoop
  | loopE
  | assign
  | other (kind : String)
  | cons (head tail : ValueTyDeriv)
  | nil

structure RawHelperInput where
  kind : String
  name : Option String
  ty : Option RawTy

structure RawHelperSig where
  name : String
  typeParams : List String
  constParams : List String
  inputs : List RawHelperInput
  ret : Option RawTy

inductive BodyInfer where
  | struct (name : String)
      (fields : List (String × TyRes × ValueTyDeriv))
      (rest : Option (TyRes × ValueTyDeriv))
  | enum (variant : String) (qualified : Option String)
      (unit : Bool)

structure BodyTySite where
  kind : String
  ty : RawTy
  substTypes : List (String × TyRes)
  substConsts : List (String × Int)
  resolved : Option TyRes
  infer : Option BodyInfer
  locals : List (String × TyRes)
  localsPrefix : String
  localsProvenance : List Nat

inductive HelperArg where
  | fieldAlias (resolved : Option TyRes)
  | localAlias
  | val (ty : TyRes) (deriv : ValueTyDeriv)

structure HelperTySite where
  name : String
  params : List RawTy
  ret : Option RawTy
  args : List HelperArg
  turboConsts : List (String × Int)
  substTypes : List (String × TyRes)
  substConsts : List (String × Int)
  retResolved : Option TyRes
  coerceResolved : List (Option (Option TyRes))
  locals : List (String × TyRes)
  localsPrefix : String
  localsProvenance : List Nat

/-- Detailed pattern shape for bind projection. -/
inductive RawPat where
  | ident (name : String)
  | wild
  | tuple (elems : List RawPat)
  | tupleStruct (segments : List String)
      (elems : List RawPat)
  | structPat (segments : List String)
      (fields : List (String × RawPat))
  | orPat (cases : List RawPat)
  | paren (pat : RawPat)
  | reference (pat : RawPat)
  | typePat (pat : RawPat)
  | other (kind : String)

/-- How one local binding's type was derived; the mirror
recomputes it from the origin inputs. `recorded` is the
named fallback (corpus carries none, gated in Rust). -/
inductive LocalOrigin where
  | fixedU64
  | declared (ty : RawTy)
      (substTypes : List (String × TyRes))
      (substConsts : List (String × Int))
  | value (deriv : ValueTyDeriv) (derivPrefix : String)
      (substTypes : List (String × TyRes))
      (substConsts : List (String × Int))
  | pattern (scrut : ValueTyDeriv) (pat : RawPat)
      (derivPrefix : String)
      (substTypes : List (String × TyRes))
      (substConsts : List (String × Int))
  | iterElem (deriv : ValueTyDeriv) (pat : RawPat)
      (derivPrefix : String)
      (substTypes : List (String × TyRes))
      (substConsts : List (String × Int))
  | param (arg : Option ValueTyDeriv)
      (param : Option RawTy) (coerce : Bool)
      (derivPrefix : String)
      (substTypes : List (String × TyRes))
      (substConsts : List (String × Int))
  | previous
  | previousKey (key : String)
  | arrayUpgrade (deriv : ValueTyDeriv) (len : Nat)
      (derivPrefix : String)
      (substTypes : List (String × TyRes))
      (substConsts : List (String × Int))
  | recorded

/-- One local-type binding event: a write to
`local_tys[key]`, plus the simultaneous alias bind for a
helper alias parameter. -/
structure LocalEvent where
  seq : Nat
  pfx : String
  name : String
  key : String
  ty : TyRes
  origin : LocalOrigin
  aliasKey : Option String

/-- Cons-encoded struct fields as an association list. -/
def tyFields : TyRes → List (String × TyRes)
  | .cons (.field n t) rest => (n, t) :: tyFields rest
  | _ => []

def tyElems : TyRes → List TyRes
  | .cons h rest => h :: tyElems rest
  | _ => []

def entryType (st : List (String × TyRes)) (name : String)
    (ty : TyRes) : List (String × TyRes) :=
  if (st.lookup name).isSome then st else (name, ty) :: st

def entryConst (sc : List (String × Int)) (name : String)
    (v : Int) : List (String × Int) :=
  if (sc.lookup name).isSome then sc else (name, v) :: sc

/-- `infer_subst`: generic substitution inference from an
argument value type against a parameter type pattern
(`Bits<W>`, `Option<T>`, bare parameter, struct pattern,
array, reference). First binding wins (`entry`). -/
def inferSubst (tenv : TypeEnv) :
    Nat → RawTy → TyRes →
      List (String × TyRes) → List (String × Int) →
        List (String × TyRes) × List (String × Int)
  | 0, _, _, st, sc => (st, sc)
  | fuel + 1, .path segments args, arg, st, sc =>
      match segments.getLast? with
      | none => (st, sc)
      | some name =>
          if name == "Bits" then
            match arg with
            | .int w _ _ =>
                match args.head? with
                | some (.constArg (.path segs _)) =>
                    (st, entryConst sc (lastSeg segs) (w : Int))
                | some (.typeArg (.path [id] _)) =>
                    (st, entryConst sc id (w : Int))
                | _ => (st, sc)
            | _ => (st, sc)
          else if name == "Option" then
            match (args.filterMap (fun a => match a with
                | .typeArg t => some t
                | _ => none)).head?, arg with
            | some inner, .option elem =>
                if elem == .unit then (st, sc)
                else inferSubst tenv fuel inner elem st sc
            | _, _ => (st, sc)
          else if args.isEmpty && segments.length == 1 then
            (entryType st name arg, sc)
          else
            match tenv.structs.find? (fun d => d.name == name) with
            | none => (st, sc)
            | some defn =>
                let (st, sc) := match arg with
                  | .struct _ fs =>
                      defn.fields.foldl (fun (state : List (String × TyRes) × List (String × Int)) (fname, fty) =>
                        match (tyFields fs).lookup fname with
                        | some aty =>
                            inferSubst tenv fuel fty aty
                              state.1 state.2
                        | none => state) (st, sc)
                  | _ => (st, sc)
                match defn.tupleFields, arg with
                | some tfs, .tuple elems =>
                    (tfs.zip (tyElems elems)).foldl
                      (fun state (fty, aty) =>
                        inferSubst tenv fuel fty aty
                          state.1 state.2) (st, sc)
                | _, _ => (st, sc)
  | fuel + 1, .array elem len, .array inner n, st, sc =>
      let sc := match len with
        | .path segs _ => entryConst sc (lastSeg segs) (n : Int)
        | _ => sc
      inferSubst tenv fuel elem inner st sc
  | fuel + 1, .reference elem, arg, st, sc =>
      inferSubst tenv fuel elem arg st sc
  | _, _, _, st, sc => (st, sc)

def inferSubstTop (tenv : TypeEnv) (pat : RawTy) (arg : TyRes)
    (st : List (String × TyRes)) (sc : List (String × Int)) :
    List (String × TyRes) × List (String × Int) :=
  inferSubst tenv 100 pat arg st sc

/-- Struct-literal substitution: inference from field and
rest value types against the definition, inferred
bindings for the struct's own parameters overriding the
ambient substitution. -/
def structSiteSubst (tenv : TypeEnv) (site : BodyTySite)
    (name : String)
    (fields : List (String × TyRes × ValueTyDeriv))
    (rest : Option (TyRes × ValueTyDeriv)) :
    List (String × TyRes) × List (String × Int) :=
  match tenv.structs.find? (fun d => d.name == name) with
  | none => (site.substTypes, site.substConsts)
  | some defn =>
      let inferred : List (String × TyRes) × List (String × Int) := fields.foldl (fun (state : List (String × TyRes) × List (String × Int)) (fname, v, _) =>
        match defn.fields.lookup fname with
        | some fty => inferSubstTop tenv fty v state.1 state.2
        | none => state) ([], [])
      let inferred := match rest with
        | some (.struct _ fs, _) =>
            defn.fields.foldl (fun (state : List (String × TyRes) × List (String × Int)) (fname, fty) =>
              match (tyFields fs).lookup fname with
              | some aty =>
                  inferSubstTop tenv fty aty state.1 state.2
              | none => state) inferred
        | _ => inferred
      let st := (paramsOf "type" defn.params).filterMap
          (fun tp => (inferred.1.lookup tp).map (fun t => (tp, t)))
        ++ site.substTypes
      let sc := (paramsOf "const" defn.params).filterMap
          (fun cp => (inferred.2.lookup cp).map (fun v => (cp, v)))
        ++ site.substConsts
      (st, sc)

/-- Enum selection: BTreeMap (name-sorted) iteration,
first definition wins; unqualified unit search requires
an empty payload, unqualified value search any variant,
qualified names the definition directly. -/
def selectedEnums (tenv : TypeEnv) : List RawEnumDef :=
  sortBy (fun a b => a.name <= b.name)
    (tenv.enums.foldl
      (fun acc d =>
        if acc.any (fun e => e.name == d.name) then acc
        else acc ++ [d]) [])

def enumSiteName (tenv : TypeEnv) (variant : String)
    (qualified : Option String) (unit : Bool) :
    Option String :=
  match qualified with
  | some ename =>
      match (selectedEnums tenv).find?
          (fun d => d.name == ename) with
      | some defn =>
          if defn.variants.any (fun (n, _) => n == variant)
          then some ename else none
      | none => none
  | none =>
      ((selectedEnums tenv).find? fun d =>
        d.variants.any fun (n, ts) =>
          n == variant && (!unit || ts.isEmpty)).map
        (fun d => d.name)


/-! ## Trust inputs: helper signatures + lowered value types

Helper signature shapes are re-derived from the raw
world-fn inventory (typed-ident inputs are the collected
parameters; receiver and other-pattern inputs are
skipped, exactly as `collect_world` does), and every
helper site's parameter/return shapes must match the
first definition of its name. Lowered value types
feeding generic inference are recomputed from derivation
trees against the census/payloads, this inventory, the
type environment, the ambient substitution, and the
local-type snapshot, itself replay-verified below. -/

def helperParams (sig : RawHelperSig) :
    List (String × RawTy) :=
  sig.inputs.filterMap fun i =>
    match i.kind, i.name, i.ty with
    | "typed-ident", some n, some t => some (n, t)
    | _, _, _ => none

def rawTysEq (a b : List RawTy) : Bool :=
  a.length == b.length &&
    (a.zip b).all fun (x, y) => rawTyEq 100 x y

def optRawTyEq : Option RawTy → Option RawTy → Bool
  | none, none => true
  | some a, some b => rawTyEq 100 a b
  | _, _ => false

/-- The inventory re-derives `all_helpers` (name + collected
arg names, collection order, duplicates kept). -/
def helperSigsOk (sigs : List RawHelperSig)
    (allHelpers : List (String × List String)) : Bool :=
  sigs.map (fun sig =>
    (sig.name, (helperParams sig).map Prod.fst)) == allHelpers

/-- A helper site's shapes match the first inventory
definition of its name (`find_fn`). -/
def helperSiteSigOk (sigs : List RawHelperSig)
    (site : HelperTySite) : Bool :=
  match sigs.find? fun sig => sig.name == site.name with
  | some sig =>
      rawTysEq site.params ((helperParams sig).map Prod.snd) &&
        optRawTyEq site.ret sig.ret
  | none => false

structure ValueCtx where
  env : ConstEnv
  tenv : TypeEnv
  fields : List CensusField
  payloads : List (List TyRes)
  sigs : List RawHelperSig

def derivItems : ValueTyDeriv → List ValueTyDeriv
  | .cons h t => h :: derivItems t
  | _ => []

def endsWithStr (s suffix : String) : Bool :=
  let sc := s.toList
  let xc := suffix.toList
  sc.length >= xc.length &&
    sc.drop (sc.length - xc.length) == xc

/-- Integer literal type: suffix width/signedness, default
64-bit unsigned (`path_expr` literal arm). -/
def litTy (kind text : String) : Option TyRes :=
  if kind == "bool" then some .bool
  else if kind != "int" then none
  else
    let suffixes : List (String × Nat × Bool) :=
      [("u128", 128, false), ("i128", 128, true),
       ("usize", 64, false), ("isize", 64, true),
       ("u64", 64, false), ("i64", 64, true),
       ("u32", 32, false), ("i32", 32, true),
       ("u16", 16, false), ("i16", 16, true),
       ("u8", 8, false), ("i8", 8, true)]
    match suffixes.find? fun (suf, _, _) =>
        endsWithStr text suf with
    | some (_, w, signed) => some (.int w signed false)
    | none => some (.int 64 false false)

def censusLookup (ctx : ValueCtx) (name : String) :
    Option (CensusField × List TyRes) :=
  (ctx.fields.zip ctx.payloads).find?
    fun (f, _) => f.name == name

/-- Type of a world-const raw shape (const paths in value
position lower the const expression). -/
def typeOfRawConst (ctx : ValueCtx)
    (sc : List (String × Int)) : Nat → Raw → Option TyRes
  | 0, _ => none
  | _ + 1, .lit kind text => litTy kind text
  | fuel + 1, .path segs _ =>
      let id := lastSeg segs
      if (sc.lookup id).isSome ||
          (ctx.env.cfgConsts.lookup id).isSome then
        some (.int 64 false false)
      else if (ctx.env.cfgBools.lookup id).isSome then
        some .bool
      else
        (ctx.env.worldConsts.lookup id).bind
          (typeOfRawConst ctx sc fuel)
  | fuel + 1, .paren e => typeOfRawConst ctx sc fuel e
  | fuel + 1, .group e => typeOfRawConst ctx sc fuel e
  | fuel + 1, .unary op e =>
      (typeOfRawConst ctx sc fuel e).bind fun t =>
        if op == "Not" && t == .bool then some .bool
        else if op == "Neg" || op == "Not" then some t
        else none
  | fuel + 1, .binary op l r =>
      (typeOfRawConst ctx sc fuel l).bind fun _ =>
        (typeOfRawConst ctx sc fuel r).bind fun _ =>
          if ["Eq", "Ne", "Lt", "Le", "Gt", "Ge", "And",
              "Or"].contains op then
            some .bool
          else
            some (.int 64 false false)
  | _, _ => none

def turboBinds (ctx : ValueCtx) (sc : List (String × Int))
    (constParams : List String) (turbo : List Raw) :
    List (String × Int) :=
  (constParams.zip turbo).filterMap fun (cp, e) =>
    (constEval ctx.env sc 64 e).map fun v => (cp, v)

/-- Helper/plain-method return type: inference from
argument value types against parameter patterns in order
(turbofish const binds first), then return resolution —
the `call_helper` replay, for a call in value position. -/
def helperRetTy (ctx : ValueCtx)
    (st : List (String × TyRes)) (sc : List (String × Int))
    (name : String) (argTys : List TyRes)
    (turbo : List Raw) : Option TyRes :=
  match ctx.sigs.find? fun sig => sig.name == name with
  | none => none
  | some sig =>
      let sc0 := turboBinds ctx sc sig.constParams turbo ++ sc
      let (st', sc') := ((helperParams sig).zip argTys).foldl
        (fun state (param, aty) =>
          inferSubstTop ctx.tenv param.2 aty state.1 state.2)
        (st, sc0)
      match sig.ret with
      | none => some .unit
      | some ty =>
          -- The call value type is the helper tail type,
          -- whose declared return resolves without the
          -- primitive-named inference bindings the ambient
          -- substitution accumulates (a parameter spelled
          -- `u32` binds that name in `infer_subst`; the
          -- tail value keeps its declared width).
          resolveTyTop ctx.env ctx.tenv
            (st'.filter fun (n, _) => (intTyOf n).isNone)
            sc' ty

def isSelfPath : ValueTyDeriv → Bool
  | .path ["self"] _ => true
  | _ => false

/-- Census place receiver: `self.<field>` or
`self.<field>[idx]`. -/
def placeField : ValueTyDeriv → Option String
  | .field base member _ =>
      if isSelfPath base then some member else none
  | .index (.field base member _) _ =>
      if isSelfPath base then some member else none
  | _ => none

def slotMethodTy (kind : FieldKind) (cap : Option Nat)
    (payloads : List TyRes) (method : String) :
    Option TyRes :=
  let payload := payloads.head?
  match kind, method with
  | .pending, "valid" => some .bool
  | .pending, "consumed" => some .bool
  | .pending, "peek" => payload
  | .pending, "peek_mut" => payload
  | .pending, "consume" => payload
  | .pending, "try_consume" => payload.map .option
  | .pending, "set" => some .unit
  | .batch, "len" => some (.int 64 false false)
  | .batch, "capacity" => some (.int 64 false false)
  | .batch, "is_empty" => some .bool
  | .batch, "is_full" => some .bool
  | .batch, "drain" =>
      payload.bind fun p => cap.map fun c => .array p c
  | .batch, "clear" =>
      payload.bind fun p => cap.map fun c => .array p c
  | .batch, "as_slice" =>
      payload.bind fun p => cap.map fun c => .array p c
  | .batch, "push" => some .unit
  | .next, "valid" => some .bool
  | .next, "peek" => payload
  | .next, "take" => payload
  | .next, "set" => some .unit
  | .caller, "rdy" => some .bool
  | .caller, "call" => payloads[1]?
  | .caller, "try_call" => (payloads[1]?).map .option
  | _, _ => none

/-- Value-method return type (`value_method`): Bits and
Option operations, wrapping/saturating/checked arithmetic
(base type, checked wrapped in Option), else a plain
helper method by name from the signature inventory. -/
def valueMethodTy (ctx : ValueCtx)
    (locals : List (String × TyRes)) (fuel : Nat)
    (st : List (String × TyRes)) (sc : List (String × Int))
    (method : String) (baseTy : TyRes)
    (argTys : List (Option TyRes)) (turbo : List Raw) :
    Option TyRes :=
  let turboW := (turbo.head?.bind
    (constEval ctx.env sc 64)).map Int.toNat
  match method with
  | "clone" => some baseTy
  | "into" => some baseTy
  | "get" =>
      if argTys.isEmpty then some baseTy
      else
        match baseTy with
        | .int _ _ true => some .bool
        | _ => none
  | "as_usize" => some (.int 64 false false)
  | "as_u64" => some (.int 64 false false)
  | "as_i64" => some (.int 64 true false)
  | "is_some" => some .bool
  | "is_none" => some .bool
  | "is_zero" => some .bool
  | "to_bool" => some .bool
  | "unwrap" =>
      match baseTy with
      | .option elem => some elem
      | _ => none
  | "expect" =>
      match baseTy with
      | .option elem => some elem
      | _ => none
  | "unwrap_or" =>
      match baseTy with
      | .option elem => some elem
      | _ => none
  | "unwrap_or_default" =>
      match baseTy with
      | .option elem => some elem
      | _ => none
  | "take" => some baseTy
  | "to_u64" => some (.int 64 false false)
  | "to_u128" => some (.int 128 false false)
  | "to_i128" => some (.int 128 true false)
  | "width" => some (.int 64 false false)
  | "set" =>
      match baseTy with
      | .int _ _ true => some .unit
      | _ => none
  | "slice" =>
      turboW.map fun w => .int w false true
  | "zext" =>
      some (.int (turboW.getD
        (match baseTy with
         | .int w _ _ => w
         | _ => 64)) false true)
  | "sext" =>
      some (.int (turboW.getD
        (match baseTy with
         | .int w _ _ => w
         | _ => 64)) false true)
  | "sign_extend" =>
      some (.int (turboW.getD
        (match baseTy with
         | .int w _ _ => w
         | _ => 64)) false true)
  | "concat" =>
      let ow := match argTys.head?.join with
        | some (.int w _ _) => w
        | _ => 64
      let bw := match baseTy with
        | .int w _ _ => w
        | _ => 64
      some (.int (turboW.getD (bw + ow)) false true)
  | _ =>
      if isPrefixChars "checked_".toList method.toList then
        some (.option baseTy)
      else if isPrefixChars "wrapping_".toList method.toList ||
          isPrefixChars "saturating_".toList method.toList then
        some baseTy
      else
        helperRetTy ctx st sc method
          (argTys.filterMap id) turbo

/-- `merge_val` type rule: unit yields the other side,
`Option<()>` yields the other option, otherwise the
first (then / later-arm) type wins. -/
def mergeTy : TyRes → TyRes → TyRes
  | .unit, b => b
  | a, .unit => a
  | .option .unit, b => b
  | a, _ => a

/-- Lowered value type recomputed from its derivation
tree. `none` is a shape outside the mirrored fragment
(named refusal in the Rust lowering, or a derivation the
mirror does not cover — either way the corpus theorem
fails rather than trusting the recorded type). -/
def typeOfDeriv (ctx : ValueCtx)
    (locals : List (String × TyRes)) :
    Nat → List (String × TyRes) → List (String × Int) →
      ValueTyDeriv → Option TyRes
  | 0, _, _, _ => none
  | _ + 1, _, _, .lit kind text => litTy kind text
  | fuel + 1, st, sc, .path segments bitsWidth =>
      match segments with
      | [name] =>
          match locals.lookup name with
          | some t => some t
          | none =>
              if name == "None" then some (.option .unit)
              else if (sc.lookup name).isSome ||
                  (ctx.env.cfgConsts.lookup name).isSome then
                some (.int 64 false false)
              else if (ctx.env.cfgBools.lookup name).isSome then
                some .bool
              else
                match ctx.env.worldConsts.lookup name with
                | some e => typeOfRawConst ctx sc fuel e
                | none =>
                    match enumSiteName ctx.tenv name none true with
                    | some ename =>
                        resolveTyTop ctx.env ctx.tenv st sc
                          (.path [ename] [])
                    | none => none
      | _ =>
          let last := segments.getLast?.getD ""
          let prev := (segments.dropLast).getLast?.getD ""
          if prev == "Bits" &&
              (last == "ZERO" || last == "ONES") then
            let w := match bitsWidth with
              | some e =>
                  (constEval ctx.env sc 64 e).getD 64
              | none => (sc.lookup "W").getD 64
            some (.int w.toNat false true)
          else
            match ctx.env.worldConsts.lookup
                (prev ++ "::" ++ last) with
            | some e =>
                match typeOfRawConst ctx sc fuel e with
                | some t => some t
                | none =>
                    -- Associated const of struct/enum type
                    -- (struct-literal value): the type is
                    -- the qualifying type itself.
                    if (ctx.tenv.structs.any
                        fun d => d.name == prev) ||
                        (ctx.tenv.enums.any
                          fun d => d.name == prev) then
                      resolveTyTop ctx.env ctx.tenv st sc
                        (.path [prev] [])
                    else none
            | none =>
                match st.lookup prev with
                | some t => some t
                | none =>
                    if (ctx.tenv.structs.any
                        fun d => d.name == prev) ||
                        (ctx.tenv.enums.any
                          fun d => d.name == prev) then
                      resolveTyTop ctx.env ctx.tenv st sc
                        (.path [prev] [])
                    else
                    match enumSiteName ctx.tenv last
                        (some prev) true with
                    | some ename =>
                        resolveTyTop ctx.env ctx.tenv st sc
                          (.path [ename] [])
                    | none =>
                        match ctx.env.worldConsts.lookup last with
                        | some e =>
                            typeOfRawConst ctx sc fuel e
                        | none => none
  | fuel + 1, st, sc, .field base member _ =>
      if isSelfPath base &&
          (locals.lookup "self").isNone then
        match censusLookup ctx member with
        | some (f, payloads) =>
            match f.kind with
            | .state => payloads.head?
            | .ghost => payloads.head?
            | .plain => payloads.head?
            | .probe => payloads.head?
            | _ => none
        | none => none
      else
        (typeOfDeriv ctx locals fuel st sc base).bind fun bt =>
          match bt with
          | .struct _ fs => (tyFields fs).lookup member
          | .tuple elems =>
              (tyElems elems)[member.toList.foldl
                (fun acc c => acc * 10 + (c.toNat - 48)) 0]?
          | _ => none
  | fuel + 1, st, sc, .index base _idx =>
      match placeField base with
      | some name =>
          match censusLookup ctx name with
          | some (f, payloads) =>
              match f.kind, payloads.head? with
              | .batch, some p => some p
              | _, some (.array elem _) => some elem
              | _, _ => none
          | none => none
      | none =>
          (typeOfDeriv ctx locals fuel st sc base).bind
            fun bt =>
              match bt with
              | .array elem _ => some elem
              | _ => none
  | fuel + 1, st, sc, .methodCall method receiver args turbo =>
      let argTys := (derivItems args).map
        (typeOfDeriv ctx locals fuel st sc)
      match placeField receiver with
      | some name =>
          match censusLookup ctx name with
          | some (f, payloads) =>
              match slotMethodTy f.kind f.cap payloads method with
              | some t => some t
              | none =>
                  -- Value method on a state/plain field.
                  let baseTy := match receiver with
                    | .index _ _ =>
                        match payloads.head? with
                        | some (.array elem _) => some elem
                        | other => other
                    | _ => payloads.head?
                  baseTy.bind fun bt =>
                    valueMethodTy ctx locals fuel st sc
                      method bt argTys turbo
          | none => none
      | none =>
          (typeOfDeriv ctx locals fuel st sc receiver).bind
            fun bt =>
              valueMethodTy ctx locals fuel st sc
                method bt argTys turbo
  | fuel + 1, st, sc, .call func args turbo =>
      let argTys := (derivItems args).map
        (typeOfDeriv ctx locals fuel st sc)
      match func with
      | .path segments bitsWidth =>
          let last := segments.getLast?.getD ""
          let prev := (segments.dropLast).getLast?.getD ""
          if last == "Some" then
            (argTys.head?.join).map .option
          else if last == "from_u64" || last == "from_u128" ||
              last == "from_bool" then
            let w := match bitsWidth with
              | some e =>
                  (constEval ctx.env sc 64 e).getD 64
              | none => 64
            some (.int w.toNat false true)
          else
            match enumSiteName ctx.tenv last
                (if segments.length >= 2 then some prev
                 else none) false with
            | some ename =>
                resolveTyTop ctx.env ctx.tenv st sc
                  (.path [ename] [])
            | none =>
                match ctx.tenv.structs.find?
                    fun d => d.name == last with
                | some defn =>
                    if defn.tupleFields.isSome then
                      (argTys.foldl (fun acc t =>
                          acc.bind fun rs =>
                            t.map (rs ++ [.]))
                        (some [])).map fun ts =>
                          .tuple (consTyRes ts)
                    else
                      helperRetTy ctx st sc last
                        (argTys.filterMap id) turbo
                | none =>
                    helperRetTy ctx st sc last
                      (argTys.filterMap id) turbo
      | _ => none
  | fuel + 1, st, sc, .binary op left right =>
      (typeOfDeriv ctx locals fuel st sc left).bind fun lt =>
        (typeOfDeriv ctx locals fuel st sc right).bind fun rt =>
          if op == "And" || op == "Or" then some .bool
          else if ["Eq", "Ne", "Lt", "Le", "Gt",
              "Ge"].contains op then
            some .bool
          else
            match lt, rt with
            | .bool, .bool => some .bool
            | .int wa sa ba, .int wb sb bb =>
                if op == "Shl" || op == "Shr" then some lt
                else
                  let bits := ba || bb
                  let signed := !bits && (sa || sb)
                  some (.int (max wa wb) signed bits)
            | _, _ => none
  | fuel + 1, st, sc, .unary op expr =>
      (typeOfDeriv ctx locals fuel st sc expr).bind fun t =>
        match op, t with
        | "Deref", _ => some t
        | "Not", .bool => some .bool
        | "Not", .int _ _ _ => some t
        | "Neg", .int _ _ _ => some t
        | _, _ => none
  | _ + 1, st, sc, .cast _ ty =>
      resolveTyTop ctx.env ctx.tenv st sc ty
  | fuel + 1, st, sc, .reference e =>
      typeOfDeriv ctx locals fuel st sc e
  | fuel + 1, st, sc, .paren e =>
      typeOfDeriv ctx locals fuel st sc e
  | fuel + 1, st, sc, .group e =>
      typeOfDeriv ctx locals fuel st sc e
  | fuel + 1, st, sc, .tuple elems =>
      let items := derivItems elems
      if items.isEmpty then some .unit
      else
        ((items.map (typeOfDeriv ctx locals fuel st sc)).foldl
          (fun acc t => acc.bind fun rs => t.map (rs ++ [.]))
          (some [])).map fun ts => .tuple (consTyRes ts)
  | fuel + 1, st, sc, .array elems =>
      let items := derivItems elems
      match items.getLast? with
      | some last =>
          (typeOfDeriv ctx locals fuel st sc last).map fun t =>
            .array t items.length
      | none => some (.array .unit 0)
  | fuel + 1, st, sc, .repeat expr len =>
      (constEval ctx.env sc 64 len).bind fun n =>
        if n < 0 then none
        else
          (typeOfDeriv ctx locals fuel st sc expr).map fun t =>
            .array t n.toNat
  | fuel + 1, st, sc, .struct ty fields rest =>
      let name := match ty with
        | .path segments _ => segments.getLast?.getD ""
        | _ => ""
      let fieldTys := (derivItems fields).filterMap fun f =>
        match f with
        | .structField (some fname) expr =>
            (typeOfDeriv ctx locals fuel st sc expr).map
              fun t => (fname, t, expr)
        | _ => none
      let restTy := rest.bind fun r =>
        (typeOfDeriv ctx locals fuel st sc r).map fun t =>
          (t, r)
      let fakeSite : BodyTySite :=
        ⟨"struct-literal", ty, st, sc, none, none, locals, "", []⟩
      let (st', sc') := structSiteSubst ctx.tenv fakeSite
        name fieldTys restTy
      resolveTyTop ctx.env ctx.tenv st' sc' ty
  | fuel + 1, st, sc, .ifE thenBlock elseBranch =>
      match typeOfDeriv ctx locals fuel st sc
            (.block thenBlock),
          elseBranch with
      | some tt, some e =>
          (typeOfDeriv ctx locals fuel st sc e).map
            (mergeTy tt)
      | some tt, none => some (mergeTy tt .unit)
      | none, _ => none
  | fuel + 1, st, sc, .matchE arms =>
      (derivItems arms).foldl
        (fun acc arm =>
          match arm, acc with
          | .arm body, some prev =>
              (typeOfDeriv ctx locals fuel st sc body).map
                fun t => mergeTy t prev
          | .arm body, none =>
              typeOfDeriv ctx locals fuel st sc body
          | _, _ => acc)
        none
  | fuel + 1, st, sc, .block body =>
      match (derivItems body).getLast? with
      | some (.stmtExpr e) =>
          typeOfDeriv ctx locals fuel st sc e
      | some (.stmtMacro _ _) => some .unit
      | _ => some .unit
  | fuel + 1, st, sc, .stmtExpr e =>
      typeOfDeriv ctx locals fuel st sc e
  | _ + 1, _, _, .stmtLocal => some .unit
  | _ + 1, _, _, .stmtMacro _ _ => some .unit
  | _ + 1, _, _, .macroE name _ =>
      if ["assert", "debug_assert", "ghost", "panic",
          "todo", "unreachable"].contains name then
        some .unit
      else none
  | _ + 1, _, _, .returnE => some .unit
  | _ + 1, _, _, .letE _ => some .bool
  | _ + 1, _, _, .whileE => some .unit
  | _ + 1, _, _, .forLoop => some .unit
  | _ + 1, _, _, .loopE => some .unit
  | _ + 1, _, _, .assign => some .unit
  | _, _, _, _ => none

def typeOfDerivTop (ctx : ValueCtx)
    (locals : List (String × TyRes))
    (st : List (String × TyRes)) (sc : List (String × Int))
    (d : ValueTyDeriv) : Option TyRes :=
  typeOfDeriv ctx locals 100 st sc d


/-! ## Local-snapshot trust closure

A site's local-type snapshot is re-derived by replaying
its dependency-closed binding events: each event's type is
recomputed from its origin (declared shape resolution,
value derivation against the replayed snapshot at the
derivation prefix, pattern projection against the
scrutinee derivation, parameter coercion, previous
binding, array upgrade), then applied to the replay state
(local types + aliases). The snapshot construction itself
(prefix stripping, BTree key order, alias override in
place or append) mirrors `locals_snapshot` exactly. -/

def tyVariants : TyRes → List (String × List TyRes)
  | .enum _ vs => variantList vs
  | _ => []
where
  variantList : TyRes → List (String × List TyRes)
    | .cons (.variant n elems) rest =>
        (n, tyElems elems) :: variantList rest
    | _ => []

def listIndexOf {α : Type} [DecidableEq α] :
    List α → α → Nat
  | [], _ => 0
  | x :: xs, y => if x == y then 0 else listIndexOf xs y + 1

def listGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet xs n

/-- Pattern-bind projection (`pattern_match` /
`bind_pattern`): the type bound to `bind` when matching
`pat` against a scrutinee of type `scrutTy`, or `none`
when the pattern binds no such name (bare `None` and bare
unit-variant names are variant patterns, not bindings). -/
def patternBindTy (tenv : TypeEnv) :
    Nat → RawPat → TyRes → String → Option TyRes
  | 0, _, _, _ => none
  | _ + 1, .ident n, scrutTy, bind =>
      if n != bind then none
      else if n == "None" then
        match scrutTy with
        | .option _ => none
        | _ => some scrutTy
      else
        match scrutTy with
        | .enum _ _ =>
            if (tyVariants scrutTy).any (fun (vn, _) => vn == n)
            then none
            else some scrutTy
        | _ => some scrutTy
  | fuel + 1, .tuple elems, scrutTy, bind =>
      match scrutTy with
      | .tuple ts =>
          (elems.zip (tyElems ts)).foldl
            (fun acc (pat, ty) =>
              acc.or (patternBindTy tenv fuel pat ty bind))
            none
      | _ => none
  | fuel + 1, .tupleStruct segments elems, scrutTy, bind =>
      match segments.getLast? with
      | some "Some" =>
          match scrutTy, elems.head? with
          | .option inner, some pat =>
              patternBindTy tenv fuel pat inner bind
          | _, _ => none
      | some vname =>
          match scrutTy with
          | .enum _ _ =>
              match (tyVariants scrutTy).find?
                  (fun (vn, _) => vn == vname) with
              | some (_, tys) =>
                  (elems.zip tys).foldl
                    (fun acc (pat, ty) =>
                      acc.or
                        (patternBindTy tenv fuel pat ty bind))
                    none
              | none => none
          | .tuple ts =>
              (elems.zip (tyElems ts)).foldl
                (fun acc (pat, ty) =>
                  acc.or (patternBindTy tenv fuel pat ty bind))
                none
          | _ => none
      | none => none
  | fuel + 1, .structPat segments fields, scrutTy, bind =>
      match scrutTy with
      | .enum ename _ =>
          match segments.getLast? with
          | some vname =>
              let variants := tyVariants scrutTy
              let vi := listIndexOf (variants.map Prod.fst) vname
              let tys := ((variants.find?
                (fun (vn, _) => vn == vname)).map
                Prod.snd).getD []
              let fnames := (((selectedEnums tenv).find?
                (fun d => d.name == ename)).map
                (fun d => (listGet d.variantFields vi).getD
                  [])).getD []
              fields.foldl
                (fun acc (fname, pat) =>
                  let j := listIndexOf fnames (some fname)
                  let ty := (listGet tys j).getD .unit
                  acc.or (patternBindTy tenv fuel pat ty bind))
                none
          | none => none
      | .struct _ _ =>
          fields.foldl
            (fun acc (fname, pat) =>
              let ty := ((tyFields scrutTy).lookup
                fname).getD .unit
              acc.or (patternBindTy tenv fuel pat ty bind))
            none
      | _ => none
  | fuel + 1, .orPat cases, scrutTy, bind =>
      cases.foldl
        (fun acc pat =>
          acc.or (patternBindTy tenv fuel pat scrutTy bind))
        none
  | fuel + 1, .paren pat, scrutTy, bind =>
      patternBindTy tenv fuel pat scrutTy bind
  | fuel + 1, .reference pat, scrutTy, bind =>
      patternBindTy tenv fuel pat scrutTy bind
  | fuel + 1, .typePat pat, scrutTy, bind =>
      patternBindTy tenv fuel pat scrutTy bind
  | _ + 1, _, _, _ => none

structure LocalState where
  locals : List (String × TyRes)
  aliases : List (String × String)

@[reducible]
def assocSet {α : Type} :
    List (String × α) → String → α →
      List (String × α)
  | [], k, v => [(k, v)]
  | (n, old) :: xs, k, v =>
      if n == k then (k, v) :: xs
      else (n, old) :: assocSet xs k v

/-- `locals_snapshot` mirror: BTree key order, prefix
stripping (empty remainder dropped, first name wins),
then alias override in place or append in alias key
order, reading the target's current type. -/
@[reducible]
def snapshotOfState (st : LocalState) (pfx : String) :
    List (String × TyRes) :=
  let sortedLocals :=
    sortBy (fun a b => a.1 <= b.1) st.locals
  let entries := sortedLocals.foldl
    (fun acc (k, t) =>
      match stripPrefix pfx k with
      | some name =>
          if name != "" &&
              !(acc.any (fun (n, _) => n == name)) then
            acc ++ [(name, t)]
          else acc
      | none => acc)
    []
  let sortedAliases :=
    sortBy (fun a b => a.1 <= b.1) st.aliases
  sortedAliases.foldl
    (fun acc (mangled, target) =>
      match stripPrefix pfx mangled,
          st.locals.lookup target with
      | some name, some t =>
          if acc.any (fun (n, _) => n == name) then
            acc.map (fun (n, old) =>
              if n == name then (n, t) else (n, old))
          else acc ++ [(name, t)]
      | _, _ => acc)
    entries

def isScalarTy : TyRes → Bool
  | .bool => true
  | .int _ _ _ => true
  | _ => false

/-- Recompute one binding event's type from its origin
against the replay state before the event. -/
@[reducible]
def localOriginTy (ctx : ValueCtx) (st : LocalState)
    (ev : LocalEvent) : Option TyRes :=
  match ev.origin with
  | .fixedU64 => some (.int 64 false false)
  | .declared ty substTypes substConsts =>
      resolveTyTop ctx.env ctx.tenv substTypes substConsts ty
  | .value deriv derivPrefix substTypes substConsts =>
      typeOfDerivTop ctx (snapshotOfState st derivPrefix)
        substTypes substConsts deriv
  | .pattern scrut pat derivPrefix substTypes substConsts =>
      (typeOfDerivTop ctx (snapshotOfState st derivPrefix)
        substTypes substConsts scrut).bind fun scrutTy =>
        patternBindTy ctx.tenv 100 pat scrutTy ev.name
  | .iterElem deriv pat derivPrefix substTypes substConsts =>
      (typeOfDerivTop ctx (snapshotOfState st derivPrefix)
        substTypes substConsts deriv).bind fun arrTy =>
        match arrTy with
        | .array elem _ =>
            patternBindTy ctx.tenv 100 pat elem ev.name
        | _ => none
  | .param arg param coerce derivPrefix substTypes
      substConsts =>
      let argTy := arg.bind fun deriv =>
        typeOfDerivTop ctx (snapshotOfState st derivPrefix)
          substTypes substConsts deriv
      let paramTy := param.bind fun ty =>
        resolveTyTop ctx.env ctx.tenv substTypes
          substConsts ty
      match arg, argTy, paramTy with
      | some _, some argT, some paramT =>
          if coerce && isScalarTy argT && isScalarTy paramT then
            some paramT
          else some argT
      | some _, some argT, none => some argT
      | none, _, _ => some (paramTy.getD .unit)
      | _, _, _ => none
  | .previous => st.locals.lookup ev.key
  | .previousKey k => st.locals.lookup k
  | .arrayUpgrade deriv len derivPrefix substTypes
      substConsts =>
      (typeOfDerivTop ctx (snapshotOfState st derivPrefix)
        substTypes substConsts deriv).map fun elem =>
        .array elem len
  | .recorded => some ev.ty

/-- Replay a site's provenance events from the shared
table (sequence order, every origin recomputed) and
check the derived snapshot equals the recorded one. -/
@[reducible]
def localSnapshotOk (ctx : ValueCtx)
    (table : List LocalEvent) (seqs : List Nat)
    (pfx : String) (locals : List (String × TyRes)) :
    Bool :=
  let evs := seqs.filterMap fun seq =>
    table.find? (fun e => e.seq == seq)
  evs.length == seqs.length &&
  (let (ok, _, st) := evs.foldl
      (fun (acc : Bool × Nat × LocalState) ev =>
        let (ok, lastSeq, st) := acc
        let ok := ok && lastSeq < ev.seq + 1 &&
          (localOriginTy ctx st ev == some ev.ty)
        let st : LocalState :=
          ⟨assocSet st.locals ev.key ev.ty,
           match ev.aliasKey with
           | some aliasKey =>
               assocSet st.aliases aliasKey ev.key
           | none => st.aliases⟩
        (ok, ev.seq + 1, st))
      (true, 0, ⟨[], []⟩)
   ok && snapshotOfState st pfx == locals)

def bodySiteOk (ctx : ValueCtx) (table : List LocalEvent) (site : BodyTySite) : Bool :=
  let env := ctx.env
  let tenv := ctx.tenv
  localSnapshotOk ctx table site.localsProvenance
      site.localsPrefix site.locals &&
  match site.infer with
  | some (.struct name fields rest) =>
      site.kind == "struct-literal" &&
      fields.all (fun (_, t, d) =>
        typeOfDerivTop ctx site.locals site.substTypes
          site.substConsts d == some t) &&
      (match rest with
       | some (t, d) =>
           typeOfDerivTop ctx site.locals site.substTypes
             site.substConsts d == some t
       | none => true) &&
      (let (st, sc) := structSiteSubst tenv site name fields rest
       site.resolved == resolveTyTop env tenv st sc site.ty)
  | some (.enum variant qualified unit) =>
      (site.kind == "enum-unit" || site.kind == "enum-value") &&
      match enumSiteName tenv variant qualified unit with
      | some ename =>
          rawTyEq 100 site.ty (.path [ename] []) &&
          site.resolved ==
            resolveTyTop env tenv site.substTypes
              site.substConsts site.ty
      | none => false
  | none =>
      (site.kind == "cast" || site.kind == "assoc-const" ||
        site.kind == "let-ascription") &&
      site.resolved ==
        resolveTyTop env tenv site.substTypes site.substConsts
          site.ty

/-- Helper argument replay: field-alias parameter
resolution against the substitution so far, value
inference in argument order. Returns the final
substitution and whether every alias outcome matched. -/
def helperArgsGo (env : ConstEnv) (tenv : TypeEnv) :
    List HelperArg → List RawTy →
      List (String × TyRes) → List (String × Int) →
        Bool × List (String × TyRes) × List (String × Int)
  | [], _, st, sc => (true, st, sc)
  | .fieldAlias resolved :: args, params, st, sc =>
      let expected := match params.head? with
        | some pt => resolveTyTop env tenv st sc pt
        | none => none
      let (ok, st, sc) :=
        helperArgsGo env tenv args (params.drop 1) st sc
      (resolved == expected && ok, st, sc)
  | .localAlias :: args, params, st, sc =>
      helperArgsGo env tenv args (params.drop 1) st sc
  | .val ty _ :: args, params, st, sc =>
      let (st, sc) := match params.head? with
        | some pt => inferSubstTop tenv pt ty st sc
        | none => (st, sc)
      helperArgsGo env tenv args (params.drop 1) st sc

def helperCoerceOk (env : ConstEnv) (tenv : TypeEnv)
    (st : List (String × TyRes)) (sc : List (String × Int)) :
    List HelperArg → List RawTy →
      List (Option (Option TyRes)) → Bool
  | [], _, [] => true
  | .val _ _ :: args, pt :: params, some expected :: rest =>
      expected == resolveTyTop env tenv st sc pt &&
        helperCoerceOk env tenv st sc args params rest
  | _ :: args, _ :: params, none :: rest =>
      helperCoerceOk env tenv st sc args params rest
  | _ :: args, [], none :: rest =>
      helperCoerceOk env tenv st sc args [] rest
  | _, _, _ => false

def helperSiteOk (ctx : ValueCtx) (table : List LocalEvent)
    (site : HelperTySite) :
    Bool :=
  let env := ctx.env
  let tenv := ctx.tenv
  let sc0 := site.turboConsts ++ site.substConsts
  let (aliasOk, st, sc) := helperArgsGo env tenv site.args
    site.params site.substTypes sc0
  localSnapshotOk ctx table site.localsProvenance
      site.localsPrefix site.locals &&
  helperSiteSigOk ctx.sigs site &&
  site.args.all (fun a => match a with
    | .val t d =>
        typeOfDerivTop ctx site.locals site.substTypes
          site.substConsts d == some t
    | _ => true) &&
  aliasOk &&
  (match site.ret with
   | none => site.retResolved == some .unit
   | some ty =>
       site.retResolved == resolveTyTop env tenv st sc ty) &&
  helperCoerceOk env tenv st sc site.args site.params
    site.coerceResolved


/-- Whole raw check: classification reproduces the census,
abstraction reproduces every method guard/block and helper
block abstract AST, rendering predicates agree, method
metadata re-derives, helper closure selection re-derives
against the world-fn inventory, field payloads and method
signature resolution re-derive from the type environment,
hierarchy bind resolution re-derives from the raw
construct (a plain component has no binds and empty
substitutions), token renaming re-derives from the
pre-rename token trees, and every body-local / helper
type-resolution site re-derives. -/
def checkRaw (env : ConstEnv) (tenv : TypeEnv)
    (rawFields : List RawFieldDecl)
    (fields : List CensusField)
    (payloads : List (List TyRes))
    (rawBodies : List RawMethodDecl) (methods : List Method)
    (rawHelpers : List Raw) (helpers : List Helper)
    (allHelpers : List (String × List String))
    (hierarchy : Option RawHierarchy)
    (binds forwarded : List (String × String))
    (renames : List RawRename)
    (bodySites : List BodyTySite)
    (helperSites : List HelperTySite)
    (rawHelperSigs : List RawHelperSig)
    (localEvents : List LocalEvent) : Bool :=
  let ctx : ValueCtx :=
    ⟨env, tenv, fields, payloads, rawHelperSigs⟩
  (rawFields.mapM (classifyField env) == some fields) &&
  rawFields.all renderFieldOk &&
  rawFields.all (fun f => f.attrs.all renderAttrOk) &&
  fieldPayloadsOk env tenv rawFields payloads &&
  rawBodies.length == methods.length &&
  (rawBodies.zip methods).all (fun (b, m) =>
    abstractRaw b.guard == m.guard &&
    abstractRaw b.block == m.block &&
    methodMetaOk b m &&
    methodSigOk env tenv b m) &&
  rawHelpers.length == helpers.length &&
  (rawHelpers.zip helpers).all (fun (b, h) =>
    abstractRaw b == h.block) &&
  helperClosureOk methods helpers allHelpers &&
  helperSigsOk rawHelperSigs allHelpers &&
  renamesOk hierarchy fields methods renames &&
  bodySites.all (bodySiteOk ctx localEvents) &&
  helperSites.all (helperSiteOk ctx localEvents) &&
  (match hierarchy with
   | none =>
       binds.isEmpty && forwarded.isEmpty &&
         rawFields.all (fun f =>
           f.substTypes.isEmpty && f.substConsts.isEmpty) &&
         rawBodies.all (fun m =>
           m.substTypes.isEmpty && m.substConsts.isEmpty)
   | some hier =>
       hierarchyOk env tenv hier fields payloads methods
         rawFields rawBodies binds forwarded)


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
      "Next<Pending<u8>>", false, none, [], []⟩ &&
    renderFieldOk ⟨"h", [],
      .path ["CompHandle"] [.typeArg (.path ["Queue"] [])],
      "CompHandle<Queue>", false, none, [], []⟩ &&
    !renderFieldOk ⟨"h", [], .path ["Queue"] [],
      "CompHandle<Queue>", false, none, [], []⟩ := by decide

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
       .someR (.path (.cons (.seg "self") .nil) false), .nil,
       [.path ["usize"] [], .path ["u64"] []], none,
       [.int 64 false false], .unit, [], []⟩
      ⟨"enq", .callee, some .bypass, true, some "idx", true,
       .someE (.path "self" true), .nil⟩ &&
    methodMetaOk
      ⟨"make", [], [("cfg", some false)], false, .noneR, .nil, [.path ["Mystery"] []], none, [.unit], .unit, [], []⟩
      ⟨"make", .plain, none, false, none, false, .noneE, .nil⟩ &&
    !methodMetaOk
      ⟨"make", [], [("cfg", some false)], false, .noneR, .nil, [.path ["Mystery"] []], none, [.unit], .unit, [], []⟩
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


/-! Type-resolution/hierarchy mutation-control fixtures:
generic struct expansion with first-definition selection,
config/substitution precedence, width refusal, contract
caller marker resolution, instance substitution, and
bind resolution into forwarded vs internal maps with
broken-bind refusals. -/

def fixtureTypeEnv : TypeEnv where
  cfgTypes := [("T", some (.path ["u64"] []))]
  structs := [
    ⟨"Wrap", [("type", "T"), ("const", "W")],
      [("v", .path ["Bits"] [.typeArg (.path ["W"] [])]),
       ("x", .path ["T"] [])], none, [none], [none]⟩,
    ⟨"Wrap", [], [("y", .path ["bool"] [])], none, [], []⟩,
    ⟨"Pair", [], [], some [.path ["u8"] [], .path ["bool"] []],
      [], []⟩,
    ⟨"PipeValidCL", [("type", "T")], [], none, [none], []⟩,
    ⟨"LeafCL", [], [], none, [], []⟩,
    ⟨"Deflt", [("type", "T"), ("type", "P")],
      [("v", .path ["T"] []), ("p", .path ["P"] [])], none,
      [none, some (.tuple [])], []⟩]
  enums := [
    ⟨"State", [], [("Idle", []), ("Run", [.path ["u8"] []]) ],
      [[], [none]], [], []⟩]
  interfaces := [
    ⟨"QueueIfc", ["T"],
      [("enq", [.path ["T"] []], .tuple []),
       ("deq", [], .path ["T"] [])]⟩]

def fixtureValueCtx : ValueCtx where
  env := fixtureEnv
  tenv := fixtureTypeEnv
  fields := [⟨"req", .pending, none, none, none⟩,
    ⟨"q", .state, none, none, none⟩]
  payloads := [[.int 64 false false], [.int 8 false true]]
  sigs := [
    ⟨"h", ["T"], ["W"],
      [⟨"typed-ident", some "a",
        some (.path ["Bits"] [.typeArg (.path ["W"] [])])⟩,
       ⟨"typed-ident", some "b", some (.path ["T"] [])⟩,
       ⟨"typed-ident", some "c",
        some (.reference (.path ["u8"] []))⟩,
       ⟨"typed-other", none, some (.path ["bool"] [])⟩],
      some (.path ["T"] [])⟩,
    ⟨"widen", [], [],
      [⟨"receiver", none, none⟩,
       ⟨"typed-ident", some "x", some (.path ["u8"] [])⟩],
      some (.path ["u64"] [])⟩]

theorem resolve_ty_decisions :
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Wrap"]
          [.typeArg (.path ["u16"] []),
           .constArg (.lit "int" "8")]) =
      some (.struct "Wrap"
        (.cons (.field "v" (.int 8 false true))
          (.cons (.field "x" (.int 16 false false)) .nil))) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["T"] []) = some (.int 64 false false) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [("T", .bool)] []
        (.path ["T"] []) = some .bool &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Bits"] [.constArg (.lit "int" "0")]) = none &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Bits"] [.constArg (.lit "int" "129")]) = none &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Mystery"] []) = none &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Option"]
          [.typeArg (.path ["Poison"]
            [.typeArg (.path ["u8"] [])])]) =
      some (.option (.int 8 false false)) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.array (.path ["u8"] [])
          (.path (.cons (.seg "CAP2") .nil) false)) =
      some (.array (.int 8 false false) 5) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Pair"] []) =
      some (.tuple
        (.cons (.int 8 false false) (.cons .bool .nil))) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["State"] []) =
      some (.enum "State"
        (.cons (.variant "Idle" .nil)
          (.cons (.variant "Run"
            (.cons (.int 8 false false) .nil)) .nil))) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Deflt"] [.typeArg (.path ["u16"] [])]) =
      some (.struct "Deflt"
        (.cons (.field "v" (.int 16 false false))
          (.cons (.field "p" .unit) .nil))) &&
    resolveTyTop fixtureEnv fixtureTypeEnv [] []
        (.path ["Deflt"] []) = none &&
    contractArgRet fixtureEnv fixtureTypeEnv [] []
        (.path ["QueueIfcEnq"] [.typeArg (.path ["u32"] [])]) =
      some (.int 32 false false, .unit) &&
    contractArgRet fixtureEnv fixtureTypeEnv [] []
        (.path ["QueueIfc", "Deq"]
          [.typeArg (.path ["u32"] [])]) =
      some (.unit, .int 32 false false) &&
    deriveFieldPayloads fixtureEnv fixtureTypeEnv
        ⟨"send", [fixtureAttr "caller" "path" "" []],
          .path ["ContractCaller"]
            [.typeArg (.path ["QueueIfcEnq"]
              [.typeArg (.path ["u32"] [])])],
          "ContractCaller<QueueIfcEnq<u32>>",
          false, none, [], []⟩ =
      some [.int 32 false false, .unit] := by decide

/-- Signature refusal: plain method records unit with
resolve-ok clear; the same shape on a callee refuses. -/
theorem method_sig_resolution :
    methodSigOk fixtureEnv fixtureTypeEnv
      ⟨"make", [], [("cfg", some false)], true, .noneR, .nil,
       [.path ["Mystery"] []], none, [.unit], .unit, [], []⟩
      ⟨"make", .plain, none, false, none, false, .noneE, .nil⟩ &&
    !methodSigOk fixtureEnv fixtureTypeEnv
      ⟨"recv", [fixtureAttr "callee" "path" "" []],
       [("cfg", some false)], true, .noneR, .nil,
       [.path ["Mystery"] []], none, [.unit], .unit, [], []⟩
      ⟨"recv", .callee, none, false, none, true, .noneE, .nil⟩ := by
    decide

def fixtureRawMethod (name : String) (block : Raw) :
    RawMethodDecl :=
  ⟨name, [], [("msg", some true)], true, .noneR, block,
   [.path ["u64"] []], none, [.int 64 false false], .unit,
   [], []⟩

theorem hierarchy_bind_derivation :
    let sendField : RawFieldDecl :=
      ⟨"send", [fixtureAttr "caller" "path" "" []],
        .path ["Caller"]
          [.typeArg (.path ["u64"] []), .typeArg (.tuple [])],
        "Caller<u64,()>", false, none, [], []⟩
    let leafField : RawFieldDecl :=
      ⟨"leaf", [], .path ["CompHandle"]
          [.typeArg (.path ["LeafCL"] [])],
        "CompHandle<LeafCL>", false, none, [], []⟩
    let bindExpr : Raw :=
      .call (.path (.cons (.seg "bind") .nil) false)
        (.cons
          (.reference
            (.field
              (.methodCall "borrow_mut"
                (.path (.cons (.seg "top") .nil) false) .nil)
              "send" true))
          (.cons
            (.reference (.path (.cons (.seg "leaf") .nil) false))
            (.cons
              (.call
                (.path
                  (.cons (.seg "LeafCL")
                    (.cons (.seg "recv_ref") .nil)) false)
                .nil)
              .nil)))
    let hier : RawHierarchy :=
      ⟨"TopCL", [sendField, leafField],
        [("leaf", .path ["LeafCL"] [])],
        [.local (some "leaf")
            (some (.call
              (.path (.cons (.seg "add") .nil) false) .nil))
            false,
         .local (some "top")
            (some (.call
              (.path (.cons (.seg "cl_new") .nil) false)
              (.cons (.path (.cons (.seg "leaf") .nil) false)
                .nil)))
            true,
         .expr bindExpr]⟩
    let fields : List CensusField :=
      [⟨"send", .caller, none, none, none⟩,
       ⟨"leaf__req", .pending, none, none, none⟩]
    let payloads : List (List TyRes) :=
      [[.int 64 false false, .unit], [.int 64 false false]]
    let methods : List Method :=
      [⟨"leaf__recv", .callee, none, false, none, true,
        .noneE, .nil⟩]
    let rawBodies : List RawMethodDecl :=
      [fixtureRawMethod "leaf__recv" .nil]
    (match deriveInstances hier.topFields with
     | some insts => instancesEq insts hier.instances
     | none => false) &&
    instanceSubst fixtureEnv fixtureTypeEnv
        (.path ["PipeValidCL"] [.typeArg (.path ["T"] [])]) =
      some ([("T", .int 64 false false)], []) &&
    deriveBinds hier fields payloads methods rawBodies =
      some ([], [("send", "leaf__recv")]) &&
    deriveBinds hier fields payloads
        (⟨"forward", .once, none, false, none, true, .noneE,
          .nil⟩ :: methods)
        (fixtureRawMethod "forward"
            (.cons
              (.stmtExpr
                (.field (.path (.cons (.seg "self") .nil) false)
                  "send" true))
              .nil) :: rawBodies) =
      some ([("send", "leaf__recv")], []) &&
    deriveBinds hier fields
        [[.int 32 false false, .unit], [.int 64 false false]]
        methods rawBodies = none := by decide


/-! Body-renaming mutation-control fixtures: token
renaming inside macro groups, literal/other-field
non-renaming, struct-literal inference overriding the
ambient substitution, enum-variant selection, and
helper inference order. -/

theorem rename_tokens_decisions :
    renameOk
      ⟨"leaf__recv", [("req", "leaf__req"), ("recv", "leaf__recv")],
        [.group "Brace"
          [.ident "assert", .punct '!',
           .group "Parenthesis"
             [.ident "self", .punct '.', .ident "req",
              .punct '.', .ident "valid",
              .group "Parenthesis" []],
           .punct ';',
           .ident "self", .punct '.', .ident "other",
           .punct ';', .literal "\"self.req\""]],
        [.group "Brace"
          [.ident "assert", .punct '!',
           .group "Parenthesis"
             [.ident "self", .punct '.', .ident "leaf__req",
              .punct '.', .ident "valid",
              .group "Parenthesis" []],
           .punct ';',
           .ident "self", .punct '.', .ident "other",
           .punct ';', .literal "\"self.req\""]],
        some [.ident "self", .punct '.', .ident "req"],
        some [.ident "self", .punct '.', .ident "leaf__req"],
        none, none, none, none,
        .cons (.stmtExpr
          (.methodCall "valid"
            (.field (.path (.cons (.seg "self") .nil) false)
              "req" true) .nil)) .nil,
        .cons (.stmtExpr
          (.methodCall "valid"
            (.field (.path (.cons (.seg "self") .nil) false)
              "leaf__req" true) .nil)) .nil,
        some (.field (.path (.cons (.seg "self") .nil) false)
          "req" true),
        some (.field (.path (.cons (.seg "self") .nil) false)
          "leaf__req" true),
        none, none, none, none⟩ &&
    -- Reparse shape mutation: post shape not the rename of
    -- the pre shape (member left unrenamed) refuses.
    !renameOk
      ⟨"leaf__recv", [("req", "leaf__req")],
        [], [], none, none, none, none, none, none,
        .field (.path (.cons (.seg "self") .nil) false)
          "req" true,
        .field (.path (.cons (.seg "self") .nil) false)
          "req" true,
        none, none, none, none, none, none⟩ &&
    !renameOk
      ⟨"leaf__recv", [("req", "leaf__req")],
        [.ident "self", .punct '.', .ident "req"],
        [.ident "self", .punct '.', .ident "req"],
        none, none, none, none, none, none,
        .nil, .nil, none, none, none, none, none, none⟩ &&
    renamesOk none [] [] [] &&
    !renamesOk none [] []
      [⟨"leaf__recv", [], [], [], none, none, none, none,
        none, none, .nil, .nil, none, none, none, none,
        none, none⟩] := by decide

/-- Fixture binding events: `bv : Bits<8>` and `xv : u16`
declared, determining the fixture sites' snapshots. -/
def fixtureLocalEvents : List LocalEvent := [
  ⟨0, "", "bv", "bv", .int 8 false true,
    .declared (.path ["Bits"] [.constArg (.lit "int" "8")])
      [] [], none⟩,
  ⟨1, "", "xv", "xv", .int 16 false false,
    .declared (.path ["u16"] []) [] [], none⟩]


/-- Local-snapshot replay decisions: declared, value,
pattern (Some projection), previous-key alias override
replay to the recorded snapshot; a mutated origin type, a
mutated snapshot entry, out-of-order provenance, and a
dangling sequence index all refuse. -/
theorem local_snapshot_decisions :
    (let evs : List LocalEvent := fixtureLocalEvents ++ [
      ⟨2, "", "y", "y", .int 8 false true,
        .value (.path ["bv"] none) "" [] [], none⟩,
      ⟨3, "", "ov", "ov", .option (.int 8 false true),
        .declared (.path ["Option"]
          [.typeArg (.path ["Bits"]
            [.constArg (.lit "int" "8")])]) [] [], none⟩,
      ⟨4, "", "z", "z", .int 8 false true,
        .pattern (.path ["ov"] none)
          (.tupleStruct ["Some"] [.ident "z"]) "" [] [],
        none⟩,
      ⟨5, "h::", "a", "bv", .int 8 false true,
        .previousKey "bv", some "h::a"⟩]
     localSnapshotOk fixtureValueCtx evs [0, 1, 2, 3, 4] ""
        [("bv", .int 8 false true), ("ov",
          .option (.int 8 false true)),
         ("xv", .int 16 false false),
         ("y", .int 8 false true),
         ("z", .int 8 false true)] &&
     localSnapshotOk fixtureValueCtx evs [0, 5] "h::"
        [("a", .int 8 false true)] &&
     !localSnapshotOk fixtureValueCtx evs [0, 1, 2] ""
        [("bv", .int 8 false true),
         ("xv", .int 16 false false),
         ("y", .int 16 false false)] &&
     !localSnapshotOk fixtureValueCtx
        [⟨0, "", "bv", "bv", .int 8 false true,
          .declared (.path ["u8"] []) [] [], none⟩]
        [0] "" [("bv", .int 8 false true)] &&
     !localSnapshotOk fixtureValueCtx evs [1, 0] ""
        [("bv", .int 8 false true),
         ("xv", .int 16 false false)] &&
     !localSnapshotOk fixtureValueCtx evs [0, 99] ""
        [("bv", .int 8 false true)]) = true := by
  decide

theorem body_site_decisions :
    bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"struct-literal", .path ["Wrap"] [], [], [],
        some (.struct "Wrap"
          (.cons (.field "v" (.int 8 false true))
            (.cons (.field "x" (.int 16 false false)) .nil))),
        some (.struct "Wrap"
          [("v", .int 8 false true, .path ["bv"] none),
           ("x", .int 16 false false, .path ["xv"] none)]
          none),
        [("bv", .int 8 false true),
         ("xv", .int 16 false false)], "", [0, 1]⟩ &&
    !bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"struct-literal", .path ["Wrap"] [], [], [],
        some (.struct "Wrap"
          (.cons (.field "v" (.int 8 false true))
            (.cons (.field "x" (.int 64 false false)) .nil))),
        some (.struct "Wrap"
          [("v", .int 8 false true, .path ["bv"] none),
           ("x", .int 16 false false, .path ["xv"] none)]
          none),
        [("bv", .int 8 false true),
         ("xv", .int 16 false false)], "", [0, 1]⟩ &&
    -- Value-type mutation: recorded field type disagrees
    -- with the derivation tree (bv is Bits<8>, not u16).
    !bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"struct-literal", .path ["Wrap"] [], [], [],
        some (.struct "Wrap"
          (.cons (.field "v" (.int 8 false true))
            (.cons (.field "x" (.int 16 false false)) .nil))),
        some (.struct "Wrap"
          [("v", .int 16 false false, .path ["bv"] none),
           ("x", .int 16 false false, .path ["xv"] none)]
          none),
        [("bv", .int 8 false true),
         ("xv", .int 16 false false)], "", [0, 1]⟩ &&
    bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"cast",
        .path ["Bits"] [.typeArg (.path ["MAX"] [])], [], [],
        some (.int 4 false true), none, [], "", []⟩ &&
    bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"enum-unit", .path ["State"] [], [], [],
        some (.enum "State"
          (.cons (.variant "Idle" .nil)
            (.cons (.variant "Run"
              (.cons (.int 8 false false) .nil)) .nil))),
        some (.enum "Idle" none true), [], "", []⟩ &&
    !bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"enum-unit", .path ["State"] [], [], [],
        some (.enum "State"
          (.cons (.variant "Idle" .nil)
            (.cons (.variant "Run"
              (.cons (.int 8 false false) .nil)) .nil))),
        some (.enum "Run" none true), [], "", []⟩ &&
    bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"assoc-const", .path ["T"] [], [], [],
        some (.int 64 false false), none, [], "", []⟩ &&
    bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"let-ascription", .path ["Mystery"] [], [], [],
        none, none, [], "", []⟩ &&
    !bodySiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"let-ascription", .path ["Mystery"] [], [], [],
        some .bool, none, [], "", []⟩ := by decide

theorem helper_site_decisions :
    helperSiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"h",
        [.path ["Bits"] [.typeArg (.path ["W"] [])],
         .path ["T"] [],
         .reference (.path ["u8"] [])],
        some (.path ["T"] []),
        [.val (.int 8 false true) (.path ["bv"] none),
         .val (.int 16 false false) (.path ["xv"] none),
         .fieldAlias (some (.int 8 false false))],
        [], [], [],
        some (.int 16 false false),
        [some (some (.int 8 false true)),
         some (some (.int 16 false false)), none],
        [("bv", .int 8 false true),
         ("xv", .int 16 false false)], "", [0, 1]⟩ &&
    -- Signature transcription: inventory re-derives
    -- all_helpers; a site whose params disagree with the
    -- first definition refuses.
    helperSigsOk fixtureValueCtx.sigs
      [("h", ["a", "b", "c"]), ("widen", ["x"])] &&
    !helperSigsOk fixtureValueCtx.sigs
      [("h", ["a", "b"]), ("widen", ["x"])] &&
    !helperSiteSigOk fixtureValueCtx.sigs
      ⟨"h", [.path ["u8"] []], some (.path ["T"] []),
        [], [], [], [], none, [], [], "", []⟩ &&
    !helperSiteOk fixtureValueCtx fixtureLocalEvents
      ⟨"h",
        [.path ["Bits"] [.typeArg (.path ["W"] [])],
         .path ["T"] [],
         .reference (.path ["u8"] [])],
        some (.path ["T"] []),
        [.val (.int 8 false true) (.path ["bv"] none),
         .val (.int 16 false false) (.path ["xv"] none),
         .fieldAlias (some (.int 8 false false))],
        [], [], [],
        some (.int 64 false false),
        [some (some (.int 8 false true)),
         some (some (.int 16 false false)), none],
        [("bv", .int 8 false true),
         ("xv", .int 16 false false)], "", [0, 1]⟩ := by decide

/-- Batch capacity through the uppercase const shape and a
world const: `PendingBatch<u8, CAP2>` caps at 5. -/
theorem classify_batch_world_const :
    classifyField fixtureEnv
      ⟨"b", [fixtureAttr "pending" "list" "vis = pipe" []],
        .path ["PendingBatch"]
          [.typeArg (.path ["u8"] []),
           .typeArg (.path ["CAP2"] [])],
        "PendingBatch<u8,CAP2>", false, none, [], []⟩
      = some ⟨"b", .batch, some .pipe, none, some 5⟩ := by decide

/-- Frozen `Vec` family length comes from config, and
`bypass` wins the vis substring test. -/
theorem classify_vec_family_vis :
    classifyField fixtureEnv
      ⟨"slots",
        [fixtureAttr "pending" "list" "vis = pipe bypass" []],
        .path ["Vec"]
          [.typeArg (.path ["Pending"] [.typeArg (.path ["u8"] [])])],
        "Vec<Pending<u8>>", false, some 3, [], []⟩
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
        .path ["u64"] [], "u64", false, none, [], []⟩
      = some ⟨"g", .ghost, none, none, none⟩ := by decide

/-- Ghost without a default and plain without a config
value refuse. -/
theorem classify_refusals :
    classifyField fixtureEnv
      ⟨"g", [fixtureAttr "ghost" "path" "" []],
        .path ["u64"] [], "u64", false, none, [], []⟩ = none &&
    classifyField fixtureEnv
      ⟨"p", [], .path ["u64"] [], "u64", false, none, [], []⟩ = none &&
    classifyField fixtureEnv
      ⟨"n", [fixtureAttr "next" "path" "" []],
        .path ["Pending"] [.typeArg (.path ["u8"] [])],
        "Pending<u8>", false, none, [], []⟩ = none := by decide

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
