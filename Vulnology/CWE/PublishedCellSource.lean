import Vulnology.Theories.Material
import Vulnology.CWE.OncePublication
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PublishedCell

inductive Layout where | atomic | guarded
  deriving DecidableEq

def Layout.body (layout : Layout) : String :=
  let check := "\tif found := c.slot.Load(); found != nil {\n\t\treturn found\n\t}\n"
  "package palette\n\nimport (\n\t\"sync\"\n\t\"sync/atomic\"\n)\n\n" ++
    "type tag struct{ text string }\n\ntype cell struct {\n\tslot atomic.Pointer[tag]\n\tgate sync.Locker\n}\n\n" ++
    "func (c *cell) lookup(label string) *tag {\n" ++ (if layout == .atomic then check else "") ++
    "\tc.gate.Lock()\n\tdefer c.gate.Unlock()\n" ++ check ++
    "\tmade := &tag{text: label}\n\tc.slot.Store(made)\n\treturn made\n}\n"

structure Trial where
  first : String
  labels : List String
  sameSlot : List Bool
  locks : List Nat
  unlocks : List Nat
  deriving Lean.FromJson

def Trial.matches (t : Trial) (layout : Layout) : Bool :=
  let finalCount := if layout == .atomic then 2 else 3
  t.labels == List.replicate 3 t.first && t.sameSlot == [true,true,true] &&
    t.locks == [2,2,finalCount] && t.unlocks == [1,2,finalCount]

structure Report where
  format : String
  sourceRevision : String
  go : String
  go_sha256 : String
  entry : String
  bindings : List String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  toolRevision : String
  memoryModel : Option String
  freshUncopiedCell : Option Bool
  soleWriter : Option Bool
  commonMutex : Option Bool
  immutableAfterStore : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | wrongTool | wrongSource | wrongReport | wrongCallable | differentBody
  | missingOrder | wrongObservation | unknownOrdering | unprovedInitialState | unprovedOwnership | unprovedMutex | unprovedImmutability
  deriving DecidableEq

def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error Layout := do
  if r.format != "witness-go-published-cell/1" then throw .wrongFormat
  if r.go.toList.all Char.isWhitespace || !SourceDigest.isSha256 r.go_sha256 || r.go_sha256 != a.toolRevision then
    throw .wrongTool
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope.revision != sr then throw .wrongSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .wrongReport
  if r.entry != "(*cell).lookup" || a.scope.callable != r.entry || a.scope.language != "go" then throw .wrongCallable
  let layout ← match r.bindings with
    | ["atomic"] => pure Layout.atomic
    | ["guarded"] => pure Layout.guarded
    | _ => throw .differentBody
  if src != layout.body then throw .differentBody
  if r.trials.map Trial.first != ["amber","blue"] then throw .missingOrder
  if !r.trials.all (·.matches layout) then throw .wrongObservation
  if a.memoryModel != some "Go memory model (2022-06-06), sync/atomic.Pointer" then throw .unknownOrdering
  if a.freshUncopiedCell != some true then throw .unprovedInitialState
  if a.soleWriter != some true then throw .unprovedOwnership
  if a.commonMutex != some true then throw .unprovedMutex
  if a.immutableAfterStore != some true then throw .unprovedImmutability
  return layout

def Layout.plan : Layout → InitializationPlan Unit Unit
  | .atomic => .doubleCheck () ()
  | .guarded => .hold () (.test () (.use ()) (.initializeAndUse ()))

/-- Values contain allocation identity and immutable payload. All finite schedules
of the projected protocol are in scope, including either lock acquisition order. -/
def Layout.violation (layout : Layout) : Prop :=
  DoubleCheckedLocking layout.plan (OncePublication.protocol (Nat × String)) OncePublication.initial ()

def rule : SourceInspection.Rule Report Review Error Layout where
  inspect := inspect
  meaning := Layout.violation
  decideMeaning
    | .atomic => .isFalse (OncePublication.excludes _)
    | .guarded => .isFalse (InitializationPlan.guarded_outer_test _ _ _ _ _)

end CWE.PublishedCell
