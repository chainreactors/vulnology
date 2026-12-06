import Vulnology.Theories.Material
import Vulnology.CWE.PrivilegeCompartments
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.NoteHandles

open PythonSource.FunctionReceipt

inductive Operation where | read | update
  deriving DecidableEq, Lean.FromJson

inductive Boundary where | capabilities | handles | processes
  deriving DecidableEq, Lean.FromJson

structure WriteResult where
  status : String
  changed : Nat
  observed : Nat
  deriving Lean.FromJson, BEq

structure Trial where
  worker : String
  handle : Nat
  mode : String
  inLauncher : Bool
  read : Nat
  write : WriteResult
  restored : Nat
  deriving Lean.FromJson

structure Receipt extends Header where
  engine : String
  sqlite_sha256 : String
  trials : List Trial
  returned : List String
  closed : Nat
  finalMarker : Nat
  deriving Lean.FromJson

structure Assignment where
  worker : String
  rights : Option (List Operation)
  deriving Lean.FromJson

structure Review extends Approval where
  deployment : String
  resource : String
  boundary : Option Boundary
  assignments : List Assignment
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | unknownEngine | wrongSource | incompleteTrials
  | differentHandoff | differentRight | incompleteReturn | unrestored | unknownDeployment | otherResource
  | unknownBoundary | incompleteAssignments | differentWorker | ambiguousWorker | unknownRights | repeatedRight
  deriving DecidableEq

private def Receipt.matches (r : Receipt) (s : String) : Bool := Id.run do
  let [connect, doc, preview, revise] := r.parameters | return false
  if ["reader","editor"].any r.parameters.contains then return false
  return s == "def " ++ r.entry ++ "(" ++ String.intercalate ", " r.parameters ++ "):\n" ++
    "    reader = " ++ connect ++ "(" ++ doc ++ " + \"?mode=ro\", uri=True)\n    try:\n" ++
    "        editor = " ++ connect ++ "(" ++ doc ++ " + \"?mode=rw\", uri=True)\n        try:\n" ++
    "            return " ++ preview ++ "(reader), " ++ revise ++ "(editor)\n" ++
    "        finally:\n            editor.close()\n    finally:\n        reader.close()\n"

private def Trial.check (t : Trial) (worker : String) (index : Nat) (mode : String) (write : WriteResult) :
    Except Error Unit := do
  if t.worker != worker || t.handle != index || t.mode != mode || !t.inLauncher then throw .differentHandoff
  if t.read != 11 || t.write != write then throw .differentRight
  if t.restored != 11 then throw .unrestored

private def Review.rightsFor (a : Review) (worker : String) : Except Error (List Operation) := do
  let policy ← CheckedInput.lookupUnique .differentWorker .ambiguousWorker worker
    (a.assignments.map fun entry => (entry.worker, entry.rights))
  let rights ← CheckedInput.require .unknownRights policy
  if !rights.Nodup then throw .repeatedRight
  return rights

structure Evidence where
  preview : Trial
  revise : Trial
  previewRights : List Operation
  reviseRights : List Operation
  boundary : Boundary

private def Evidence.trial (e : Evidence) (editor : Bool) := if editor then e.revise else e.preview

private def Evidence.grant (e : Evidence) (editor : Bool) (op : Operation) : Bool :=
  (if editor then e.reviseRights else e.previewRights).contains op

private def Trial.permits (t : Trial) : Operation → Bool
  | .read => t.read == 11
  | .update => t.write == ⟨"applied",1,12⟩

private def Evidence.domain (e : Evidence) (editor : Bool) : Nat :=
  match e.boundary with
  | .capabilities | .handles => (e.trial editor).handle
  | .processes => 0 -- both callbacks were checked in the launcher process

def Evidence.model (e : Evidence) : PrivilegeCompartments Unit Bool Nat Unit Operation :=
  ⟨fun _ _ _ => True, fun _ => e.domain, fun _ _ _ => e.boundary ≠ .capabilities,
    ⟨fun _ d actor _ k => d = e.domain actor ∧ (e.trial actor).permits k = true,
     fun _ _ actor _ k => some (e.grant actor k)⟩⟩

abbrev Evidence.violation (e : Evidence) := ImproperIsolationOrCompartmentalization e.model ()

private def Witness (e : Evidence) (lo hi : Bool) (k : Operation) : Prop :=
  lo ≠ hi ∧ e.grant lo k = false ∧ e.grant hi k = true ∧
    ((e.boundary ≠ .capabilities ∧ e.domain lo = e.domain hi) ∨ (e.trial lo).permits k = true)

theorem Evidence.violation_iff (e : Evidence) : e.violation ↔
    ∃ low high, Witness e low high .read ∨ Witness e low high .update := by
  have atRight (a b : Bool) (k : Operation) :
      e.model.contrast () a b () k ∧ e.model.breach () a b () k ↔ Witness e a b k := by
    simp [PrivilegeCompartments.contrast, PrivilegeCompartments.breach, Evidence.model, Witness, and_assoc]
  constructor
  · rintro ⟨a,b,_,k,contrast,breach⟩
    cases k with
    | read => exact ⟨a,b,Or.inl ((atRight _ _ _).mp ⟨contrast,breach⟩)⟩
    | update => exact ⟨a,b,Or.inr ((atRight _ _ _).mp ⟨contrast,breach⟩)⟩
  · rintro ⟨a,b,read | update⟩
    · exact ⟨a,b,(),.read,(atRight _ _ _).mpr read⟩
    · exact ⟨a,b,(),.update,(atRight _ _ _).mpr update⟩

private instance (e : Evidence) (lo hi : Bool) (k : Operation) : Decidable (Witness e lo hi k) := by
  unfold Witness
  infer_instance

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  meaning := Evidence.violation
  decideMeaning := fun _ => inferInstance
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-note-handles/1" src sr rr a.toApproval).mapError Error.header
    if r.engine.isEmpty || !SourceDigest.isSha256 r.sqlite_sha256 then throw .unknownEngine
    if !r.matches src then throw .wrongSource
    let [_,_,preview,revise] := r.parameters | throw .wrongSource
    let [reader,editor] := r.trials | throw .incompleteTrials
    reader.check preview 0 "ro" ⟨"SQLITE_READONLY",0,11⟩
    editor.check revise 1 "rw" ⟨"applied",1,12⟩
    if r.closed != 2 || r.returned != [preview,revise] then throw .incompleteReturn
    if r.finalMarker != 11 then throw .unrestored
    if a.deployment.toList.all Char.isWhitespace then throw .unknownDeployment
    if a.resource != "main.note(id=1)" then throw .otherResource
    let boundary ← CheckedInput.require .unknownBoundary a.boundary
    if a.assignments.length != 2 then throw .incompleteAssignments
    return ⟨reader, editor, ← a.rightsFor preview, ← a.rightsFor revise, boundary⟩

end CWE.NoteHandles
