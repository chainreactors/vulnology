import Vulnology.Theories.Material
import Vulnology.CWE.ExternalReference
import Vulnology.CWE.ArchiveOperandSource
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ControlledReference.Archive

open FileOperandControl.Python

structure Review extends FileOperandControl.Python.Review where
  intendedEntries : Option (List Nat)
  deriving Lean.FromJson

inductive Error where
  | observation (reason : FileOperandControl.Python.Error) | unknownSphere | unknownEntry
  deriving DecidableEq

structure Evidence where
  observed : FileOperandControl.Python.Evidence
  intended : List Nat

abbrev Evidence.model (e : Evidence) : ControlledReference Bool String Nat where
  reference := { e.observed.model.reference with intended := fun _ r => r ∈ e.intended }
  externallyControlled := fun c p => e.observed.check = true ∧ e.observed.model.reference.supplied c p

/-- Resolution and use are tied to the actual open descriptor. The intended
entries are supplied by a separate review of the two-file archive. -/
private theorem at_iff (e : Evidence) (c : Bool) : ExternallyControlledReferenceToAnotherSphere e.model c ↔
    e.observed.check = true ∧ ∃ op, e.observed.call c = some op ∧ op.entry ∉ e.intended := by
  constructor
  · rintro ⟨_, _, _, _, ⟨controlled,_⟩, _, ⟨op, seen, _, rfl⟩, outside⟩
    exact ⟨controlled, op, seen, outside⟩
  · rintro ⟨controlled, op, seen, outside⟩
    have supplied : e.observed.model.reference.supplied c op.operand := by
      change (e.observed.call c).map ReadCall.operand = some op.operand
      rw [seen]; rfl
    have used : e.observed.uses c op.operand op.entry := ⟨op, seen, rfl, rfl⟩
    exact ⟨op.operand, op.entry, trivial, supplied, ⟨controlled,supplied⟩, used, used, outside⟩

abbrev Evidence.meaning (e : Evidence) := ∃ c, ExternallyControlledReferenceToAnotherSphere e.model c

private theorem outside_iff (call : Option ReadCall) (inside : List Nat) :
    (call.any (fun op => decide (op.entry ∉ inside))) = true ↔ ∃ op, call = some op ∧ op.entry ∉ inside := by
  cases call <;> simp

private def Evidence.check (e : Evidence) : Bool :=
  e.observed.check && [false,true].any (fun c => (e.observed.call c).any (fun op => decide (op.entry ∉ e.intended)))

private theorem correct (e : Evidence) : e.check = true ↔ e.meaning := by
  simp only [Evidence.check, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, outside_iff, Evidence.meaning, Bool.exists_bool, at_iff]
  exact and_or_left

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let e ← (FileOperandControl.Python.inspect r source sr rr a.toReview).mapError Error.observation
  let entries ← CheckedInput.require .unknownSphere a.intendedEntries
  if !entries.Nodup || entries.any (· ≥ r.files.length) then throw .unknownEntry
  return ⟨e, entries⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.meaning
  decideMeaning e := decidable_of_iff (e.check = true) (correct e)

end CWE.ControlledReference.Archive
