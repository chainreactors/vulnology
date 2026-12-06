import Vulnology.Theories.Material
import Vulnology.CWE.VariableExtraction
import Vulnology.CWE.NamespaceAccessObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.NamespaceExtraction
open NamespaceAccess

structure Review extends BindingReview where
  upstream : Option Bool
  validNames : Option (List String)
  deriving Lean.FromJson

structure Evidence extends BindingObservation where
  externalInput : Bool
  admitted : List String
  validNames : List String

def Evidence.model (e : Evidence) : NameExtraction Unit String String where
  externalOperand _ name := e.externalInput = true ∧ e.dynamic = true ∧ name = e.target
  assigned _ name destination := e.owner = .module ∧ e.operation = .write ∧ e.live = true ∧
    e.touched = true ∧ name = e.target ∧ destination = name
  guarded _ := True
  admits _ name := name ∈ e.admitted
  valid _ name := name ∈ e.validNames

def meaning (e : Evidence) := VariableExtractionError e.model () e.target e.target

theorem decision (e : Evidence) : meaning e ↔
    e.externalInput = true ∧ e.dynamic = true ∧ e.owner = .module ∧ e.operation = .write ∧
    e.live = true ∧ e.touched = true ∧
    ¬ (e.target ∈ e.admitted ∧ e.admitted.all e.validNames.contains = true) := by
  simp [meaning, VariableExtractionError, NameExtraction.validated, Evidence.model, List.all_eq_true, and_assoc]

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    let observed ← observeBinding r src sr rr a.toBindingReview
    let externalInput ← CheckedInput.require (.missingReview "upstream") a.upstream
    let validNames ← CheckedInput.require (.missingReview "validNames") a.validNames
    return ⟨observed, externalInput, r.allowed, validNames⟩
  meaning := meaning
  decideMeaning e := decidable_of_iff _ (decision e).symm

end CWE.NamespaceExtraction
