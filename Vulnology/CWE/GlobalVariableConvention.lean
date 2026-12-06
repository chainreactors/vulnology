import Vulnology.CWE.GlobalVariableReliance
import Vulnology.Mod.SourceConventions

namespace CWE.GlobalReliance

/-- For a product with a required convention on avoidable global accesses,
one offending access suffices as a reported location. -/
def convention (measure : List (Access B P R) → Nat) (maximum : Nat) :
    Conventions.Rule (Model B P R C) P Empty :=
  Conventions.reportedRule "global-variable-reliance" .general fun m =>
    if ExcessiveRelianceOnGlobalVariables m measure maximum then m.avoidable.map (·.point) else []

theorem approved_convention (assessment : Conventions.Assessment (Model B P R C) P Empty)
    (measure maximum) (approved : convention measure maximum ∈ assessment.approved)
    (excessive : ExcessiveRelianceOnGlobalVariables assessment.artifact measure maximum) :
    InsufficientAdherenceToConventions assessment := by
  refine ⟨convention measure maximum, approved, rfl, ?_⟩
  apply (Conventions.reportedRule_violated_iff _ _ _ _).mpr
  have present : assessment.artifact.avoidable ≠ [] := by
    intro absent
    simpa [absent] using excessive.1
  simpa [excessive] using present

theorem unapproved_boundary (m : Model B P R C) (measure maximum)
    (excessive : ExcessiveRelianceOnGlobalVariables m measure maximum) :
    ExcessiveRelianceOnGlobalVariables m measure maximum ∧
      ¬ InsufficientAdherenceToConventions (⟨m, .sourceCode, []⟩ : Conventions.Assessment _ P Empty) := by
  refine ⟨excessive, ?_⟩
  rintro ⟨rule, approved, _⟩
  exact List.not_mem_nil approved

end CWE.GlobalReliance
