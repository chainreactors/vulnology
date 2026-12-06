import Vulnology.CWE.StoredMembers
import Vulnology.Mod.SourceConventions

namespace CWE.StoredMembers

def convention : Conventions.Rule Evidence Member Empty where
  id := "serializable-stored-members"
  facet := .general
  applies := Evidence.eligible
  inspect e := .ok e.missing

theorem convention_iff (e : Evidence) : convention.violated e ↔ e.meaning := by
  rw [← e.correct]
  cases h : e.eligible <;>
    simp [convention, Conventions.Rule.violated, Conventions.Rule.check, Evidence.test, h, Except.mapError, Except.toOption]

theorem approved_implies_1076 (a : Conventions.Assessment Evidence Member Empty)
    (approved : convention ∈ a.approved) (bad : a.artifact.meaning) : InsufficientAdherenceToConventions a :=
  ⟨_, approved, rfl, (convention_iff _).mpr bad⟩

theorem without_approved_convention :
    ∃ e : Evidence, e.meaning ∧
      ¬ InsufficientAdherenceToConventions ⟨e, .sourceCode, ([] : List (Conventions.Rule Evidence Member Empty))⟩ := by
  obtain ⟨fields, bad, _⟩ := absent_value_boundary
  refine ⟨⟨true, fields, ⟨true, .streamFields, .declaredType⟩⟩, bad, ?_⟩
  rintro ⟨_, h, _⟩; cases h

end CWE.StoredMembers
