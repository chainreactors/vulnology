import Vulnology.CWE.StorageMethodSet
import Vulnology.Mod.CodingStandards

namespace CWE.StorageMethods

def Rule.standard (q : Rule) : Conventions.Rule Evidence Nat Empty where
  id := match q with | .serialization => "storage-serializer" | .comparison => "storage-comparison"
  facet := .general
  applies := Evidence.eligible
  inspect e := .ok (q.missing e)

theorem Rule.standard_iff (q : Rule) (e : Evidence) : (q.standard).violated e ↔ q.meaning e := by
  rw [← q.correct]
  cases h : e.eligible <;>
    simp [Conventions.Rule.violated, Conventions.Rule.check, standard, test, h, Except.mapError, Except.toOption]

theorem serialization_implies_710 (m : CodingStandards.Model Evidence Nat Empty)
    (approved : Rule.serialization.standard ∈ m.assessment.approved)
    (coding : m.isDevelopmentRule Rule.serialization.standard)
    (bad : Rule.serialization.meaning m.assessment.artifact) : ImproperAdherenceToCodingStandards m :=
  ⟨_, approved, coding, (Rule.serialization.standard_iff _).mpr bad⟩

theorem comparison_implies_1076 (a : Conventions.Assessment Evidence Nat Empty)
    (approved : Rule.comparison.standard ∈ a.approved)
    (bad : Rule.comparison.meaning a.artifact) : InsufficientAdherenceToConventions a :=
  ⟨_, approved, rfl, (Rule.comparison.standard_iff _).mpr bad⟩

/-- The storage obligation can fail even when the artifact has no approved convention. -/
theorem unapproved_storage_operations :
    ∃ e : Evidence, Rule.serialization.meaning e ∧ Rule.comparison.meaning e ∧
      ¬ InsufficientAdherenceToConventions ⟨e, .sourceCode, ([] : List (Conventions.Rule Evidence Nat Empty))⟩ ∧
      ¬ ImproperAdherenceToCodingStandards (CodingStandards.ofDevelopmentRules
        ⟨e, .sourceCode, ([] : List (Conventions.Rule Evidence Nat Empty))⟩) := by
  refine ⟨⟨0, true, [1], []⟩, (Rule.serialization.correct _).mp rfl, (Rule.comparison.correct _).mp rfl, ?_, ?_⟩
  all_goals rintro ⟨_, h, _⟩; cases h

end CWE.StorageMethods
