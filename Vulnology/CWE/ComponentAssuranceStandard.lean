import Vulnology.CWE.ComponentTrustReview
import Vulnology.Mod.CodingStandards

namespace CWE.ComponentTrust

def assuranceRule : Conventions.Rule Review Aspect Error where
  id := "required-component-assurance"
  facet := .general
  applies _ := true
  inspect review := review.check.map fun checked =>
    checked.required.filter (fun a => checked.status a == some false)

theorem inadequate_assurance_implies_710 (m : CodingStandards.Model Review Aspect Error)
    (checked : m.assessment.artifact.check = .ok m.assessment.artifact)
    (approved : assuranceRule ∈ m.assessment.approved) (coding : m.isDevelopmentRule assuranceRule)
    (insufficient : m.assessment.artifact.meaning) : ImproperAdherenceToCodingStandards m := by
  refine ⟨_, approved, coding, ?_⟩
  obtain ⟨a, required, failed⟩ := List.any_eq_true.mp ((Review.correct _).mpr insufficient)
  have present : a ∈ m.assessment.artifact.required.filter (fun x => m.assessment.artifact.status x == some false) :=
    List.mem_filter.mpr ⟨required, failed⟩
  simp [Conventions.Rule.violated, Conventions.Rule.check, assuranceRule, checked, Except.map,
    Except.mapError, Except.toOption, List.isEmpty_iff, List.ne_nil_of_mem present]

theorem inadequate_without_development_rule :
    ∃ r : Review, r.meaning ∧ ¬ ImproperAdherenceToCodingStandards
      (CodingStandards.ofDevelopmentRules ⟨r, .sourceCode, ([] : List (Conventions.Rule Review Aspect Error))⟩) := by
  let r : Review := ⟨[.reliability], [⟨.reliability, false⟩]⟩
  refine ⟨r, (r.correct).mp rfl, ?_⟩
  rintro ⟨_, empty, _⟩
  cases empty

end CWE.ComponentTrust
