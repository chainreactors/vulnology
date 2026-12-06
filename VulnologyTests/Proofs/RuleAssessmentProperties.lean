import Vulnology.CWE.RuleAssessmentProperties

namespace VulnologyTests.Proofs.RuleAssessmentProperties

theorem convention_inspection_outside_applicability : (
open CWE in ∀ {A S E : Type} (a : Conventions.Assessment A S E),
  (∀ r ∈ a.approved, r.applies a.artifact = false) →
  ¬ InsufficientAdherenceToConventions a ∧ ¬ InappropriateSourceCodeStyle a
) :=
open CWE in fun a outside => by
  have excluded : ¬ InsufficientAdherenceToConventions a := by
    rintro ⟨r,approved,_,violated⟩
    simp [Conventions.Rule.violated, Conventions.Rule.check, outside r approved, Except.toOption] at violated
  exact ⟨excluded,fun style => excluded (sourceStyle_implies_convention style)⟩

end VulnologyTests.Proofs.RuleAssessmentProperties
