import Vulnology.CWE.CWE547HardCodedSecurityConstants
import Vulnology.CWE.RuleAssessmentProperties

namespace VulnologyTests.Proofs.CWE547HardCodedSecurityConstants__RuleAssessmentProperties

theorem case_547_to_1078_approved_convention : (
open CWE in ∀ {S V Symbol Finding Failure : Type}  (a : Conventions.Assessment (List (LiteralConstants.Use S V Symbol)) Finding Failure)
    (inspected : Conventions.InspectedRule a) (relevant : S → Prop),
  a.kind = .sourceCode → inspected.rule.facet.isStyle = true →
  (inspected.sites = [] → ∀ u ∈ a.artifact, relevant u.site → ∃ name, u.form = .symbolic name) →
  UseOfHardCodedSecurityRelevantConstants a.artifact relevant → InappropriateSourceCodeStyle a
) :=
open CWE in fun a inspected relevant sourceKind facet clean weak => inspected.style sourceKind facet (fun empty => by
  have conforming := clean empty
  obtain ⟨u,used,site,literal⟩ := weak
  obtain ⟨name,symbol⟩ := conforming u used site
  rw [literal] at symbol
  contradiction)

end VulnologyTests.Proofs.CWE547HardCodedSecurityConstants__RuleAssessmentProperties
