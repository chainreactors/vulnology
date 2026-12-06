import Vulnology.CWE.CWE1116InaccurateSourceComments
import Vulnology.CWE.RuleAssessmentProperties

namespace VulnologyTests.Proofs.CWE1116InaccurateSourceComments__RuleAssessmentProperties

theorem case_1116_to_1078_approved_convention : (
open CWE in ∀ {P A V S Finding Failure : Type} [DecidableEq P] [DecidableEq V] (a : Conventions.Assessment (List (ClaimObservation.Claim P A V S) × ClaimObservation.Behavior P A V) Finding Failure)
    (inspected : Conventions.InspectedRule a) ,
  a.kind = .sourceCode → inspected.rule.facet.isStyle = true →
  (inspected.sites = [] → ∀ c ∈ a.artifact.1, c.portion = a.artifact.2.portion → ∀ v, a.artifact.2.observe c.aspect = some v → c.value = v) →
  InaccurateSourceCodeComment a.artifact.1 a.artifact.2 → InappropriateSourceCodeStyle a
) :=
open CWE in fun a inspected sourceKind facet clean weak => inspected.style sourceKind facet (fun empty => by
  have conforming := clean empty
  obtain ⟨c,member,contradictionAtSite⟩ := weak
  obtain ⟨portion,v,observed,different⟩ := (ClaimObservation.Claim.contradicted_iff c a.artifact.2).mp contradictionAtSite
  exact different (conforming c member portion v observed))

end VulnologyTests.Proofs.CWE1116InaccurateSourceComments__RuleAssessmentProperties
