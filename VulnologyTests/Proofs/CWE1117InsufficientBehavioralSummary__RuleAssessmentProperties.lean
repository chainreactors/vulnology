import Vulnology.CWE.CWE1117InsufficientBehavioralSummary
import Vulnology.CWE.RuleAssessmentProperties

namespace VulnologyTests.Proofs.CWE1117InsufficientBehavioralSummary__RuleAssessmentProperties

theorem case_1117_to_1078_approved_convention : (
open CWE in ∀ {C Finding Failure : Type} [DecidableEq C] (a : Conventions.Assessment (BehavioralSummary.Summary C) Finding Failure)
    (inspected : Conventions.InspectedRule a) (std : BehavioralSummary.Standard C),
  a.kind = .sourceCode → inspected.rule.facet.isStyle = true →
  (inspected.sites = [] → std.callable = a.artifact.callable → ∀ requirement ∈ std.required, requirement.review a.artifact = .adequate) →
  CallableWithInsufficientBehavioralSummary std a.artifact → InappropriateSourceCodeStyle a
) :=
open CWE in fun a inspected std sourceKind facet clean weak => inspected.style sourceKind facet (fun empty => by
  have conforming := clean empty
  obtain ⟨site,r,member,insufficient⟩ := weak
  rw [conforming site r member] at insufficient
  contradiction)

end VulnologyTests.Proofs.CWE1117InsufficientBehavioralSummary__RuleAssessmentProperties
