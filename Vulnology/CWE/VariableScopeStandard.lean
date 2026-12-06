import Vulnology.CWE.CWE1126VariableScope
import Vulnology.Mod.CodingStandards

namespace CWE.VariableScope

/-- The project supplies the rule and its interpretation. Different checking
tools may report different site identifiers for the same declaration. -/
theorem implies_codingStandards [DecidableEq Scope]
    (model : CodingStandards.Model (VariableScope Scope Site) Location Failure)
    (rule : Conventions.Rule (VariableScope Scope Site) Location Failure)
    (encloses : Scope → Scope → Bool) (containsSite : Scope → Site → Bool)
    (locate : VariableScope Scope Site → Location)
    (approved : rule ∈ model.assessment.approved) (development : model.isDevelopmentRule rule)
    (implements : ∀ v, rule.check v = .ok
      (if DeclarationOfVariableWithUnnecessarilyWideScope v encloses containsSite then [locate v] else []))
    (wide : DeclarationOfVariableWithUnnecessarilyWideScope model.assessment.artifact encloses containsSite) :
    ImproperAdherenceToCodingStandards model := by
  apply (CodingStandards.violation_requires_approved_coding_rule_and_observed_sites model).mpr
  refine ⟨rule, approved, development, [locate model.assessment.artifact], ?_, by simp⟩
  simpa [wide] using implements model.assessment.artifact

end CWE.VariableScope
