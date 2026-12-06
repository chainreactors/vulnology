import Vulnology.CWE.RuleAssessmentProperties

namespace CWE.CodingStandards

/-- Reuse the artifact rule engine. Rule purpose is independently identified:
neither its identifier, its style facet, nor a failed inspection determines
whether it is a coding rule for development. -/
structure Model (Artifact Site Failure : Type) where
  assessment : Conventions.Assessment Artifact Site Failure
  isDevelopmentRule : Conventions.Rule Artifact Site Failure → Prop

/-- Interpret an independently approved policy whose complete rule set consists
of coding rules for development. This premise is part of the interpretation,
not inferred from arbitrary convention failure. The physical source policy
supports only explicit indentation, trailing-space and file-prologue rules. -/
abbrev ofDevelopmentRules {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Model Artifact Site Failure :=
  ⟨assessment, fun _ => True⟩

end CWE.CodingStandards
