import Vulnology.CWE.RuleAssessmentProperties
import Vulnology.CWE.CodingStandards

namespace CWE

/-- An applicable, independently approved coding rule for development has an
observed violation. Security impact, exploitation and a style facet are not
additional requirements. The catalogue discourages mapping to this Pillar. -/
def ImproperAdherenceToCodingStandards {Artifact Site Failure : Type}
    (model : CodingStandards.Model Artifact Site Failure) : Prop :=
  model.assessment.violatesRules model.isDevelopmentRule

instance {Artifact Site Failure : Type} (model : CodingStandards.Model Artifact Site Failure)
    [DecidablePred model.isDevelopmentRule] : Decidable (ImproperAdherenceToCodingStandards model) := by
  unfold ImproperAdherenceToCodingStandards
  infer_instance

end CWE
