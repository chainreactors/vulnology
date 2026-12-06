import Vulnology.CWE.BooleanExpression
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.BooleanExpression__CodingStandards

theorem case_570_to_710_inspected_rule : (
open CWE in ∀ {S I E Finding Failure : Type}  (m : CodingStandards.Model (BooleanExpressionEvaluation S I E) Finding Failure)
    (inspection : CodingStandards.Inspection m) (site : S),
  (inspection.sites = [] → ∀ e, m.assessment.artifact.sourceExpression site e → ∃ i, m.assessment.artifact.approvedInput site i ∧ m.assessment.artifact.evaluates site e i true) →
  ExpressionAlwaysFalse m.assessment.artifact site → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection site sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨_,e,origin,_,uniform⟩ := wrong
  obtain ⟨i,approved,observed⟩ := compliant e origin
  cases (uniform i approved).2 true observed)

theorem case_571_to_710_inspected_rule : (
open CWE in ∀ {S I E Finding Failure : Type}  (m : CodingStandards.Model (BooleanExpressionEvaluation S I E) Finding Failure)
    (inspection : CodingStandards.Inspection m) (site : S),
  (inspection.sites = [] → ∀ e, m.assessment.artifact.sourceExpression site e → ∃ i, m.assessment.artifact.approvedInput site i ∧ m.assessment.artifact.evaluates site e i false) →
  ExpressionAlwaysTrue m.assessment.artifact site → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection site sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨_,e,origin,_,uniform⟩ := wrong
  obtain ⟨i,approved,observed⟩ := compliant e origin
  cases (uniform i approved).2 false observed)

end VulnologyTests.Proofs.BooleanExpression__CodingStandards
