import VulnologyExamples.ObjectComparisonExamples
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.ObjectComparisonExamples__ComparisonModel

theorem case_595_operator_factor_permitted : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in
  let observed := model .contents (.apply .references) copies ⟨.references, false⟩ rfl
  let factors : FactorComparison Unit _ Bool Unit :=
    ⟨observed.operation.comparison, fun _ _ => False, fun _ _ => True, fun _ _ => True⟩
  ComparisonOfReferencesInsteadOfContents observed () ∧ ¬ ComparisonUsingWrongFactors factors ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ⟨copies_missed, permittedFactors_exclude_wrongComparisonFactors (fun _ _ => trivial)⟩

end VulnologyTests.Proofs.ObjectComparisonExamples__ComparisonModel
