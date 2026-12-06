import VulnologyExamples.ClassComparisonExamples
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.ClassComparisonExamples__ComparisonModel

theorem case_486_operator_factor_permitted : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in
  let observed := model (.apply .classNames) same ⟨.classNames, true⟩ rfl
  let factors : FactorComparison Unit _ Bool Unit :=
    ⟨observed.operation.comparison, fun _ _ => False, fun _ _ => True, fun _ _ => True⟩
  ComparisonOfClassesByName observed () ∧ ¬ ComparisonUsingWrongFactors factors ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ⟨names_are_486 same, permittedFactors_exclude_wrongComparisonFactors (fun _ _ => trivial)⟩

end VulnologyTests.Proofs.ClassComparisonExamples__ComparisonModel
