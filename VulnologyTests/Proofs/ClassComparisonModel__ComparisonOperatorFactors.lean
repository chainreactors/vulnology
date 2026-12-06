import Vulnology.CWE.ClassComparisonModel
import Vulnology.CWE.ComparisonOperatorFactors

namespace VulnologyTests.Proofs.ClassComparisonModel__ComparisonOperatorFactors

theorem case_486_to_1025_forbidden_operator_factor : (
open CWE in ∀ {Occurrence Entity Operator Result Factor : Type}
    (model : ClassComparison Occurrence Entity Operator Result)
    (factors : FactorComparison Occurrence Entity Result Factor) (factorOf : Operator → Factor)
    (site : Occurrence),
  model.operation.comparison = factors.comparison →
  (∀ operator result, model.operation.Applied site operator result → factors.examined site (factorOf operator)) →
  (∀ operator, model.classNameOperator site operator → ¬ factors.permitted site (factorOf operator)) →
  ComparisonOfClassesByName model site → ComparisonUsingWrongFactors factors site
) :=
fun model factors factorOf site same inspected forbidden ⟨_, operator, result, applied, kind⟩ => CWE.AppliedComparison.wrong_factor_of_applied same applied (inspected operator result applied) (forbidden operator kind)

end VulnologyTests.Proofs.ClassComparisonModel__ComparisonOperatorFactors
