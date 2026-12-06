import Vulnology.CWE.ObjectComparisonOperation
import Vulnology.CWE.ComparisonModel

namespace CWE.AppliedComparison

theorem wrong_factor_of_applied {Occurrence Entity Operator Result Factor : Type}
    {operation : AppliedComparison Occurrence Entity Operator Result}
    {factors : FactorComparison Occurrence Entity Result Factor}
    {site : Occurrence} {operator : Operator} {result : Result} {factor : Factor}
    (same : operation.comparison = factors.comparison)
    (applied : operation.Applied site operator result)
    (examined : factors.examined site factor) (forbidden : ¬ factors.permitted site factor) :
    ComparisonUsingWrongFactors factors site :=
  ⟨⟨result, same ▸ applied.1⟩, factor, examined, forbidden⟩

end CWE.AppliedComparison
