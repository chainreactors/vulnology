import Vulnology.CWE.CWE675SingleOperation

namespace VulnologyTests.Proofs.CWE675SingleOperation

theorem case_675_repeatable_contract : (
∀ {R O T : Type} {c : CWE.OperationContext R O T} {r : R} {op : O} {t : T}, ¬ c.onceOnly r op → ¬ CWE.MultipleOperationsInSingleOperationContext c r op t
) :=
@CWE.repeatable_excludes_singleOperationViolation

end VulnologyTests.Proofs.CWE675SingleOperation
