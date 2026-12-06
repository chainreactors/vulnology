import Vulnology.CWE.ArgumentOrder

namespace VulnologyTests.Proofs.ArgumentOrder

theorem case_683_contract_to_628 : (
open CWE in ∀ {C F A E O T V R : Type} {m : FunctionArgumentOrder C F A E O T V R} {c : C}, m.Refines → CWE.FunctionCallWithIncorrectOrderOfArguments m c → FunctionCallWithIncorrectlySpecifiedArguments m.arguments c
) :=
fun approval wrong => CWE.wrongOrder_implies_incorrectArguments approval wrong

end VulnologyTests.Proofs.ArgumentOrder
