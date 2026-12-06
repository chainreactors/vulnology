import Vulnology.CWE.FunctionArguments

namespace VulnologyTests.Proofs.FunctionArguments

theorem case_685_contract_to_628 : (
open CWE in ∀ {C F A E O T V R : Type} {m : FunctionArguments C F A E O T V R} {c : C}, m.Refines → CWE.FunctionCallWithIncorrectNumberOfArguments m c → FunctionCallWithIncorrectlySpecifiedArguments m c
) :=
fun approval wrong => CWE.wrongCount_implies_incorrectArguments approval wrong

theorem case_686_contract_to_628 : (
open CWE in ∀ {C F A E O T V R : Type} {m : FunctionArguments C F A E O T V R} {c : C}, m.Refines → CWE.FunctionCallWithIncorrectArgumentType m c → FunctionCallWithIncorrectlySpecifiedArguments m c
) :=
fun approval wrong => CWE.wrongType_implies_incorrectArguments approval wrong

theorem case_687_contract_to_628 : (
open CWE in ∀ {C F A E O T V R : Type} {m : FunctionArguments C F A E O T V R} {c : C}, m.Refines → CWE.FunctionCallWithIncorrectlySpecifiedArgumentValue m c → FunctionCallWithIncorrectlySpecifiedArguments m c
) :=
fun approval wrong => CWE.wrongValue_implies_incorrectArguments approval wrong

theorem case_688_contract_to_628 : (
open CWE in ∀ {C F A E O T V R : Type} {m : FunctionArguments C F A E O T V R} {c : C}, m.Refines → CWE.FunctionCallWithIncorrectVariableOrReferenceAsArgument m c → FunctionCallWithIncorrectlySpecifiedArguments m c
) :=
fun approval wrong => CWE.wrongReference_implies_incorrectArguments approval wrong

end VulnologyTests.Proofs.FunctionArguments
