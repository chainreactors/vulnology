import Vulnology.CWE.ArgumentCaller

namespace VulnologyTests.Proofs.ArgumentCaller

theorem case_628_to_573_argument_contract_required_for_the_actual_call : (
open CWE in ∀ {C F A E O T V R : Type} (m : FunctionArguments C F A E O T V R)
  (required : C → F → E → CallerSpecification.Origin → Prop) call,
  FunctionCallWithIncorrectlySpecifiedArguments m call →
  (∀ f args env outcome, m.Invoked call f args env outcome → ¬ m.correct call f args →
    ∃ authority, required call f env authority) →
  ImproperFollowingOfSpecificationByCaller (m.callerContract required) call
) :=
open CWE in fun _ _ _ bad applies => FunctionArguments.improperArguments_imply_callerViolation bad applies

end VulnologyTests.Proofs.ArgumentCaller
