import Vulnology.CWE.ArgumentCaller
import VulnologyExamples.FunctionArgumentsExamples

namespace VulnologyTests.Proofs.ArgumentCaller__FunctionArgumentsExamples

theorem case_628_and_573_required_protocol_operand_order : (
open CWE CWE.FunctionArgumentsExamples in
  FunctionCallWithIncorrectlySpecifiedArguments orderModel () ∧
  ImproperFollowingOfSpecificationByCaller (orderModel.callerContract
    (fun _ _ _ authority => authority = .protocol)) ()
) :=
open CWE CWE.FunctionArguments CWE.FunctionArgumentsExamples in ⟨order_wrong, improperArguments_imply_callerViolation order_wrong (fun _ _ _ _ _ _ => ⟨.protocol, rfl⟩)⟩

theorem case_628_independent_argument_policy_without_a_caller_obligation : (
open CWE CWE.FunctionArgumentsExamples in
  FunctionCallWithIncorrectlySpecifiedArguments orderModel () ∧
  ¬ ImproperFollowingOfSpecificationByCaller (orderModel.callerContract (fun _ _ _ _ => False)) ()
) :=
open CWE CWE.FunctionArgumentsExamples in ⟨order_wrong, SpecifiedBehavior.no_requirements_excludes_attribution (fun _ _ _ _ => id)⟩

end VulnologyTests.Proofs.ArgumentCaller__FunctionArgumentsExamples
