import Vulnology.CWE.FunctionArgumentsAssessment

namespace VulnologyTests.Proofs.FunctionArgumentsAssessment

theorem argument_component_approved_cwe_equivalence : (
open CWE CWE.FunctionArgumentsProtocol in ∀ (component : Component) registry program request invocation actual signature, registry invocation.callee = some signature → (component.meaning (model registry program request invocation actual) () ↔ component.allowed signature invocation.arguments ≠ true)
) :=
by intro component registry program request invocation actual signature approved; exact CWE.FunctionArgumentsProtocol.Component.approved_iff component (program := program) (actual := actual) approved

theorem argument_component_refines_complete_contract : (
open CWE CWE.FunctionArgumentsProtocol in ∀ (component : Component) (m : FunctionArguments Unit Callee Argument Unit Receipt Tag Value Variable), m.Refines → ∀ call, component.meaning m call → FunctionCallWithIncorrectlySpecifiedArguments m call
) :=
by intro component m approval call wrong; exact component.implies_arguments approval wrong

end VulnologyTests.Proofs.FunctionArgumentsAssessment
