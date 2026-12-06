import Vulnology.CWE.PortBindingParents

namespace VulnologyTests.Proofs.PortBindingParents

theorem case_605_to_675 : (
open CWE CWE.PortBindingPolicy in ∀ {Q S N T R E : Type} {p : PortBindingPolicy Q S N T} {a b} {ops : Operations Q R E} {r first second} {once : R → Prop}, MultipleBindsToSamePort p a b → once r → ops.observed first = some a → ops.observed second = some b → ops.resource a = r → ops.resource b = r → MultipleOperationsInSingleOperationContext (occurrences p a b ops once) r () second
) :=
@CWE.PortBindingPolicy.to_single_operation

theorem case_605_to_666 : (
open CWE CWE.PortBindingPolicy in ∀ {Q S N T R E : Type} {p : PortBindingPolicy Q S N T} {a b} {ops : Operations Q R E} {r e} {scope forbidden : R → E → Prop}, MultipleBindsToSamePort p a b → ops.observed e = some b → ops.resource b = r → scope r e → forbidden r e → OperationInWrongPhase (phases p a b ops scope forbidden) r e
) :=
@CWE.PortBindingPolicy.to_wrong_phase

end VulnologyTests.Proofs.PortBindingParents
