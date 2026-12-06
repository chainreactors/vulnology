import Vulnology.CWE.SingleOperationSpecification

namespace VulnologyTests.Proofs.SingleOperationSpecification

theorem case_675_required_caller_contract : (
∀ {R O T S : Type} (c : CWE.OperationContext R O T) (r : R) (op : O) (t : T) (required : CWE.CallerSpecification.Origin → S → Prop), CWE.ImproperFollowingOfSpecificationByCaller (c.caller r op required) t ↔ CWE.MultipleOperationsInSingleOperationContext c r op t ∧ ∃ source spec, required source spec
) :=
@CWE.OperationContext.onceOnly_caller_iff

theorem case_675_no_caller_requirement : (
∀ {R O T S : Type} (c : CWE.OperationContext R O T) (r : R) (op : O) (t : T) (required : CWE.CallerSpecification.Origin → S → Prop), (∀ source spec, ¬ required source spec) → ¬ CWE.ImproperFollowingOfSpecificationByCaller (c.caller r op required) t
) :=
@CWE.OperationContext.no_applicable_onceOnly_requirement

end VulnologyTests.Proofs.SingleOperationSpecification
