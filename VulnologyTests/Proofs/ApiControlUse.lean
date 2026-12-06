import Vulnology.CWE.ApiControlUse

namespace VulnologyTests.Proofs.ApiControlUse

theorem case_475_required_call_outside : (
open CWE in ∀ {V O S : Type} {c : APIControl V} {called : O → V → Prop} {o : O} {actual : V}, UndefinedBehaviorForInputToAPI c → called o actual → c.admissible actual → c.designated ≠ some actual → ∀ (m : CallerSpecification.Model O Unit Unit V S) (standard : CallerSpecification.Origin) (spec : S), m.behavior spec = c.callerBehavior called → m.required o () () standard spec → c.behavior actual = .undefined ∧ ImproperFollowingOfSpecificationByCaller m o
) :=
@CWE.APIControl.required_call_outside

theorem case_475_guarded_actual_call : (
open CWE in ∃ (c : APIControl Bool) (m : CallerSpecification.Model Unit Unit Unit Bool Unit), UndefinedBehaviorForInputToAPI c ∧ m.required () () () .protocol () ∧ (m.behavior ()).performs () () () true ∧ ¬ ImproperFollowingOfSpecificationByCaller m ()
) :=
@CWE.APIControl.guarded_call_without_caller_violation

end VulnologyTests.Proofs.ApiControlUse
