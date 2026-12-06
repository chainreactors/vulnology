import Vulnology.CWE.AmplificationParents

namespace VulnologyTests.Proofs.AmplificationParents

theorem case_408_to_405_same_effect : (
open CWE in ∀ {I T R W : Type} {m : OperationAdmission I T} {x : ResourceExchange (I × T) R W} (impact : I → T → ResourceImpact R), (∀ i t, m.earlyAt i t → x.inducible (i,t) (impact i t)) → (∀ i t, m.earlyAt i t → x.excessive (i,t) (impact i t)) → (∀ i t, m.earlyAt i t → ¬ x.covers (i,t) (impact i t) (x.investment (i,t) (impact i t))) → (∀ i t, x.requiresAuthority (i,t) (impact i t) → m.clearedBefore i t) → EarlyAmplification m → AsymmetricResourceConsumption x
) :=
fun impact cause excess unpaid auth early => CWE.OperationAdmission.to_exchange impact cause excess unpaid auth early

theorem case_408_to_696_two_actual_events : (
open CWE in ∀ {I T B : Type} {m : OperationAdmission I T} {b : ProductBehaviorOrder I T B}, (∀ i t, m.performed i t → b.inScope i ∧ b.feasible i) → (∀ i t, m.earlyAt i t → Nonempty (m.OrderEvidence b i t)) → EarlyAmplification m → IncorrectBehaviorOrder b
) :=
fun scope observed early => CWE.OperationAdmission.to_behavior_order scope observed early

theorem case_405_to_400_attributed_charge : (
open CWE in ∀ {O R W S E : Type} {x : ResourceExchange O R W} {c : LimitedResourceControl S E R} (attributed : O → ResourceImpact R → List E → S → E → S → Prop), (∀ o q, x.unbalanced o q → ∃ h s e t, attributed o q h s e t ∧ TransitionSystem.Runs c.protocol.step c.initial h s ∧ c.protocol.step s e t ∧ (c.allocation s e t q.resource ∨ c.maintenance s e t q.resource)) → (∀ o q h s e t, x.unbalanced o q → attributed o q h s e t → c.limited q.resource ∧ c.protocol.inScope t q.resource ∧ ¬ c.protocol.controlled t q.resource) → AsymmetricResourceConsumption x → ImproperLimitedResourceControl c
) :=
fun attributed observed loss bad => CWE.ResourceExchange.to_limited_control attributed observed loss bad

end VulnologyTests.Proofs.AmplificationParents
