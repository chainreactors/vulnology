import Vulnology.CWE.ResourceAmplification
import Vulnology.CWE.EarlyAmplification
import Vulnology.CWE.ResourceAllocationModel
import Vulnology.CWE.BehaviorOrder

namespace CWE

/-- A legitimate expensive operation can be early despite costing less than
the excessive-use threshold, or despite requiring equivalent work. -/
theorem OperationAdmission.to_exchange {m : OperationAdmission I T} {x : ResourceExchange (I × T) R W}
    (impact : I → T → ResourceImpact R)
    (cause : ∀ i t, m.earlyAt i t → x.inducible (i,t) (impact i t))
    (excess : ∀ i t, m.earlyAt i t → x.excessive (i,t) (impact i t))
    (unpaid : ∀ i t, m.earlyAt i t → ¬ x.covers (i,t) (impact i t) (x.investment (i,t) (impact i t)))
    (proofRequired : ∀ i t, x.requiresAuthority (i,t) (impact i t) → m.clearedBefore i t)
    (h : EarlyAmplification m) : AsymmetricResourceConsumption x := by
  obtain ⟨i,t,early⟩ := h
  exact ⟨(i,t), impact i t, cause i t early, excess i t early, unpaid i t early,
    fun required => early.2.2.2 (proofRequired i t required)⟩

/-- A missing clearance may leave no second behavior. For the ordering
parent, identify two distinct actual, related behaviors in this execution,
and the independent requirement that the clearance precede the operation. -/
structure OperationAdmission.OrderEvidence (m : OperationAdmission I T) (b : ProductBehaviorOrder I T B)
    (i : I) (t : T) where
  check : T
  effectBehavior : B
  clearanceBehavior : B
  distinct : t ≠ check
  effect : b.performed i t effectBehavior
  verified : b.performed i check clearanceBehavior
  related : b.related i t check
  applies : m.clearance i t check
  aligned : (b.order i).before check t → (m.order i).before check t
  required : ∀ before, b.correctOrder i before → before check t

theorem OperationAdmission.to_behavior_order {m : OperationAdmission I T} {b : ProductBehaviorOrder I T B}
    (scope : ∀ i t, m.performed i t → b.inScope i ∧ b.feasible i)
    (observed : ∀ i t, m.earlyAt i t → Nonempty (m.OrderEvidence b i t))
    (h : EarlyAmplification m) : IncorrectBehaviorOrder b := by
  obtain ⟨i,t,early⟩ := h
  obtain ⟨inScope, feasible⟩ := scope i t early.1
  obtain ⟨e⟩ := observed i t early
  exact ⟨i,t,e.check,e.effectBehavior,e.clearanceBehavior,inScope,feasible,e.distinct,e.effect,e.verified,
    e.related,fun correct => early.2.2.2 ⟨e.check,e.applies,e.aligned (e.required _ correct)⟩⟩

/-- The charged transition is attributed to this inducible effect. A
production volume alone need not imply loss of control of a limited pool. -/
theorem ResourceExchange.to_limited_control {x : ResourceExchange O R W} {c : LimitedResourceControl S E R}
    (attributed : O → ResourceImpact R → List E → S → E → S → Prop)
    (observed : ∀ o q, x.unbalanced o q → ∃ h s e s', attributed o q h s e s' ∧
      TransitionSystem.Runs c.protocol.step c.initial h s ∧ c.protocol.step s e s' ∧
      (c.allocation s e s' q.resource ∨ c.maintenance s e s' q.resource))
    (loss : ∀ o q h s e s', x.unbalanced o q → attributed o q h s e s' →
      c.limited q.resource ∧ c.protocol.inScope s' q.resource ∧ ¬ c.protocol.controlled s' q.resource)
    (bad : AsymmetricResourceConsumption x) : ImproperLimitedResourceControl c := by
  obtain ⟨o,q,unbalanced⟩ := bad
  obtain ⟨h,s,e,s',bound,prior,step,charged⟩ := observed o q unbalanced
  exact ⟨h,s,e,s',q.resource,prior,step,charged,loss o q h s e s' unbalanced bound⟩

end CWE
