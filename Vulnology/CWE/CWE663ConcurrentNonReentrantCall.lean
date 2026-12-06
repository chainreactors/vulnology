import Vulnology.CWE.ReentrantInvocations

namespace CWE

/-- One exact feasible history contains the actual call and a competing
opportunity while that invocation is active. The second move witnesses a
possible continuation, not a requirement that it was observed. The same-function
branch requires no state change, damage, malicious actor, or second thread. -/
def ConcurrentNonReentrantCall
    (p : ConcurrentInvocation Machine Event Frame Function Resource) (initial : Machine) : Prop :=
  ∃ (history : List (TransitionSystem.History.Move Machine Event)) (final : Machine)
      (i j : Nat) (call opportunity : TransitionSystem.History.Move Machine Event)
      (caller original competitor : Frame) (function : Function) (resource : Resource),
    TransitionSystem.History.Valid p.step initial history final ∧
    history[i]? = some call ∧ history[j]? = some opportunity ∧ i < j ∧
    p.invokes call.before call.event call.after caller original function resource ∧
    p.nonReentrantFunction function ∧ p.active opportunity.before original ∧
    p.competing opportunity.before original competitor ∧
    ((∃ nested, p.invokes opportunity.before opportunity.event opportunity.after
        competitor nested function resource) ∨
      p.influences opportunity.before opportunity.event opportunity.after competitor resource)

theorem no_non_reentrant_calls_excludes_concurrent_call
    {p : ConcurrentInvocation Machine Event Frame Function Resource} {initial}
    (none : ∀ before event after caller frame function resource,
      p.invokes before event after caller frame function resource → ¬ p.nonReentrantFunction function) :
    ¬ ConcurrentNonReentrantCall p initial := by
  rintro ⟨_,_,_,_,call,_,caller,original,_,function,resource,_,_,_,_,invoked,nonReentrant,_⟩
  exact none call.before call.event call.after caller original function resource invoked nonReentrant

theorem no_competition_excludes_concurrent_call
    {p : ConcurrentInvocation Machine Event Frame Function Resource} {initial}
    (none : ∀ state original competitor, ¬ p.competing state original competitor) :
    ¬ ConcurrentNonReentrantCall p initial := by
  rintro ⟨_,_,_,_,_,opportunity,_,original,competitor,_,_,_,_,_,_,_,_,_,competes,_⟩
  exact none opportunity.before original competitor competes

end CWE
