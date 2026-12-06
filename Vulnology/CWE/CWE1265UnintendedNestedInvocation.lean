import Vulnology.CWE.ReentrantInvocations

namespace CWE

/-- Belief and the original caller's preservation assumption are independent
inputs. Every call/effect is on one exact valid history. An effect at the nested
call's own index is allowed: the new frame need not exist before that entry.
Final restoration cannot erase a change that occurred during the call. -/
def UnintendedNestedNonReentrantInvocation
    (p : NestedInvocation Machine Event Frame Function Resource Value) (initial : Machine) : Prop :=
  ∃ (history : List (TransitionSystem.History.Move Machine Event)) (final : Machine)
      (i j k : Nat) (entry nested effect : TransitionSystem.History.Move Machine Event)
      (caller entryFrame parent nestedFrame effectFrame : Frame)
      (entryFunction nestedFunction : Function) (entryResource resource : Resource),
    TransitionSystem.History.Valid p.step initial history final ∧
    history[i]? = some entry ∧ history[j]? = some nested ∧ history[k]? = some effect ∧
    i < j ∧ j ≤ k ∧
    p.invokes entry.before entry.event entry.after caller entryFrame entryFunction entryResource ∧
    p.believedReentrant caller entryFunction ∧
    p.expectsUnchanged entry.before caller entryFunction resource ∧
    p.active nested.before caller ∧ p.active nested.before entryFrame ∧
    p.within nested.before entryFrame parent ∧
    p.invokes nested.before nested.event nested.after parent nestedFrame nestedFunction resource ∧
    p.nonReentrantFunction nestedFunction ∧
    p.active effect.before caller ∧ p.active effect.after caller ∧
    p.active effect.before entryFrame ∧ p.active effect.after entryFrame ∧
    (j = k ∨ p.active effect.before nestedFrame) ∧
    p.within effect.after nestedFrame effectFrame ∧
    p.effectBy effect.before effect.event effect.after effectFrame resource ∧
    p.value effect.before resource ≠ p.value effect.after resource ∧
    p.value entry.before resource ≠ p.value effect.after resource

theorem no_reentrant_belief_excludes_unintended_nested_call
    {p : NestedInvocation Machine Event Frame Function Resource Value} {initial}
    (none : ∀ caller function, ¬ p.believedReentrant caller function) :
    ¬ UnintendedNestedNonReentrantInvocation p initial := by
  rintro ⟨history,final,i,j,k,entry,nested,effect,caller,entryFrame,parent,nestedFrame,effectFrame,
    entryFunction,nestedFunction,entryResource,resource,valid,entryAt,nestedAt,effectAt,
    entryBefore,nestedBefore,invoked,belief,rest⟩
  exact none caller entryFunction belief

theorem no_preservation_assumption_excludes_unintended_nested_call
    {p : NestedInvocation Machine Event Frame Function Resource Value} {initial}
    (none : ∀ state caller function resource, ¬ p.expectsUnchanged state caller function resource) :
    ¬ UnintendedNestedNonReentrantInvocation p initial := by
  rintro ⟨history,final,i,j,k,entry,nested,effect,caller,entryFrame,parent,nestedFrame,effectFrame,
    entryFunction,nestedFunction,entryResource,resource,valid,entryAt,nestedAt,effectAt,
    entryBefore,nestedBefore,invoked,belief,assumption,rest⟩
  exact none entry.before caller entryFunction resource assumption

end CWE
