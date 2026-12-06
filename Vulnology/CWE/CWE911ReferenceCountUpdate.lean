import Vulnology.CWE.ReferenceCounting
import Vulnology.CWE.CWE664ResourceControl
import Vulnology.Theories.TraceExtension

namespace CWE

variable {State Event Resource : Type}

/-- CWE-911: a reachable, actual accounting operation fails the independently
approved update rule of the same resource's management reference count.
No release, later use or leak is inferred from the numeric result. -/
def ImproperReferenceCountUpdate (m : ReferenceCounting State Event Resource) : Prop :=
  ∃ history before event after resource,
    TransitionSystem.Runs m.protocol.step m.initial history before ∧
    m.protocol.step before event after ∧ m.IncorrectAt before event after resource

theorem referenceCountUpdate_implies_resourceControl
    {m : ReferenceCounting State Event Resource}
    (aligned : ∀ before event after resource, m.protocol.step before event after →
      m.IncorrectAt before event after resource → ¬ m.protocol.controlled after resource)
    (wrong : ImproperReferenceCountUpdate m) : ImproperResourceControl m.protocol m.initial := by
  rcases wrong with ⟨history, before, event, after, resource, prior, step, violation⟩
  exact ⟨history ++ [event], after, prior.snoc step,
    fun safe => aligned _ _ _ _ step violation (safe resource violation.2.2.1)⟩

/-- Covers every finite execution; unexecuted source sites do not supply a
counterexample, and unreachable bad transitions do not invalidate the proof. -/
theorem approvedReachableCountUpdates_exclude_improperReferenceCountUpdate
    {m : ReferenceCounting State Event Resource}
    (updates : ∀ history before event after resource,
      TransitionSystem.Runs m.protocol.step m.initial history before →
      m.protocol.step before event after → m.manages before resource →
      m.accountsFor before event after resource → m.protocol.inScope after resource →
      m.approved resource event (m.count before resource) (m.count after resource)) :
    ¬ ImproperReferenceCountUpdate m := by
  rintro ⟨history, before, event, after, resource, prior, step, managed, accounted, scope, wrong⟩
  exact wrong (updates _ _ _ _ _ prior step managed accounted scope)

end CWE
