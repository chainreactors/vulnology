import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.SessionLifecycle

namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment State Event : Type}

/-- CWE-1462, Class, Incomplete. A real transition of an actual user-related
session violates the approved lifecycle contract. No exploit is required. -/
abbrev ImproperSessionManagement
    (m : SessionManagement Occurrence Session Identity Evidence Actor Moment State Event)
    (creation : Occurrence) : Prop :=
  ∃ session trace state event next,
    m.lifecycle.created creation session ∧ m.lifecycle.userRelated session ∧ m.inScope session ∧
    TransitionSystem.Runs m.actual m.initial trace state ∧ m.session event = some session ∧
    m.actual state event next ∧ ¬ m.contract state event next

theorem compliantTransitions_exclude_improperSessionManagement
    {m : SessionManagement Occurrence Session Identity Evidence Actor Moment State Event} {creation}
    (compliant : ∀ state event next, m.actual state event next → m.contract state event next) :
    ¬ ImproperSessionManagement m creation := by
  rintro ⟨_, _, state, event, next, _, _, _, _, _, actual, rejected⟩
  exact rejected (compliant state event next actual)

namespace SessionManagement

variable {m : SessionManagement Occurrence Session Identity Evidence Actor Moment State Event}

def Reaches (m : SessionManagement Occurrence Session Identity Evidence Actor Moment State Event)
    (session : Session) (state : State) (event : Event) (next : State) : Prop :=
  (∃ trace, TransitionSystem.Runs m.actual m.initial trace state) ∧
    m.session event = some session ∧ m.actual state event next

theorem violation_at_transition {creation session state event next}
    (created : m.lifecycle.created creation session) (related : m.lifecycle.userRelated session)
    (scope : m.inScope session) (reached : m.Reaches session state event next)
    (violated : ¬ m.contract state event next) : ImproperSessionManagement m creation := by
  obtain ⟨⟨trace, run⟩, bound, actual⟩ := reached
  exact ⟨session, trace, state, event, next, created, related, scope, run, bound, actual, violated⟩

end SessionManagement

end CWE
