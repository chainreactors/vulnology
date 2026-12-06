import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.SessionTimeoutCWE1463

namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment : Type}

/-- CWE-1464, Base, Incomplete. The SAME authenticated session is not truly
invalidated when an independently approved lifetime event requires it.
Deleting a client artifact alone is not proof of server-side termination. -/
abbrev ImproperSessionInvalidation
    (m : SessionInvalidation Occurrence Session Identity Evidence Actor Moment)
    (creation trigger : Occurrence) (session : Session) : Prop :=
  ∃ identity, m.lifecycle.AuthenticatedSession creation session identity ∧
    m.inScope trigger ∧ m.reached trigger ∧ m.session trigger = some session ∧
    m.lifecycle.before (m.lifecycle.moment creation) (m.lifecycle.moment trigger) ∧
    m.required trigger session ∧ ¬ m.terminated trigger session

theorem requiredSessionTermination_excludes_improperInvalidation
    {m : SessionInvalidation Occurrence Session Identity Evidence Actor Moment} {creation trigger session}
    (terminated : m.required trigger session → m.terminated trigger session) :
    ¬ ImproperSessionInvalidation m creation trigger session := by
  rintro ⟨_, _, _, _, _, _, required, missing⟩
  exact missing (terminated required)

end CWE
