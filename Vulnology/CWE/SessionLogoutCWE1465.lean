import Vulnology.CWE.SessionModel
import Vulnology.CWE.SessionLogout

namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment : Type}

/-- CWE-1465, Variant, Incomplete. A real logout attempt fails to invalidate
the same established authenticated session. Other lifetime triggers alone
do not supply a logout attempt. -/
abbrev ImproperSessionInvalidationAfterLogout
    (m : SessionLogoutInvalidation Occurrence Session Identity Evidence Actor Moment)
    (creation trigger : Occurrence) (session : Session) : Prop :=
  ImproperSessionInvalidation m.invalidation creation trigger session ∧ m.attempted trigger session

theorem logoutInvalidation_implies_improperInvalidation
    {m : SessionLogoutInvalidation Occurrence Session Identity Evidence Actor Moment} {creation trigger session}
    (defect : ImproperSessionInvalidationAfterLogout m creation trigger session) :
    ImproperSessionInvalidation m.invalidation creation trigger session := defect.1

theorem effectiveTermination_excludes_improperLogoutInvalidation
    {m : SessionLogoutInvalidation Occurrence Session Identity Evidence Actor Moment} {creation trigger session}
    (terminated : m.invalidation.required trigger session → m.invalidation.terminated trigger session) :
    ¬ ImproperSessionInvalidationAfterLogout m creation trigger session :=
  fun defect => requiredSessionTermination_excludes_improperInvalidation terminated defect.1

theorem noLogoutAttempt_excludes_improperLogoutInvalidation
    {m : SessionLogoutInvalidation Occurrence Session Identity Evidence Actor Moment} {creation trigger session}
    (absent : ¬ m.attempted trigger session) :
    ¬ ImproperSessionInvalidationAfterLogout m creation trigger session := fun defect => absent defect.2

end CWE
