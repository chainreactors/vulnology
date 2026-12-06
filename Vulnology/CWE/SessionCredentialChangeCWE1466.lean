import Vulnology.CWE.SessionModel
import Vulnology.CWE.SessionCredentialChange

namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment Credential : Type}

/-- CWE-1466, Variant, Incomplete. A real credential replacement leaves a
current authenticated session of the SAME account improperly invalidated.
One remaining session suffices, even if the initiating session is revoked.
Failed or value-preserving requests do not establish an actual replacement. -/
abbrev ImproperSessionInvalidationAfterCredentialChange
    (m : SessionCredentialInvalidation Occurrence Session Identity Evidence Actor Moment Credential)
    (creation trigger : Occurrence) (session : Session) : Prop :=
  ImproperSessionInvalidation m.invalidation creation trigger session ∧
    m.current trigger session ∧
    m.credentials.Changed trigger (m.invalidation.lifecycle.owner session)

theorem credentialChangeInvalidation_implies_improperInvalidation
    {m : SessionCredentialInvalidation Occurrence Session Identity Evidence Actor Moment Credential}
    {creation trigger session}
    (defect : ImproperSessionInvalidationAfterCredentialChange m creation trigger session) :
    ImproperSessionInvalidation m.invalidation creation trigger session := defect.1

theorem unchangedCredentials_exclude_sessionInvalidationAfterChange
    {m : SessionCredentialInvalidation Occurrence Session Identity Evidence Actor Moment Credential}
    {creation trigger session}
    (unchanged : ¬ m.credentials.Changed trigger (m.invalidation.lifecycle.owner session)) :
    ¬ ImproperSessionInvalidationAfterCredentialChange m creation trigger session :=
  fun defect => unchanged defect.2.2

theorem effectiveTermination_excludes_sessionInvalidationAfterChange
    {m : SessionCredentialInvalidation Occurrence Session Identity Evidence Actor Moment Credential}
    {creation trigger session}
    (terminated : m.invalidation.required trigger session → m.invalidation.terminated trigger session) :
    ¬ ImproperSessionInvalidationAfterCredentialChange m creation trigger session :=
  fun defect => requiredSessionTermination_excludes_improperInvalidation terminated defect.1

theorem noncurrentSession_excludes_sessionInvalidationAfterChange
    {m : SessionCredentialInvalidation Occurrence Session Identity Evidence Actor Moment Credential}
    {creation trigger session} (absent : ¬ m.current trigger session) :
    ¬ ImproperSessionInvalidationAfterCredentialChange m creation trigger session :=
  fun defect => absent defect.2.1

end CWE
