import Vulnology.CWE.SessionModel

/-! An actual authentication-credential replacement and the sessions current
at that event. Identity is the stable account identity: changing a username
changes a credential, not the subject used to associate prior sessions.
The relation `committed` comes from actual effects, not a success report.
Credential can represent usernames, passwords, keys or other authentication
material without making those values part of the audit vocabulary. -/
namespace CWE

structure AuthenticationCredentialChange (Occurrence Identity Credential : Type) where
  committed : Occurrence → Identity → Credential → Credential → Prop

abbrev AuthenticationCredentialChange.Changed
    (m : AuthenticationCredentialChange Occurrence Identity Credential)
    (occurrence : Occurrence) (identity : Identity) : Prop :=
  ∃ before after, m.committed occurrence identity before after ∧ before ≠ after

structure SessionCredentialInvalidation (Occurrence Session Identity Evidence Actor Moment Credential : Type) where
  invalidation : SessionInvalidation Occurrence Session Identity Evidence Actor Moment
  credentials : AuthenticationCredentialChange Occurrence Identity Credential
  current : Occurrence → Session → Prop

end CWE
