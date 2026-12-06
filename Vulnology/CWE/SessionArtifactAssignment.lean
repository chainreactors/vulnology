import Vulnology.CWE.SessionModel

/-! Authentication artifacts are distinct from logical session identities.
The host approves the complete session scope (which may span applications),
actual authenticated creation and actual delivery/server binding. Equality of
Artifact includes its effective issuer and acceptance scope; equal displayed
bytes alone need not mean the same authentication artifact. Unknown inventory
is not an empty scope. No authentication, delivery or binding is inferred from
an audit label, a cookie report or an arbitrary pair of equal tokens. -/
namespace CWE

structure SessionArtifactAssignment
    (Occurrence Session Identity Evidence Actor Moment Artifact : Type) where
  lifecycle : SessionLifecycle Occurrence Session Identity Evidence Actor Moment
  inScope : Session → Prop
  provided : Occurrence → Session → Artifact → Prop
  bound : Session → Artifact → Prop

abbrev SessionArtifactAssignment.Authenticated
    (m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact)
    (session : Session) : Prop :=
  m.inScope session ∧ ∃ creation identity, m.lifecycle.AuthenticatedSession creation session identity

/-- Every actual authenticated session in the independently approved scope
receives and is bound to this artifact. Additional tokens cannot erase an
already established universal shared binding. No exploit is required. -/
abbrev SessionArtifactAssignment.Shared
    (m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact)
    (artifact : Artifact) : Prop :=
  ∀ creation session identity, m.inScope session →
    m.lifecycle.AuthenticatedSession creation session identity →
    m.provided creation session artifact ∧ m.bound session artifact

end CWE
