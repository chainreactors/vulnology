import Vulnology.CWE.SessionModel
import Vulnology.CWE.SessionArtifactAssignment

namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment Artifact : Type}

/-- CWE-1467, Base, Incomplete. The same actual authentication artifact is
provided and bound to EVERY authenticated session in the approved scope,
which contains at least two distinct authenticated logical sessions. A
collision between two sessions in a larger scope is insufficient by itself.
Different users or applications are allowed but are not required. -/
abbrev SingularAuthenticationArtifactForMultipleSessions
    (m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact) : Prop :=
  ∃ artifact first second, first ≠ second ∧
    m.Authenticated first ∧ m.Authenticated second ∧ m.Shared artifact

theorem singularArtifact_implies_two_actual_bindings
    {m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact}
    (defect : SingularAuthenticationArtifactForMultipleSessions m) :
    ∃ artifact first second, first ≠ second ∧ m.Authenticated first ∧ m.Authenticated second ∧
      m.bound first artifact ∧ m.bound second artifact := by
  rcases defect with ⟨artifact, first, second, different, one, two, shared⟩
  rcases one.2 with ⟨firstCreation, firstIdentity, firstAuthenticated⟩
  rcases two.2 with ⟨secondCreation, secondIdentity, secondAuthenticated⟩
  exact ⟨artifact, first, second, different, one, two,
    (shared _ _ _ one.1 firstAuthenticated).2, (shared _ _ _ two.1 secondAuthenticated).2⟩

theorem distinctSessionBindings_exclude_singularArtifact
    {m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact}
    (unique : ∀ first second artifact, m.Authenticated first → m.Authenticated second →
      m.bound first artifact → m.bound second artifact → first = second) :
    ¬ SingularAuthenticationArtifactForMultipleSessions m := by
  intro defect
  rcases singularArtifact_implies_two_actual_bindings defect with ⟨artifact, first, second, different, one, two, a, b⟩
  exact different (unique first second artifact one two a b)

theorem atMostOneAuthenticatedSession_excludes_singularArtifact
    {m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact}
    (single : ∀ first second, m.Authenticated first → m.Authenticated second → first = second) :
    ¬ SingularAuthenticationArtifactForMultipleSessions m := by
  rintro ⟨_, first, second, different, one, two, _⟩
  exact different (single first second one two)

/-- One authenticated in-scope session without this binding refutes a
particular universal candidate, even when a pair elsewhere shares it. -/
theorem absentSessionBinding_excludes_sharedArtifact
    {m : SessionArtifactAssignment Occurrence Session Identity Evidence Actor Moment Artifact}
    {session artifact} (authenticated : m.Authenticated session) (absent : ¬ m.bound session artifact) :
    ¬ m.Shared artifact := by
  rcases authenticated.2 with ⟨creation, identity, actual⟩
  exact fun shared => absent (shared creation session identity authenticated.1 actual).2

end CWE
