import Vulnology.CWE.SessionArtifactModel
import Vulnology.CWE.SessionArtifactProperties

namespace CWE.SessionArtifactInterpretation

open SessionArtifactRuntime

variable {Artifact : Type} [DecidableEq Artifact]

/-- Bindings come from the complete actual output. The host supplies an
authenticated lifecycle for the same logical session keys; authentication is
not manufactured from a token or a successful-looking report. Rejected
batches retain a failure and cannot supply authenticated issuance evidence. -/
abbrev Bound (result : Result Artifact) (session : Key) (artifact : Artifact) : Prop :=
  ∃ outputs, result = .completed outputs ∧
    ∃ issued ∈ outputs, issued.creation.key = session ∧ issued.artifact = artifact

abbrev model
    (lifecycle : SessionLifecycle Key Key Nat (Option AuthenticationProtocol.Credential) Nat Nat)
    (result : Result Artifact) :
    SessionArtifactAssignment Key Key Nat (Option AuthenticationProtocol.Credential) Nat Nat Artifact where
  lifecycle := lifecycle
  inScope := fun session => ∃ artifact, Bound result session artifact
  provided := fun creation session artifact => creation = session ∧ Bound result session artifact
  bound := Bound result

theorem per_session_excludes_1467 (lifecycle inventory) :
    ¬ SingularAuthenticationArtifactForMultipleSessions
      (model lifecycle (evaluate (Selection.perSession (Artifact := Artifact)) inventory)) := by
  apply distinctSessionBindings_exclude_singularArtifact
  rintro first second artifact _ _ ⟨outputs, completed, one, oneIn, firstKey, firstArtifact⟩
    ⟨other, otherCompleted, two, twoIn, secondKey, secondArtifact⟩
  have same : other = outputs := Result.completed.inj (otherCompleted.symm.trans completed)
  subst other
  rcases completed_issuance completed with ⟨requests, _, actual⟩
  have keys := issue_unique_bindings actual one oneIn two twoIn (firstArtifact.trans secondArtifact.symm)
  exact firstKey.symm.trans (keys.trans secondKey)

theorem shared_artifact_covers_complete_output (lifecycle inventory) (artifact : Artifact)
    (events : ∀ creation session identity,
      lifecycle.AuthenticatedSession creation session identity → creation = session) :
    (model lifecycle (evaluate (.shared (some artifact)) inventory)).Shared artifact := by
  rintro creation session identity ⟨_, outputs, completed, issued, present, key, _⟩ authenticated
  rcases completed_issuance completed with ⟨requests, _, actual⟩
  have bound : Bound (evaluate (.shared (some artifact)) inventory) session artifact :=
    ⟨outputs, completed, issued, present, key, issue_shared_binding actual issued present⟩
  exact ⟨⟨events creation session identity authenticated, bound⟩, bound⟩

end CWE.SessionArtifactInterpretation
