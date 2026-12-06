import Vulnology.CWE.SessionArtifactModel

namespace VulnologyTests.Proofs.SessionArtifactModel

theorem case_1467_to_1462_binding_is_exclusive_at_issuance : (
open CWE in ∀ {O S I D A T K Q E : Type} (m : SessionArtifactAssignment O S I D A T K)
    (manager : SessionManagement O S I D A T Q E) (issue : O → E),
  m.lifecycle = manager.lifecycle →
  (∀ s, m.inScope s → manager.lifecycle.userRelated s ∧ manager.inScope s) →
  (∀ creation session identity artifact, m.lifecycle.AuthenticatedSession creation session identity →
    m.provided creation session artifact → ∃ state next, manager.Reaches session state (issue creation) next ∧
    (manager.contract state (issue creation) next → ∀ other, m.Authenticated other → m.bound other artifact → other = session)) →
  SingularAuthenticationArtifactForMultipleSessions m → ∃ creation, ImproperSessionManagement manager creation
) :=
by
  intro O S I D A T K Q E m manager issue same covers issuance
  rintro ⟨artifact, first, second, different, one, two, shared⟩
  obtain ⟨creation, identity, authenticated⟩ := one.2
  obtain ⟨otherCreation, otherIdentity, otherAuth⟩ := two.2
  have provided := (shared creation first identity one.1 authenticated).1
  have bound := (shared otherCreation second otherIdentity two.1 otherAuth).2
  obtain ⟨state, next, reached, exclusive⟩ := issuance creation first identity artifact authenticated provided
  obtain ⟨related, scope⟩ := covers first one.1
  exact ⟨creation, manager.violation_at_transition (same ▸ authenticated.1) related scope reached
    (fun ok => different (exclusive ok second two bound).symm)⟩

end VulnologyTests.Proofs.SessionArtifactModel
