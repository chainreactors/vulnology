import Vulnology.CWE.SessionModel

namespace VulnologyTests.Proofs.SessionModel

theorem case_1463_to_1462_configuration_at_session_creation : (
open CWE in ∀ {O S I D A T Q E : Type} (m : SessionTimeoutConfiguration O S I D A T)
    (manager : SessionManagement O S I D A T Q E) (creationEvent : O → E) creation session state next,
  m.lifecycle = manager.lifecycle → manager.lifecycle.userRelated session → manager.inScope session →
  manager.Reaches session state (creationEvent creation) next →
  (manager.contract state (creationEvent creation) next → ∀ kind, m.required creation session kind →
    ∃ value, m.configured creation session kind = some value ∧ value ≤ m.maximum creation session kind) →
  InsufficientSessionTimeout m creation session → ImproperSessionManagement manager creation
) :=
by
  intro O S I D A T Q E m manager creationEvent creation session state next same related scope reached bounds bad
  have created : m.lifecycle.created creation session := by
    obtain ⟨_, _, authenticated, _⟩ := bad
    exact authenticated.1
  apply manager.violation_at_transition (same ▸ created) related scope reached
  exact fun ok => CWE.boundedConfiguredTimeouts_exclude_insufficientSessionTimeout (bounds ok) bad

theorem case_1464_to_1462_termination_at_the_reached_trigger : (
open CWE in ∀ {O S I D A T Q E : Type} (m : SessionInvalidation O S I D A T)
    (manager : SessionManagement O S I D A T Q E) (triggerEvent : O → E) creation trigger session state next,
  m.lifecycle = manager.lifecycle → manager.lifecycle.userRelated session → manager.inScope session →
  manager.Reaches session state (triggerEvent trigger) next →
  (manager.contract state (triggerEvent trigger) next → m.session trigger = some session →
    m.required trigger session → m.terminated trigger session) →
  ImproperSessionInvalidation m creation trigger session → ImproperSessionManagement manager creation
) :=
by
  intro O S I D A T Q E m manager triggerEvent creation trigger session state next same related scope reached terminates
  rintro ⟨identity, authenticated, _, _, bound, _, required, live⟩
  exact manager.violation_at_transition (same ▸ authenticated.1) related scope reached
    (fun approved => live (terminates approved bound required))

end VulnologyTests.Proofs.SessionModel
