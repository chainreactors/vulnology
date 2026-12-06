import Vulnology.CWE.AuthorizationObservation

namespace VulnologyTests.Proofs.AuthorizationObservation

theorem authorization_absent_observation : (
∀ {C : Type} {c : C} (o : CWE.Authorization.Observation c) (p : CWE.Authorization.Policy C), o.check = none → (CWE.MissingAuthorization (o.model p) () ↔ p.required c) ∧ ¬ CWE.IncorrectAuthorization (o.model p) () ∧ (CWE.ImproperAuthorization (o.model p) () ↔ CWE.MissingAuthorization (o.model p) ())
) :=
@CWE.Authorization.Observation.absent_iff

theorem authorization_performed_observation : (
∀ {C : Type} {c : C} (o : CWE.Authorization.Observation c) (p : CWE.Authorization.Policy C) {decision : Bool}, o.check = some decision → ¬ CWE.MissingAuthorization (o.model p) () ∧ (CWE.IncorrectAuthorization (o.model p) () ↔ p.required c ∧ ¬ (decision = true ↔ p.entitled c)) ∧ (CWE.ImproperAuthorization (o.model p) () ↔ CWE.IncorrectAuthorization (o.model p) ())
) :=
@CWE.Authorization.Observation.performed_iff

end VulnologyTests.Proofs.AuthorizationObservation
