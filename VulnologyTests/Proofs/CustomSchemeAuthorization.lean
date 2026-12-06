import Vulnology.CWE.CustomSchemeAuthorization

namespace VulnologyTests.Proofs.CustomSchemeAuthorization

theorem case_939_caller_population : (
open CWE CWE.CustomScheme in ∀ custom installed actors delivered intended, ImproperAuthorizationInHandlerForCustomURLScheme (population custom installed actors delivered intended) ↔ custom = true ∧ installed = true ∧ ∃ a ∈ actors, a ∉ intended ∧ a ∈ delivered
) :=
CWE.CustomScheme.population_iff

theorem case_939_action_reach : (
open CWE CWE.CustomScheme in ∀ {A : Type} {h : Handler A} {effect : A → Prop}, ImproperAuthorizationInHandlerForCustomURLScheme h → (∀ a, h.callers.effective a → effect a) → ∃ a, ¬ h.callers.intended a ∧ effect a
) :=
@CWE.CustomScheme.possible_effect

end VulnologyTests.Proofs.CustomSchemeAuthorization
