import Vulnology.CWE.CookieOperationClient

namespace VulnologyTests.Proofs.CookieOperationClient

theorem case_565_to_602 : (
open CWE in ∀ {U V I X S F W A : Type} {m : CookieOperation U V I X} {i : I} {c : ClientTrust S F W A} {site : S} {field : F} (bad : RelianceOnCookieWithoutUserValidation m i) (applies : c.security.Applies site) (protects : c.protectsServer site) (code : c.clientCode site field) (align : ∀ j, m.relies i j → m.validFor m.user (m.setting i) = some false → ∃ original, c.security.CausedBypass site field original ∧ c.clientCheck site original = some false ∧ c.security.input.check site original = some false ∧ c.clientCheck site (c.security.input.actual site) ≠ some false), ClientSideEnforcementOfServerSideSecurity c site
) :=
by intros; apply CWE.CookieOperation.to_client_enforcement <;> assumption

end VulnologyTests.Proofs.CookieOperationClient
