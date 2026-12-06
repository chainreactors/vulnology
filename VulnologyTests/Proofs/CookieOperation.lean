import Vulnology.CWE.CookieOperation

namespace VulnologyTests.Proofs.CookieOperation

theorem case_565_validated_setting : (
open CWE in ∀ {U V I X : Type} {m : CookieOperation U V I X} {actual : I} (check : m.performed actual → m.validFor m.user (m.setting actual) = some true), ¬ RelianceOnCookieWithoutUserValidation m actual
) :=
by intros; apply CWE.CookieOperation.assured <;> assumption

end VulnologyTests.Proofs.CookieOperation
