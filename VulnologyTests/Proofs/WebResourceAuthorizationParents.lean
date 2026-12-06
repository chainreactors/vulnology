import Vulnology.CWE.WebResourceAuthorizationParents

namespace VulnologyTests.Proofs.WebResourceAuthorizationParents

theorem case_425_to_862 : (
open CWE CWE.WebResourceAuthorization in ∀ {R : Type} {m : Model R} {r}, DirectRequest m r → (∀ d, m.authorization.check r = some d → (d = true → m.authorization.access.intended r) ∧ (m.authorization.access.effective r → d = true)) → MissingAuthorization m.authorization r
) :=
CWE.WebResourceAuthorization.to_862

theorem case_425_wrong_grant_with_check : (
open CWE CWE.WebResourceAuthorization in DirectRequest wrongAllow.model () ∧ ¬ MissingAuthorization wrongAllow.model.authorization ()
) :=
CWE.WebResourceAuthorization.performed_wrong_decision

theorem case_425_to_288 : (
open CWE CWE.WebResourceAuthorization in ∀ {R P F : Type} {m : Model R} {r}, DirectRequest m r → ∀ {paths : AuthenticationPaths R P F}, paths.inScope r → ∀ {p f}, p ≠ paths.primary r → paths.available r p → paths.routes r (paths.primary r) f → paths.routes r p f → paths.required r f → paths.admitted r p none → AlternateAuthenticationPath (m.authenticationPaths paths) r
) :=
CWE.WebResourceAuthorization.to_288

theorem case_425_authenticated_caller : (
open CWE CWE.WebResourceAuthorization in let paths : AuthenticationPaths Unit Bool Unit := ⟨fun _ => True, fun _ => false, fun _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ credential => credential = some true⟩; DirectRequest wrongAllow.model () ∧ ¬ AlternateAuthenticationPath (wrongAllow.model.authenticationPaths paths) ()
) :=
CWE.WebResourceAuthorization.authenticated_but_not_entitled

end VulnologyTests.Proofs.WebResourceAuthorizationParents
