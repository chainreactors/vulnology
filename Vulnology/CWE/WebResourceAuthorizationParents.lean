import Vulnology.CWE.WebResourceAuthorization
import Vulnology.CWE.AuthenticationPathModel

namespace CWE.WebResourceAuthorization

/-- A covered request implements the same entitlement and enforcement rules.
Only under this extra premise does the child force absence of a check. -/
theorem to_862 {m : Model R} {r} (gap : DirectRequest m r)
    (presentAdequate : ∀ d, m.authorization.check r = some d →
      (d = true → m.authorization.access.intended r) ∧ (m.authorization.access.effective r → d = true)) :
    MissingAuthorization m.authorization r := by
  refine ⟨gap.2.2.1, ?_⟩
  cases checked : m.authorization.check r with
  | none => rfl
  | some d => exact False.elim (gap.2.2.2 ⟨d, checked, presentAdequate d checked⟩)

def wrongAllow : Assessment := ⟨some .file, true, true, true, false, some true, true⟩

theorem performed_wrong_decision :
    DirectRequest wrongAllow.model () ∧ ¬ MissingAuthorization wrongAllow.model.authorization () :=
  ⟨by decide, fun missing => by cases missing.2⟩

/-- Restrict the alternate-path model to the very same reviewed request and
eligible context. Authentication and route evidence remain independent. -/
def Model.authenticationPaths (m : Model R) (paths : AuthenticationPaths R P F) : AuthenticationPaths R P F :=
  { paths with inScope := fun r => m.authorization.access.inScope r ∧ paths.inScope r }

theorem to_288 {m : Model R} {r} (gap : DirectRequest m r) {paths : AuthenticationPaths R P F}
    (scope : paths.inScope r) {p f} (alternate : p ≠ paths.primary r) (available : paths.available r p)
    (primaryTarget : paths.routes r (paths.primary r) f) (alternateTarget : paths.routes r p f)
    (authenticationRequired : paths.required r f) (anonymous : paths.admitted r p none) :
    AlternateAuthenticationPath (m.authenticationPaths paths) r :=
  ⟨⟨gap.2.2.1.1, scope⟩, p, f, alternate, available, primaryTarget, alternateTarget, authenticationRequired, anonymous⟩

theorem authenticated_but_not_entitled :
    let paths : AuthenticationPaths Unit Bool Unit :=
      ⟨fun _ => True, fun _ => false, fun _ _ => True, fun _ _ _ => True, fun _ _ => True,
        fun _ _ credential => credential = some true⟩
    DirectRequest wrongAllow.model () ∧ ¬ AlternateAuthenticationPath (wrongAllow.model.authenticationPaths paths) () := by
  exact ⟨by decide, noUnauthenticatedAdmission_excludes_alternatePath (fun _ impossible => by cases impossible)⟩

end CWE.WebResourceAuthorization
