import Vulnology.CWE.WebResourcePaths

namespace VulnologyTests.Proofs.WebResourcePaths

theorem case_425_to_424 : (
open CWE CWE.WebResourceAuthorization in ∀ {R P C : Type} (m : Model R) (r : R), DirectRequest m r → ∀ (routes : RestrictedPaths P R C) (p : P), routes.possible p r → (m.restricted r → m.authorization.Applies r → routes.required p r) → (routes.Covered p r → m.adequate r) → ImproperProtectionOfAlternatePath routes
) :=
by intro R P C m r gap routes p possible required adequate; exact CWE.WebResourceAuthorization.to_424 gap possible required adequate

theorem case_425_non_web_path : (
open CWE CWE.WebResourceAuthorization in let e : Assessment := ⟨none, true, true, true, false, some true, true⟩; let paths : RestrictedPaths Unit Unit Unit := { Protection.single (fun _ => True) (fun _ => True) (fun _ => e.model.adequate ()) with possible := fun _ _ => True }; ImproperProtectionOfAlternatePath paths ∧ ¬ DirectRequest e.model ()
) :=
CWE.WebResourceAuthorization.non_web_path

end VulnologyTests.Proofs.WebResourcePaths
