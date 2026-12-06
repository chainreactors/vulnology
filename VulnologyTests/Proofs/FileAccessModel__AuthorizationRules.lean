import Vulnology.CWE.FileAccessModel
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.FileAccessModel__AuthorizationRules

theorem case_552_to_285_access_under_a_required_and_enforced_file_check : (
open CWE in ∀ {O R A : Type} (m : FileAccess O R A) (auth : Authorization (O × R × A)) o,
  (∀ r a, m.fileOrDirectory r → m.authorization a r = some false →
    auth.Applies (o,r,a) ∧ ¬ auth.access.intended (o,r,a)) →
  (∀ r a, auth.check (o,r,a) = some false → ¬ m.accessible o r a) →
  FilesOrDirectoriesAccessibleToUnauthorizedActors m o → ∃ r a, m.accessible o r a ∧ ImproperAuthorization auth (o,r,a)
) :=
by
  intro O R A m auth o policy enforced
  rintro ⟨r, a, kind, access, denied⟩
  obtain ⟨required, unentitled⟩ := policy r a kind denied
  exact ⟨r, a, access, CWE.improperAuthorization_of_unentitled_without_denial required unentitled
    (fun rejected => enforced r a rejected access)⟩

end VulnologyTests.Proofs.FileAccessModel__AuthorizationRules
