import Vulnology.CWE.CookieCleartextModel
import Vulnology.CWE.StoredContentSpheres

namespace VulnologyTests.Proofs.CookieCleartextModel__StoredContentSpheres

theorem case_315_to_312_external_access_to_same_storage : (
open CWE in ∀ {O I A C R H S : Type} (m : CleartextCookieInformation O A I) (scopes : StorageControlSpheres O I C R H S) o
    (binding : StoredContentBinding m.content (fun site slot a => slot = a ∧ m.stored site a) m.cleartext scopes o),
  (∀ (slot : A) a, (fun site slot a => slot = a ∧ m.stored site a) o slot a → scopes.accessibleOutside o (binding.resource slot)) →
  CleartextSensitiveCookie m o → CleartextStorageInAnotherControlSphere scopes o
) :=
fun m scopes o binding access ⟨a, i, sensitive, actual, clear⟩ => binding.outside access sensitive (And.intro rfl actual) clear

theorem case_315_clear_content_in_product_only_storage : (
open CWE in ∀ {O I A C R H S : Type} (m : CleartextCookieInformation O A I) (scopes : StorageControlSpheres O I C R H S) o
    (binding : StoredContentBinding m.content (fun site slot a => slot = a ∧ m.stored site a) m.cleartext scopes o),
  (∀ sphere resource, scopes.mightAccess sphere resource → sphere = scopes.productSphere o) →
  CleartextSensitiveCookie m o → CleartextSensitiveCookie m o ∧ ¬ CleartextStorageInAnotherControlSphere scopes o
) :=
fun m scopes o _ closed observed => ⟨observed, scopes.no_external_access o closed⟩

end VulnologyTests.Proofs.CookieCleartextModel__StoredContentSpheres
