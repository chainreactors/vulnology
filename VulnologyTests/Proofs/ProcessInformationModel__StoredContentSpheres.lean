import Vulnology.CWE.ProcessInformationModel
import Vulnology.CWE.StoredContentSpheres

namespace VulnologyTests.Proofs.ProcessInformationModel__StoredContentSpheres

theorem case_526_to_312_external_access_to_same_storage : (
open CWE in ∀ {O I A C R H S Slot : Type} (m : EnvironmentVariableInformation O Slot A I) (scopes : StorageControlSpheres O I C R H S) o
    (binding : StoredContentBinding m.content m.stored m.unencrypted scopes o),
  (∀ (slot : Slot) a, m.stored o slot a → scopes.accessibleOutside o (binding.resource slot)) →
  CleartextSensitiveEnvironmentVariable m o → CleartextStorageInAnotherControlSphere scopes o
) :=
fun m scopes o binding access ⟨slot, a, i, sensitive, actual, clear⟩ => binding.outside access sensitive actual clear

theorem case_526_clear_content_in_product_only_storage : (
open CWE in ∀ {O I A C R H S Slot : Type} (m : EnvironmentVariableInformation O Slot A I) (scopes : StorageControlSpheres O I C R H S) o
    (binding : StoredContentBinding m.content m.stored m.unencrypted scopes o),
  (∀ sphere resource, scopes.mightAccess sphere resource → sphere = scopes.productSphere o) →
  CleartextSensitiveEnvironmentVariable m o → CleartextSensitiveEnvironmentVariable m o ∧ ¬ CleartextStorageInAnotherControlSphere scopes o
) :=
fun m scopes o _ closed observed => ⟨observed, scopes.no_external_access o closed⟩

end VulnologyTests.Proofs.ProcessInformationModel__StoredContentSpheres
