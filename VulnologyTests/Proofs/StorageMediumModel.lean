import Vulnology.CWE.StorageMediumModel

namespace VulnologyTests.Proofs.StorageMediumModel

theorem case_313_to_312_access_to_stored_resource : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), scopes.handling = m.handling → (∀ r, m.handling.StoredCleartext o r → (fun o r => m.file o r ∨ m.disk o r) o r → scopes.accessibleOutside o r) → CleartextSensitiveFileOrDiskStorage m o → CleartextStorageInAnotherControlSphere scopes o
) :=
open CWE in fun m scopes o => m.cleartext_with_external_access scopes (fun o r => m.file o r ∨ m.disk o r) o

theorem case_313_storage_inside_one_sphere : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), CleartextSensitiveFileOrDiskStorage m o → let isolated := {scopes with handling := m.handling, mightAccess := fun s _ => s = scopes.productSphere o}
 CleartextSensitiveFileOrDiskStorage m o ∧ ¬ CleartextStorageInAnotherControlSphere isolated o
) :=
open CWE in fun _ scopes o bad => ⟨bad, StorageControlSpheres.no_external_access _ o (fun _ _ member => member)⟩

theorem case_314_to_312_access_to_stored_resource : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), scopes.handling = m.handling → (∀ r, m.handling.StoredCleartext o r → m.registry o r → scopes.accessibleOutside o r) → CleartextSensitiveRegistryStorage m o → CleartextStorageInAnotherControlSphere scopes o
) :=
open CWE in fun m scopes o => m.cleartext_with_external_access scopes m.registry o

theorem case_314_storage_inside_one_sphere : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), CleartextSensitiveRegistryStorage m o → let isolated := {scopes with handling := m.handling, mightAccess := fun s _ => s = scopes.productSphere o}
 CleartextSensitiveRegistryStorage m o ∧ ¬ CleartextStorageInAnotherControlSphere isolated o
) :=
open CWE in fun _ scopes o bad => ⟨bad, StorageControlSpheres.no_external_access _ o (fun _ _ member => member)⟩

theorem case_316_to_312_access_to_stored_resource : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), scopes.handling = m.handling → (∀ r, m.handling.StoredCleartext o r → m.memory o r → scopes.accessibleOutside o r) → CleartextSensitiveMemoryStorage m o → CleartextStorageInAnotherControlSphere scopes o
) :=
open CWE in fun m scopes o => m.cleartext_with_external_access scopes m.memory o

theorem case_316_storage_inside_one_sphere : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), CleartextSensitiveMemoryStorage m o → let isolated := {scopes with handling := m.handling, mightAccess := fun s _ => s = scopes.productSphere o}
 CleartextSensitiveMemoryStorage m o ∧ ¬ CleartextStorageInAnotherControlSphere isolated o
) :=
open CWE in fun _ scopes o bad => ⟨bad, StorageControlSpheres.no_external_access _ o (fun _ _ member => member)⟩

theorem case_317_to_312_access_to_stored_resource : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), scopes.handling = m.handling → (∀ r, m.handling.StoredCleartext o r → m.gui o r → scopes.accessibleOutside o r) → CleartextSensitiveGUIStorage m o → CleartextStorageInAnotherControlSphere scopes o
) :=
open CWE in fun m scopes o => m.cleartext_with_external_access scopes m.gui o

theorem case_317_storage_inside_one_sphere : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), CleartextSensitiveGUIStorage m o → let isolated := {scopes with handling := m.handling, mightAccess := fun s _ => s = scopes.productSphere o}
 CleartextSensitiveGUIStorage m o ∧ ¬ CleartextStorageInAnotherControlSphere isolated o
) :=
open CWE in fun _ scopes o bad => ⟨bad, StorageControlSpheres.no_external_access _ o (fun _ _ member => member)⟩

theorem case_318_to_312_access_to_stored_resource : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), scopes.handling = m.handling → (∀ r, m.handling.StoredCleartext o r → m.executable o r → scopes.accessibleOutside o r) → CleartextSensitiveExecutableStorage m o → CleartextStorageInAnotherControlSphere scopes o
) :=
open CWE in fun m scopes o => m.cleartext_with_external_access scopes m.executable o

theorem case_318_storage_inside_one_sphere : (
open CWE in ∀ {O I C R H S : Type} (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S) (o : O), CleartextSensitiveExecutableStorage m o → let isolated := {scopes with handling := m.handling, mightAccess := fun s _ => s = scopes.productSphere o}
 CleartextSensitiveExecutableStorage m o ∧ ¬ CleartextStorageInAnotherControlSphere isolated o
) :=
open CWE in fun _ scopes o bad => ⟨bad, StorageControlSpheres.no_external_access _ o (fun _ _ member => member)⟩

theorem case_312_to_922_unauthorized_reader_in_accessible_sphere : (
open CWE in ∀ {O I C R H S A : Type} (scopes : StorageControlSpheres O I C R H S)
    (access : StorageAccessControl O I C R H A) (sphereOf : A → S) (site : O),
  scopes.handling = access.disclosure.handling →
  (∀ carrier resource sphere, scopes.handling.Present site carrier (.stored resource) →
    scopes.handling.cleartext carrier (scopes.handling.information site) →
    sphere ≠ scopes.productSphere site → scopes.mightAccess sphere resource →
    ∃ actor, sphereOf actor = sphere ∧ ¬ access.disclosure.authorized actor (scopes.handling.information site) ∧
      access.disclosure.canObserve actor (.stored resource) carrier ∧
      access.disclosure.canRecover actor carrier (scopes.handling.information site)) →
  CleartextStorageInAnotherControlSphere scopes site → InsecureSensitiveStorage access site
) :=
by
  intro O I C R H S A scopes access sphereOf site same reader
  rintro ⟨carrier, resource, sphere, present, sensitive, clear, outside, reachable⟩
  obtain ⟨actor, _, denied, observe, recover⟩ := reader carrier resource sphere present clear outside reachable
  rw [same] at present sensitive denied recover
  exact ⟨carrier, resource, present, sensitive, Or.inl ⟨actor, denied, observe, recover⟩⟩

theorem case_921_to_922_unprotected_write_on_affected_mechanism : (
open CWE in ∀ {O I C R H M A : Type} (mechanisms : StorageMechanisms O I C R H M)
    (access : StorageAccessControl O I C R H A) (site : O),
  mechanisms.handling = access.disclosure.handling →
  (∀ resource, mechanisms.fileSystemOrDevice (mechanisms.mechanism resource) →
    mechanisms.builtInAccessControl (mechanisms.mechanism resource) = some false →
    ∃ actor, ¬ access.authorizedWrite actor resource ∧ access.canWriteOrErase actor resource) →
  SensitiveStorageWithoutBuiltInAccessControl mechanisms site → InsecureSensitiveStorage access site
) :=
by
  intro O I C R H M A mechanisms access site same writers
  rintro ⟨carrier, resource, present, sensitive, kind, absent⟩
  rw [same] at present sensitive
  exact ⟨carrier, resource, present, sensitive, Or.inr (writers resource kind absent)⟩

end VulnologyTests.Proofs.StorageMediumModel
