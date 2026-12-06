import Vulnology.CWE.DataProtectionCWE311

namespace CWE

/-- CWE-312: another control sphere need not itself be unauthorized. -/
abbrev CleartextStorageInAnotherControlSphere
    (m : StorageControlSpheres Occurrence Information Carrier Resource Channel Sphere)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource sphere, m.handling.Present occurrence carrier (.stored resource) ∧
    m.handling.sensitive (m.handling.information occurrence) ∧
    m.handling.cleartext carrier (m.handling.information occurrence) ∧
    sphere ≠ m.productSphere occurrence ∧ m.mightAccess sphere resource

def StorageControlSpheres.accessibleOutside
    (m : StorageControlSpheres O I C R H S) (o : O) (resource : R) : Prop :=
  ∃ sphere, sphere ≠ m.productSphere o ∧ m.mightAccess sphere resource

theorem StorageControlSpheres.cleartext_iff
    (m : StorageControlSpheres O I C R H S) (o : O) :
    CleartextStorageInAnotherControlSphere m o ↔
      ∃ carrier resource, m.handling.Present o carrier (.stored resource) ∧
        m.handling.sensitive (m.handling.information o) ∧
        m.handling.cleartext carrier (m.handling.information o) ∧ m.accessibleOutside o resource := by
  constructor
  · rintro ⟨c, r, s, present, sensitive, clear, outside, access⟩
    exact ⟨c, r, present, sensitive, clear, s, outside, access⟩
  · rintro ⟨c, r, present, sensitive, clear, s, outside, access⟩
    exact ⟨c, r, s, present, sensitive, clear, outside, access⟩

theorem StorageControlSpheres.no_external_access
    (m : StorageControlSpheres O I C R H S) (o : O)
    (closed : ∀ sphere resource, m.mightAccess sphere resource → sphere = m.productSphere o) :
    ¬ CleartextStorageInAnotherControlSphere m o := by
  rintro ⟨_, resource, sphere, _, _, _, outside, access⟩
  exact outside (closed sphere resource access)

theorem cleartextStorage_implies_missingEncryption
    {m : StorageControlSpheres Occurrence Information Carrier Resource Channel Sphere} {occurrence}
    (clear : CleartextStorageInAnotherControlSphere m occurrence) :
    MissingEncryptionOfSensitiveData m.handling occurrence := by
  rcases clear with ⟨carrier, resource, _, present, sensitive, cleartext, _⟩
  exact ⟨carrier, .stored resource, present, Or.inl sensitive,
    m.handling.cleartext_not_encrypted _ _ _ _ cleartext⟩


end CWE
