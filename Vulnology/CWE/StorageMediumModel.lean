import Vulnology.CWE.DataProtectionModel

/-! CWE 5.0 storage definitions. Media are independent roles of the SAME actual
resource and occurrence, not a disjoint enumeration. Password identity does not
require a login, read, sensitivity label or password-change execution. Native
ACL absence is positive known evidence, independent of effective external
controls. Confidentiality and integrity remain independent branches. -/
namespace CWE

abbrev DataHandling.StoredCleartext
    (m : DataHandling Occurrence Information Carrier Resource Channel)
    (occurrence : Occurrence) (resource : Resource) : Prop :=
  ∃ carrier, m.Present occurrence carrier (.stored resource) ∧
    m.cleartext carrier (m.information occurrence)

structure StorageMedia (Occurrence Information Carrier Resource Channel : Type) where
  handling : DataHandling Occurrence Information Carrier Resource Channel
  file : Occurrence → Resource → Prop
  disk : Occurrence → Resource → Prop
  registry : Occurrence → Resource → Prop
  memory : Occurrence → Resource → Prop
  gui : Occurrence → Resource → Prop
  executable : Occurrence → Resource → Prop

structure StoredPasswords (Occurrence Information Carrier Resource Channel : Type) where
  handling : DataHandling Occurrence Information Carrier Resource Channel
  password : Information → Prop

abbrev PlaintextPasswordStorage
    (m : StoredPasswords Occurrence Information Carrier Resource Channel) (occurrence : Occurrence) : Prop :=
  m.password (m.handling.information occurrence) ∧ ∃ resource, m.handling.StoredCleartext occurrence resource

abbrev CleartextSensitiveStorageAt
    (m : StorageMedia Occurrence Information Carrier Resource Channel)
    (role : Occurrence → Resource → Prop) (occurrence : Occurrence) : Prop :=
  m.handling.sensitive (m.handling.information occurrence) ∧
    ∃ resource, m.handling.StoredCleartext occurrence resource ∧ role occurrence resource

abbrev CleartextSensitiveFileOrDiskStorage
    (m : StorageMedia Occurrence Information Carrier Resource Channel) :=
  CleartextSensitiveStorageAt m (fun occurrence resource => m.file occurrence resource ∨ m.disk occurrence resource)
abbrev CleartextSensitiveRegistryStorage
    (m : StorageMedia Occurrence Information Carrier Resource Channel) := CleartextSensitiveStorageAt m m.registry
abbrev CleartextSensitiveMemoryStorage
    (m : StorageMedia Occurrence Information Carrier Resource Channel) := CleartextSensitiveStorageAt m m.memory
abbrev CleartextSensitiveGUIStorage
    (m : StorageMedia Occurrence Information Carrier Resource Channel) := CleartextSensitiveStorageAt m m.gui
abbrev CleartextSensitiveExecutableStorage
    (m : StorageMedia Occurrence Information Carrier Resource Channel) := CleartextSensitiveStorageAt m m.executable

structure StorageMechanisms (Occurrence Information Carrier Resource Channel Mechanism : Type) where
  handling : DataHandling Occurrence Information Carrier Resource Channel
  mechanism : Resource → Mechanism
  fileSystemOrDevice : Mechanism → Prop
  builtInAccessControl : Mechanism → Option Bool

abbrev SensitiveStorageWithoutBuiltInAccessControl
    (m : StorageMechanisms Occurrence Information Carrier Resource Channel Mechanism)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource, m.handling.Present occurrence carrier (.stored resource) ∧
    m.handling.sensitive (m.handling.information occurrence) ∧
    m.fileSystemOrDevice (m.mechanism resource) ∧
    m.builtInAccessControl (m.mechanism resource) = some false

structure StorageAccessControl (Occurrence Information Carrier Resource Channel Actor : Type) where
  disclosure : DataDisclosure Occurrence Information Carrier Resource Channel Actor
  authorizedWrite : Actor → Resource → Prop
  canWriteOrErase : Actor → Resource → Prop

abbrev InsecureSensitiveStorage
    (m : StorageAccessControl Occurrence Information Carrier Resource Channel Actor)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource, m.disclosure.handling.Present occurrence carrier (.stored resource) ∧
    m.disclosure.handling.sensitive (m.disclosure.handling.information occurrence) ∧
    ((∃ actor, ¬ m.disclosure.authorized actor (m.disclosure.handling.information occurrence) ∧
      m.disclosure.canObserve actor (.stored resource) carrier ∧
      m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence)) ∨
     (∃ actor, ¬ m.authorizedWrite actor resource ∧ m.canWriteOrErase actor resource))

theorem StorageMedia.cleartext_with_external_access
    (m : StorageMedia O I C R H) (scopes : StorageControlSpheres O I C R H S)
    (role : O → R → Prop) (o : O) (same : scopes.handling = m.handling)
    (reachable : ∀ r, m.handling.StoredCleartext o r → role o r → scopes.accessibleOutside o r)
    (bad : CleartextSensitiveStorageAt m role o) : CleartextStorageInAnotherControlSphere scopes o := by
  obtain ⟨sensitive, r, stored, medium⟩ := bad
  obtain ⟨c, present, clear⟩ := stored
  apply (scopes.cleartext_iff o).mpr
  exact ⟨c, r, same ▸ present, same ▸ sensitive, same ▸ clear, reachable r ⟨c, present, clear⟩ medium⟩

theorem cleartextSensitiveStorage_implies_missingEncryption
    {m : StorageMedia Occurrence Information Carrier Resource Channel} {role occurrence}
    (stored : CleartextSensitiveStorageAt m role occurrence) :
    MissingEncryptionOfSensitiveData m.handling occurrence := by
  obtain ⟨sensitive,resource,⟨carrier,present,cleartext⟩,_⟩ := stored
  exact ⟨carrier,.stored resource,present,Or.inl sensitive,
    m.handling.cleartext_not_encrypted _ _ _ _ cleartext⟩

theorem protectedReads_and_authorizedWrites_exclude_insecureStorage
    {m : StorageAccessControl Occurrence Information Carrier Resource Channel Actor} {occurrence}
    (read : ∀ carrier resource actor,
      m.disclosure.handling.Present occurrence carrier (.stored resource) →
      m.disclosure.canObserve actor (.stored resource) carrier →
      m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence) →
      m.disclosure.authorized actor (m.disclosure.handling.information occurrence))
    (write : ∀ carrier resource actor,
      m.disclosure.handling.Present occurrence carrier (.stored resource) →
      m.canWriteOrErase actor resource → m.authorizedWrite actor resource) :
    ¬ InsecureSensitiveStorage m occurrence := by
  rintro ⟨carrier,resource,present,_,access⟩
  rcases access with ⟨actor,unauthorized,observed,recovered⟩ | ⟨actor,unauthorized,modified⟩
  · exact unauthorized (read carrier resource actor present observed recovered)
  · exact unauthorized (write carrier resource actor present modified)

end CWE
