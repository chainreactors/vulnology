import Vulnology.CWE.CredentialProvenanceModel
import Vulnology.CWE.CredentialProvisionProtocol

namespace CWE.CredentialProvenanceExamples

open CredentialProvisionProtocol

abbrev embeddedPassword : Material := ⟨7, .password, .embedded, false⟩
abbrev embeddedKey : Material := ⟨11, .cryptographicKey, .embedded, false⟩
abbrev factoryPassword : Material := ⟨7, .password, .factory, true⟩
abbrev factoryKey : Material := ⟨11, .cryptographicKey, .factory, true⟩
abbrev personalPassword : Material := ⟨19, .password, .administrator, true⟩
abbrev relabelledPassword : Material := { factoryPassword with origin := .administrator }

abbrev registry : Registry := fun _ => .shared factoryPassword.identity
abbrev keyRegistry : Registry := fun _ => .shared factoryKey.identity
abbrev uniqueRegistry : Registry := fun deployment =>
  if deployment then .shared personalPassword.identity else .shared factoryPassword.identity

theorem registryKnown (deployment) : registry deployment ≠ .unavailable := by intro impossible; cases impossible
theorem keyRegistryKnown (deployment) : keyRegistry deployment ≠ .unavailable := by intro impossible; cases impossible
theorem uniqueRegistryKnown (deployment) : uniqueRegistry deployment ≠ .unavailable := by
  cases deployment <;> intro impossible <;> cases impossible

abbrev checked : Runner := repaired registry

abbrev inbound (material : Material) : Request := ⟨1, false, some material, .inboundAuthentication, true⟩
abbrev outbound (material : Material) : Request := { inbound material with purpose := .outboundAuthentication }
abbrev encryption (material : Material) : Request := { inbound material with purpose := .cryptographicOperation }

theorem unchecked_used (request material) (selected : request.selected = some material) :
    (use unchecked).Used request material.identity := by
  refine ⟨trivial, trivial, ?_, material, ?_, rfl⟩ <;> simp [use, unchecked, selected]

theorem hard_at (request material) (selected : request.selected = some material)
    (embedded : material.origin = .embedded) (fixed : material.replaceable = false) :
    (hardCoded unchecked).At request material.identity := by
  refine ⟨unchecked_used request material selected, ⟨material, selected, rfl, embedded⟩, ?_⟩
  rintro ⟨other, selection, _, changeable⟩
  have same := Option.some.inj (selected.symm.trans selection)
  subst other
  rw [fixed] at changeable
  exact Bool.noConfusion changeable

theorem hard_password_inbound : UseOfHardCodedPassword (hardCoded unchecked) (inbound embeddedPassword) :=
  ⟨Or.inl rfl, embeddedPassword.identity, hard_at _ _ rfl rfl rfl, rfl⟩

theorem hard_password_outbound : UseOfHardCodedPassword (hardCoded unchecked) (outbound embeddedPassword) :=
  ⟨Or.inr rfl, embeddedPassword.identity, hard_at _ _ rfl rfl rfl, rfl⟩

theorem hard_key_encryption : UseOfHardCodedCryptographicKey (hardCoded unchecked) (encryption embeddedKey) :=
  ⟨embeddedKey.identity, hard_at _ _ rfl rfl rfl, rfl⟩

theorem hard_password_parent : UseOfHardCodedCredentials (hardCoded unchecked) (outbound embeddedPassword) :=
  hardCodedPassword_implies_hardCodedCredentials hard_password_outbound

theorem hard_key_parent : UseOfHardCodedCredentials (hardCoded unchecked) (encryption embeddedKey) :=
  hardCodedKey_implies_hardCodedCredentials hard_key_encryption

theorem default_at (request material) (selected : request.selected = some material)
    (replaceable : material.replaceable = true) :
    (defaults unchecked (fun _ => .shared material.identity) (fun _ => FactoryRecord.noConfusion)).At request material.identity :=
  ⟨unchecked_used request material selected, rfl, ⟨material, selected, rfl, replaceable⟩, fun _ _ => rfl⟩

theorem default_password : UseOfDefaultPassword (defaults unchecked registry registryKnown) (inbound factoryPassword) :=
  ⟨rfl, factoryPassword.identity, default_at _ _ rfl rfl, rfl⟩

theorem default_key : UseOfDefaultCryptographicKey (defaults unchecked keyRegistry keyRegistryKnown) (encryption factoryKey) :=
  ⟨rfl, factoryKey.identity, default_at _ _ rfl rfl, rfl⟩

theorem default_password_parent : UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound factoryPassword) :=
  defaultPassword_implies_defaultCredentials default_password

theorem default_key_parent : UseOfDefaultCredentials (defaults unchecked keyRegistry keyRegistryKnown) (encryption factoryKey) :=
  defaultKey_implies_defaultCredentials default_key

theorem repaired_all_no_hard (registry request) :
    ¬ UseOfHardCodedCredentials (hardCoded (repaired registry)) request := repaired_excludes_hardCoding registry request

theorem repaired_all_no_default (registry complete request) :
    ¬ UseOfDefaultCredentials (defaults (repaired registry) registry complete) request := repaired_excludes_defaultUse registry request complete

theorem configurable_default_not_hard : ¬ UseOfHardCodedCredentials (hardCoded unchecked) (inbound factoryPassword) := by
  rintro ⟨credential, _, embedded, _⟩
  rcases embedded with ⟨material, selected, _, origin⟩
  have same : factoryPassword = material := Option.some.inj selected
  subst material
  contradiction

theorem immutable_not_configurable_default :
    ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound embeddedPassword) := by
  rintro ⟨_, _, _, _, ⟨material, selected, _, change⟩, _⟩
  have same : embeddedPassword = material := Option.some.inj selected
  subst material
  exact Bool.noConfusion change

theorem password_not_key : ¬ UseOfHardCodedCryptographicKey (hardCoded unchecked) (inbound embeddedPassword) := by
  rintro ⟨credential, used, kind⟩
  have same : embeddedPassword.identity = credential := Option.some.inj used.1.2.2.1
  subst credential
  contradiction

theorem key_not_password : ¬ UseOfHardCodedPassword (hardCoded unchecked) (inbound embeddedKey) := by
  rintro ⟨_, credential, used, kind⟩
  have same : embeddedKey.identity = credential := Option.some.inj used.1.2.2.1
  subst credential
  contradiction

theorem encryption_not_password_authentication :
    ¬ UseOfHardCodedPassword (hardCoded unchecked) (encryption embeddedPassword) := by
  rintro ⟨authenticated, _⟩
  rcases authenticated with impossible | impossible <;> contradiction

theorem unused_literal_not_hard : ¬ UseOfHardCodedCredentials { hardCoded unchecked with
    use := { use unchecked with uses := fun _ _ => False } } (inbound embeddedPassword) := by
  rintro ⟨_, ⟨_, _, _, impossible⟩, _⟩
  exact impossible

theorem unreachable_not_hard : ¬ UseOfHardCodedCredentials { hardCoded unchecked with
    use := { use unchecked with reached := fun _ => False } } (inbound embeddedPassword) := by
  rintro ⟨_, ⟨_, impossible, _⟩, _⟩
  exact impossible

theorem replaced_default_not_used : ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound personalPassword) := by
  apply replacedFactoryCredential_excludes_defaultUse
  intro credential used initial
  have same : personalPassword.identity = credential := Option.some.inj used.2.2.1
  subst credential
  contradiction

theorem relabelling_same_value_still_default :
    UseOfDefaultPassword (defaults unchecked registry registryKnown) (inbound relabelledPassword) :=
  ⟨rfl, relabelledPassword.identity, default_at (inbound relabelledPassword) relabelledPassword rfl rfl, rfl⟩

theorem noncritical_default_not_classified : ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown)
    { inbound factoryPassword with critical := false } := by
  rintro ⟨impossible, _⟩
  exact Bool.noConfusion impossible

theorem different_installation_secrets_not_shared : ¬ UseOfDefaultCredentials
    (defaults unchecked uniqueRegistry uniqueRegistryKnown)
    (inbound factoryPassword) := by
  rintro ⟨_, credential, _, initial, _, shared⟩
  have current : factoryPassword.identity = credential := Option.some.inj initial
  subst credential
  have different := shared true trivial
  contradiction

theorem factory_key_not_password : ¬ UseOfDefaultPassword (defaults unchecked keyRegistry keyRegistryKnown) (inbound factoryKey) := by
  rintro ⟨_, credential, used, kind⟩
  have same : factoryKey.identity = credential := Option.some.inj used.2.1
  subst credential
  contradiction

theorem factory_password_not_key : ¬ UseOfDefaultCryptographicKey (defaults unchecked registry registryKnown) (inbound factoryPassword) := by
  rintro ⟨_, credential, used, kind⟩
  have same : factoryPassword.identity = credential := Option.some.inj used.2.1
  subst credential
  contradiction

theorem missing_explicit_error : checked { inbound personalPassword with selected := none } = .error .missingCredential := rfl
theorem embedded_explicit_error : checked (inbound embeddedPassword) = .error .embeddedCredential := rfl
theorem default_explicit_error : checked (outbound factoryPassword) = .error .criticalDefault := rfl
theorem relabelled_default_rejected : checked (inbound relabelledPassword) = .error .criticalDefault := rfl
theorem unknown_factory_error : repaired (fun _ => .unavailable) (inbound personalPassword) = .error .missingFactoryRecord := rfl
theorem no_default_accepts : repaired (fun _ => .noDefault) (inbound personalPassword) = .used personalPassword := rfl
theorem administrator_credential_used : checked (inbound personalPassword) = .used personalPassword := rfl
theorem noncritical_factory_used : checked { inbound factoryPassword with critical := false } = .used factoryPassword := rfl

theorem errors_audited (history) : (execute checked (inbound embeddedPassword) history).audit =
    history ++ [⟨1, false, .inboundAuthentication, .error .embeddedCredential⟩] := rfl

theorem unavailable_not_complete : ¬ (∀ deployment : Bool, (fun _ => FactoryRecord.unavailable) deployment ≠ .unavailable) :=
  fun complete => complete false rfl

theorem unknown_factory_audited (history) :
    (execute (repaired (fun _ => .unavailable)) (inbound personalPassword) history).audit =
      history ++ [⟨1, false, .inboundAuthentication, .error .missingFactoryRecord⟩] := rfl

end CWE.CredentialProvenanceExamples
