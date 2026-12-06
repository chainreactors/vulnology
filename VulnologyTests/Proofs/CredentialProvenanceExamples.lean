import VulnologyExamples.CredentialProvenanceExamples

namespace VulnologyTests.Proofs.CredentialProvenanceExamples

theorem credentials_hard_password_inbound : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfHardCodedPassword (hardCoded unchecked) (inbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.hard_password_inbound

theorem credentials_hard_password_outbound : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfHardCodedPassword (hardCoded unchecked) (outbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.hard_password_outbound

theorem credentials_hard_key_encryption : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfHardCodedCryptographicKey (hardCoded unchecked) (encryption embeddedKey)
) :=
CWE.CredentialProvenanceExamples.hard_key_encryption

theorem credentials_password_parent : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfHardCodedCredentials (hardCoded unchecked) (outbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.hard_password_parent

theorem credentials_key_parent : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfHardCodedCredentials (hardCoded unchecked) (encryption embeddedKey)
) :=
CWE.CredentialProvenanceExamples.hard_key_parent

theorem credentials_default_password : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfDefaultPassword (defaults unchecked registry registryKnown) (inbound factoryPassword)
) :=
CWE.CredentialProvenanceExamples.default_password

theorem credentials_default_key : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfDefaultCryptographicKey (defaults unchecked keyRegistry keyRegistryKnown) (encryption factoryKey)
) :=
CWE.CredentialProvenanceExamples.default_key

theorem credentials_default_password_parent : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound factoryPassword)
) :=
CWE.CredentialProvenanceExamples.default_password_parent

theorem credentials_default_key_parent : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfDefaultCredentials (defaults unchecked keyRegistry keyRegistryKnown) (encryption factoryKey)
) :=
CWE.CredentialProvenanceExamples.default_key_parent

theorem credentials_repaired_no_hard : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ∀ registry request, ¬ UseOfHardCodedCredentials (hardCoded (repaired registry)) request
) :=
CWE.CredentialProvenanceExamples.repaired_all_no_hard

theorem credentials_repaired_no_default : (
open CWE CWE.CredentialProvisionProtocol in ∀ (registry : Registry) (complete : ∀ deployment, registry deployment ≠ .unavailable) request, ¬ UseOfDefaultCredentials (defaults (repaired registry) registry complete) request
) :=
CWE.CredentialProvenanceExamples.repaired_all_no_default

theorem credentials_default_not_hard : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedCredentials (hardCoded unchecked) (inbound factoryPassword)
) :=
CWE.CredentialProvenanceExamples.configurable_default_not_hard

theorem credentials_immutable_not_configurable_default : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.immutable_not_configurable_default

theorem credentials_password_not_key : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedCryptographicKey (hardCoded unchecked) (inbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.password_not_key

theorem credentials_key_not_password : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedPassword (hardCoded unchecked) (inbound embeddedKey)
) :=
CWE.CredentialProvenanceExamples.key_not_password

theorem credentials_encryption_not_password_auth : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedPassword (hardCoded unchecked) (encryption embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.encryption_not_password_authentication

theorem credentials_unused_literal : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedCredentials { hardCoded unchecked with use := { use unchecked with uses := fun _ _ => False } } (inbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.unused_literal_not_hard

theorem credentials_unreachable : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedCredentials { hardCoded unchecked with use := { use unchecked with reached := fun _ => False } } (inbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.unreachable_not_hard

theorem credentials_replaced_default : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound personalPassword)
) :=
CWE.CredentialProvenanceExamples.replaced_default_not_used

theorem credentials_noncritical_default : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown) { inbound factoryPassword with critical := false }
) :=
CWE.CredentialProvenanceExamples.noncritical_default_not_classified

theorem credentials_unique_installations : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultCredentials (defaults unchecked uniqueRegistry uniqueRegistryKnown) (inbound factoryPassword)
) :=
CWE.CredentialProvenanceExamples.different_installation_secrets_not_shared

theorem credentials_default_key_not_password : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultPassword (defaults unchecked keyRegistry keyRegistryKnown) (inbound factoryKey)
) :=
CWE.CredentialProvenanceExamples.factory_key_not_password

theorem credentials_default_password_not_key : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultCryptographicKey (defaults unchecked registry registryKnown) (inbound factoryPassword)
) :=
CWE.CredentialProvenanceExamples.factory_password_not_key

theorem credentials_missing_error : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in checked { inbound personalPassword with selected := none } = .error .missingCredential
) :=
CWE.CredentialProvenanceExamples.missing_explicit_error

theorem credentials_embedded_error : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in checked (inbound embeddedPassword) = .error .embeddedCredential
) :=
CWE.CredentialProvenanceExamples.embedded_explicit_error

theorem credentials_critical_default_error : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in checked (outbound factoryPassword) = .error .criticalDefault
) :=
CWE.CredentialProvenanceExamples.default_explicit_error

theorem credentials_admin_used : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in checked (inbound personalPassword) = .used personalPassword
) :=
CWE.CredentialProvenanceExamples.administrator_credential_used

theorem credentials_noncritical_used : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in checked { inbound factoryPassword with critical := false } = .used factoryPassword
) :=
CWE.CredentialProvenanceExamples.noncritical_factory_used

theorem credentials_errors_audited : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ∀ history, (execute checked (inbound embeddedPassword) history).audit = history ++ [⟨1, false, .inboundAuthentication, .error .embeddedCredential⟩]
) :=
CWE.CredentialProvenanceExamples.errors_audited

theorem credentials_relabelled_still_default : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in UseOfDefaultPassword (defaults unchecked registry registryKnown) (inbound relabelledPassword)
) :=
CWE.CredentialProvenanceExamples.relabelling_same_value_still_default

theorem credentials_relabelled_rejected : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in checked (inbound relabelledPassword) = .error .criticalDefault
) :=
CWE.CredentialProvenanceExamples.relabelled_default_rejected

theorem credentials_unknown_factory_error : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in repaired (fun _ => .unavailable) (inbound personalPassword) = .error .missingFactoryRecord
) :=
CWE.CredentialProvenanceExamples.unknown_factory_error

theorem credentials_known_no_default : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in repaired (fun _ => .noDefault) (inbound personalPassword) = .used personalPassword
) :=
CWE.CredentialProvenanceExamples.no_default_accepts

theorem credentials_unavailable_not_complete : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ (∀ deployment : Bool, (fun _ => FactoryRecord.unavailable) deployment ≠ .unavailable)
) :=
CWE.CredentialProvenanceExamples.unavailable_not_complete

theorem credentials_unknown_factory_audited : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ∀ history, (execute (repaired (fun _ => .unavailable)) (inbound personalPassword) history).audit = history ++ [⟨1, false, .inboundAuthentication, .error .missingFactoryRecord⟩]
) :=
CWE.CredentialProvenanceExamples.unknown_factory_audited

end VulnologyTests.Proofs.CredentialProvenanceExamples
