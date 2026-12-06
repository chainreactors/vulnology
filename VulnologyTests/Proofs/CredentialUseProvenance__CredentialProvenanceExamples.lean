import Vulnology.CWE.CredentialUseProvenance
import VulnologyExamples.CredentialProvenanceExamples

namespace VulnologyTests.Proofs.CredentialUseProvenance__CredentialProvenanceExamples

theorem embedded_record_matches_selected_credential : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
UseOfHardCodedCredentials (hardCoded unchecked) (outbound embeddedPassword) ∧
  UseOfWeakCredentials (recordedCredential (hardCoded unchecked).use (fun _ => some embeddedPassword.identity) (fun _ _ => False)) (outbound embeddedPassword)
) :=
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
⟨hard_password_parent, embeddedCredential_with_observation_is_weak (plan := ()) rfl hard_password_parent rfl rfl (by intro _ _ h; exact h)⟩

theorem embedded_no_observed_credential : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
UseOfHardCodedCredentials (hardCoded unchecked) (outbound embeddedPassword) ∧
  ¬ UseOfWeakCredentials (recordedCredential (hardCoded unchecked).use (fun _ => none) (fun _ _ => False)) (outbound embeddedPassword)
) :=
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
by
  refine ⟨hard_password_parent, ?_⟩
  rintro ⟨_, _, _, _, feasible, _⟩
  cases feasible

theorem embedded_authorized_credential_reader : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
UseOfHardCodedCredentials (hardCoded unchecked) (outbound embeddedPassword) ∧
  ¬ UseOfWeakCredentials (recordedCredential (hardCoded unchecked).use (fun _ => some embeddedPassword.identity) (fun _ _ => True)) (outbound embeddedPassword)
) :=
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
by
  refine ⟨hard_password_parent, ?_⟩
  rintro ⟨_, _, outside, _⟩
  exact outside trivial

theorem factory_record_matches_selected_credential : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound factoryPassword) ∧
  UseOfWeakCredentials (recordedCredential (defaults unchecked registry registryKnown).use (fun _ => some factoryPassword.identity) (fun _ _ => False)) (inbound factoryPassword)
) :=
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
⟨default_password_parent, factoryCredential_with_observation_is_weak (plan := ()) rfl default_password_parent rfl rfl (by intro _ _ h; exact h)⟩

theorem factory_no_observed_credential : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound factoryPassword) ∧
  ¬ UseOfWeakCredentials (recordedCredential (defaults unchecked registry registryKnown).use (fun _ => none) (fun _ _ => False)) (inbound factoryPassword)
) :=
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
by
  refine ⟨default_password_parent, ?_⟩
  rintro ⟨_, _, _, _, feasible, _⟩
  cases feasible

theorem factory_authorized_credential_reader : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound factoryPassword) ∧
  ¬ UseOfWeakCredentials (recordedCredential (defaults unchecked registry registryKnown).use (fun _ => some factoryPassword.identity) (fun _ _ => True)) (inbound factoryPassword)
) :=
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in
by
  refine ⟨default_password_parent, ?_⟩
  rintro ⟨_, _, outside, _⟩
  exact outside trivial

end VulnologyTests.Proofs.CredentialUseProvenance__CredentialProvenanceExamples
