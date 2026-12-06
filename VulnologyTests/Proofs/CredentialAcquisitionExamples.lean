import VulnologyExamples.CredentialAcquisitionExamples

namespace VulnologyTests.Proofs.CredentialAcquisitionExamples

theorem credentials_calculation : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in UseOfWeakCredentials model context
) :=
CWE.CredentialAcquisitionExamples.calculation

theorem credentials_derivation : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in UseOfWeakCredentials model context
) :=
CWE.CredentialAcquisitionExamples.derivation

theorem credentials_reuse : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in UseOfWeakCredentials model context
) :=
CWE.CredentialAcquisitionExamples.reuse

theorem credentials_guessing : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in UseOfWeakCredentials model context
) :=
CWE.CredentialAcquisitionExamples.guessing

theorem credentials_insufficient_budget : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in ¬ UseOfWeakCredentials model { context with budget := 0 }
) :=
CWE.CredentialAcquisitionExamples.insufficient_budget

theorem credentials_authorized_holder : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in ¬ UseOfWeakCredentials model { context with attackerAuthorized := true }
) :=
CWE.CredentialAcquisitionExamples.authorized_holder_not_attacker

theorem credentials_unused_not_weak : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in ¬ UseOfWeakCredentials model { context with used := false }
) :=
CWE.CredentialAcquisitionExamples.unused_not_weakUse

theorem credentials_different_material : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in ¬ UseOfWeakCredentials model { context with credential := 100 }
) :=
CWE.CredentialAcquisitionExamples.different_credential_not_obtained

theorem credentials_absent_input_error : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in run { context with known := [] } derived = .error .unavailableInput
) :=
CWE.CredentialAcquisitionExamples.absent_input_error

theorem credentials_budget_error : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in run { context with budget := 0 } guessed = .error .budgetExceeded
) :=
CWE.CredentialAcquisitionExamples.exhausted_error

theorem credentials_acquisition_audited : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in ∀ history, (execute { context with known := [] } derived history).2 = history ++ [⟨.derive, 0, 2, .error .unavailableInput⟩]
) :=
CWE.CredentialAcquisitionExamples.errors_preserve_history

end VulnologyTests.Proofs.CredentialAcquisitionExamples
