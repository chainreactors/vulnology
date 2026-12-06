import VulnologyTests.Assert
import VulnologyExamples.PasswordRepresentationExamples

namespace VulnologyTests.Rejections.PasswordRepresentationExamples

-- password-representation-reject-unknown-required-keys-as-known-absence
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (directModel (.idealSealed 50) storedRequest true none 1).produces () 9 () = .ok none
) :=
by rfl

-- password-representation-reject-exhausted-dictionary-budget-as-password
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (dictionaryModel (.idealSealed 50) storedRequest true {dictionaryContext with budget := 1}).produces () 9 dictionaryPlan = .ok (some 42)
) :=
by rfl

-- password-representation-reject-wrong-dictionary-candidate-as-original-password
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext).produces () 9 ⟨.guess, 0⟩ = .ok (some 42)
) :=
by rfl

-- password-representation-reject-weak-encryption-as-cleartext
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in cleartext (encode 42 .weakCipher).1
) :=
by decide

end VulnologyTests.Rejections.PasswordRepresentationExamples
