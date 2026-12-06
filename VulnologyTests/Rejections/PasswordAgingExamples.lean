import VulnologyTests.Assert
import VulnologyExamples.PasswordAgingExamples

namespace VulnologyTests.Rejections.PasswordAgingExamples

-- password-aging-reject-unknown-mechanism-as-known-safe
expect_proof_error
example : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing (environment ⟨some .password, none, none⟩) request = .ok false
) :=
by rfl

-- password-aging-reject-unknown-period-as-known-absence
expect_proof_error
example : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long (environment ⟨some .password, some true, none⟩) request = .ok false
) :=
by rfl

-- password-aging-reject-old-incarnation-criterion-as-current
expect_proof_error
example : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with criteria := some [((7, 11, 13, 16), ⟨10⟩)]} request = .ok true
) :=
by rfl

-- password-aging-reject-irrelevant-policy-rewrites-literal-core
expect_proof_error
example : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing {environment absentMechanism with relevance := some [(request.key, false)]} request = .ok false
) :=
by rfl

end VulnologyTests.Rejections.PasswordAgingExamples
