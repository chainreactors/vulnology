import Vulnology.CWE.OpensslCertificate

namespace VulnologyTests.Proofs.OpensslCertificate

theorem case_599_missing_inquiry : (
open CWE CWE.OpenSSL in MissingValidationOfOpenSSLCertificate (useWith none true)
) :=
CWE.OpenSSL.absent_inquiry

theorem case_599_previous_handshake : (
open CWE CWE.OpenSSL in MissingValidationOfOpenSSLCertificate (useWith (some ⟨{ selectedPeer with generation := 2 }, 4, true, true⟩) true)
) :=
CWE.OpenSSL.prior_handshake

theorem case_599_ignored_result : (
open CWE CWE.OpenSSL in MissingValidationOfOpenSSLCertificate (useWith (some ⟨selectedPeer, 4, true, false⟩) true)
) :=
CWE.OpenSSL.ignored_result

theorem case_599_inadequate_policy : (
open CWE CWE.OpenSSL in MissingValidationOfOpenSSLCertificate (useWith (some ⟨selectedPeer, 4, true, true⟩) false)
) :=
CWE.OpenSSL.insufficient_policy

theorem case_599_checked_peer : (
open CWE CWE.OpenSSL in ∀ {e : PeerUse}, e.authorized = true → e.used.any e.meetsRequirements = true → ¬ MissingValidationOfOpenSSLCertificate e
) :=
CWE.OpenSSL.adequate

theorem case_599_unused_peer : (
open CWE CWE.OpenSSL in ∀ {e : PeerUse}, e.used = none → ¬ MissingValidationOfOpenSSLCertificate e
) :=
CWE.OpenSSL.unused

theorem case_599_to_295 : (
open CWE CWE.OpenSSL in ∀ {e : PeerUse}, MissingValidationOfOpenSSLCertificate e → ImproperCertificateValidation e.validation ()
) :=
CWE.OpenSSL.to_295

theorem case_599_other_validation : (
open CWE CWE.OpenSSL in ∀ {O C : Type} {m : CertificateValidation O C} {o} {e : PeerUse}, ImproperCertificateValidation m o → e.used = none → ImproperCertificateValidation m o ∧ ¬ MissingValidationOfOpenSSLCertificate e
) :=
CWE.OpenSSL.other_check

end VulnologyTests.Proofs.OpensslCertificate
