import VulnologyTests.Assert
import VulnologyExamples.CertificateExamples

namespace VulnologyTests.Rejections.CertificateExamples

-- certificate-skip-host-safety-overclaim
expect_proof_error
example : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ¬ ImproperCertificateHostValidation (host skipHost) mismatched
) :=
CWE.CertificateExamples.repaired_excludes_297 _

-- certificate-first-link-safety-overclaim
expect_proof_error
example : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ¬ ImproperCertificateTrustChain (chain firstLinkOnly) brokenUpperLink
) :=
CWE.CertificateExamples.repaired_excludes_296 _

-- certificate-skip-expiry-safety-overclaim
expect_proof_error
example : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ¬ ImproperCertificateExpiration (expiration skipExpiration) expired
) :=
CWE.CertificateExamples.repaired_excludes_298 _

-- certificate-skip-revocation-safety-overclaim
expect_proof_error
example : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ¬ ImproperCertificateRevocation (revocation skipRevocation) revoked
) :=
CWE.CertificateExamples.repaired_excludes_299 _

-- certificate-valid-as-defective-overclaim
expect_proof_error
example : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateValidation (general repaired) authentic
) :=
CWE.CertificateExamples.skipped_host_is_295

end VulnologyTests.Rejections.CertificateExamples
