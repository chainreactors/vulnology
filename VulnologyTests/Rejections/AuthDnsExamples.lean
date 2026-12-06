import VulnologyTests.Assert
import VulnologyExamples.AuthDnsExamples

namespace VulnologyTests.Rejections.AuthDnsExamples

-- auth-dns-name-only-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ¬ ImproperReverseDNSAssociation (model nameOnly) unrelatedAddress
) :=
CWE.AuthDNSExamples.repaired_excludes _

-- auth-dns-ignored-check-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ¬ ImproperReverseDNSAssociation (model ignoredCheck) unrelatedAddress
) :=
CWE.AuthDNSExamples.repaired_excludes _

end VulnologyTests.Rejections.AuthDnsExamples
