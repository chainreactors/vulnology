import Vulnology.CWE.NegotiatedProtocolSource

namespace VulnologyTests.Proofs.NegotiatedProtocolSource

theorem case_327_tls_risk_requires_scoped_property : (
open CWE.CryptographicMethod.TLS CWE.TLSExchange in ∀ (c : Criterion) (v : Version), c.classify v = .ok .risky → c.requiresProtectedCertificate = some true ∧ v = .tls12
) :=
@CWE.CryptographicMethod.TLS.Criterion.risky_requires_certificate_protection

end VulnologyTests.Proofs.NegotiatedProtocolSource
