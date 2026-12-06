import Vulnology.CWE.KeyExchangeSource

namespace VulnologyTests.Proofs.KeyExchangeSource

theorem case_322_directed_source_certificate : (
open CWE CWE.KeyExchange in ∀ e : TLS.Evidence, e.certified
) :=
CWE.KeyExchange.TLS.Evidence.certificate

end VulnologyTests.Proofs.KeyExchangeSource
