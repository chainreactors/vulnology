import Vulnology.CWE.ArgumentOrderProtocol

namespace VulnologyTests.Proofs.ArgumentOrderProtocol

theorem case_683_full_contract_explicitly_refines_order : (
∀ registry program request invocation actual, (CWE.ArgumentOrderProtocol.model registry program request invocation actual).Refines
) :=
CWE.ArgumentOrderProtocol.refines

end VulnologyTests.Proofs.ArgumentOrderProtocol
