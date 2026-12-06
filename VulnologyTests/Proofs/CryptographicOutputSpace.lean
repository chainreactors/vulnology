import Vulnology.CWE.CryptographicOutputSpace

namespace VulnologyTests.Proofs.CryptographicOutputSpace

theorem case_327_risk_proves_output_cardinality : (
open CWE CWE.CryptographicMethod in ∀ (c : Source.Criterion) (method : Source.DigestMethod), c.classify method = .ok .risky → c.securityRequirement = some true ∧ 16 ^ method.hexChars < 2 ^ c.minimumOutputBits
) :=
@CWE.CryptographicMethod.Source.Criterion.risky_output_space

end VulnologyTests.Proofs.CryptographicOutputSpace
