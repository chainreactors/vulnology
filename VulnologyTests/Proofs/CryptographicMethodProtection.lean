import Vulnology.CWE.CryptographicMethodProtection

namespace VulnologyTests.Proofs.CryptographicMethodProtection

theorem case_327_protection_to_693 : (
open CWE CWE.CryptographicMethod in ∀ {A P B T C Path : Type} (use : Use A P B) (reviews : List (Review A P B))
    (m : Protection Path T C) (path : Path) (threat : T) (needed : m.required path threat)
    (guarantee : ∀ c, m.definedFor c threat → m.applied c path → m.sufficient c path threat →
      ∀ row ∈ reviews, use.selected = some row.subject → row.basis ∈ use.applicable → row.status.adverse = false)
    (bad : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews), ProtectionMechanismFailure m path threat
) :=
@CWE.CryptographicMethod.protection

theorem case_327_alternative_defense_to_693 : (
open CWE CWE.CryptographicMethod in ∀ {A P B : Type} (use : Use A P B) (reviews : List (Review A P B))
    (bad : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews), ∃ m : Protection Unit Unit Bool, UseOfBrokenOrRiskyCryptographicAlgorithm use reviews ∧
      m.required () () ∧ ¬ ProtectionMechanismFailure m () ()
) :=
@CWE.CryptographicMethod.alternative_defense

end VulnologyTests.Proofs.CryptographicMethodProtection
