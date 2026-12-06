import Vulnology.CWE.CryptographicHashMethod

namespace VulnologyTests.Proofs.CryptographicHashMethod

theorem case_328_hash_to_327 : (
open CWE CWE.CryptographicMethod in ∀ {U A R P B : Type} (h : HashSecurity U A R) (u : U) (algorithm : A)
    (use : Use A P B) (reviews : List (Review A P B)) (basis : B)
    (observed : h.used u algorithm → use.selected = some (.algorithm algorithm)) (applies : basis ∈ use.applicable)
    (methodReview : ∀ property, h.expected u property → h.Attainable u algorithm property →
      Adverse reviews (.algorithm algorithm) basis)
    (weak : UseOfWeakHash h u algorithm), UseOfBrokenOrRiskyCryptographicAlgorithm use reviews
) :=
@CWE.CryptographicMethod.hash

theorem case_328_contextual_hash_acceptable_method_to_327 : (
open CWE CWE.CryptographicMethod in ∃ (h : HashSecurity Unit Unit Unit), UseOfWeakHash h () () ∧
      ¬ UseOfBrokenOrRiskyCryptographicAlgorithm
        (⟨some (.algorithm ()), [()]⟩ : Use Unit Unit Unit) [⟨.algorithm (), (), .acceptable⟩]
) :=
@CWE.CryptographicMethod.contextual_hash_acceptable_method

end VulnologyTests.Proofs.CryptographicHashMethod
