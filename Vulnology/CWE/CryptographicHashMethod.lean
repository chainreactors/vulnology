import Vulnology.CWE.CryptographicMethod
import Vulnology.CWE.HashResistance

namespace CWE.CryptographicMethod

variable {U A R P B : Type}

theorem hash (h : HashSecurity U A R) (u : U) (algorithm : A)
    (use : Use A P B) (reviews : List (Review A P B)) (basis : B)
    (observed : h.used u algorithm → use.selected = some (.algorithm algorithm)) (applies : basis ∈ use.applicable)
    (methodReview : ∀ property, h.expected u property → h.Attainable u algorithm property →
      Adverse reviews (.algorithm algorithm) basis)
    (weak : UseOfWeakHash h u algorithm) : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews := by
  obtain ⟨used,p,expected,attainable⟩ := weak
  exact of_review (observed used) applies (methodReview p expected attainable)

theorem contextual_hash_acceptable_method :
    ∃ (h : HashSecurity Unit Unit Unit), UseOfWeakHash h () () ∧
      ¬ UseOfBrokenOrRiskyCryptographicAlgorithm
        (⟨some (.algorithm ()), [()]⟩ : Use Unit Unit Unit) [⟨.algorithm (), (), .acceptable⟩] := by
  let h : HashSecurity Unit Unit Unit := ⟨fun _ _ => True, fun _ p => p = .preimage,
    fun _ _ => True, fun _ _ p _ => p = .preimage⟩
  exact ⟨h, ⟨trivial, .preimage, rfl, (), trivial, rfl⟩, clear (.algorithm ()) ()⟩

end CWE.CryptographicMethod
