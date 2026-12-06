import Vulnology.CWE.CryptographicMethod
import Vulnology.CWE.PasswordHashEffort

namespace CWE.CryptographicMethod

variable {U A W P B : Type}

/-- The password effort threshold may be contextual. The independent method-level
review must connect the affordable test to the same configured scheme and basis. -/
theorem password (m : PasswordHashWork U A W) (u : U) (algorithm : A)
    (use : Use A P B) (reviews : List (Review A P B)) (basis : B)
    (observed : m.generated u algorithm → use.selected = some (.algorithm algorithm)) (applies : basis ∈ use.applicable)
    (methodReview : m.passwordInput u → ∀ w, m.offlineTest u algorithm w → m.affordable u w →
      Adverse reviews (.algorithm algorithm) basis)
    (cheap : PasswordHashWithInsufficientEffort m u algorithm) : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews := by
  obtain ⟨generated, passwordInput, w, check, affordable⟩ := cheap
  exact of_review (observed generated) applies (methodReview passwordInput w check affordable)

theorem cheap_test_acceptable_method :
    ∃ m : PasswordHashWork Unit Unit Unit, PasswordHashWithInsufficientEffort m () () ∧
      ¬ UseOfBrokenOrRiskyCryptographicAlgorithm
        (⟨some (.algorithm ()), [()]⟩ : Use Unit Unit Unit) [⟨.algorithm (), (), .acceptable⟩] := by
  let m : PasswordHashWork Unit Unit Unit := ⟨fun _ _ => True, fun _ => True, fun _ _ _ => True, fun _ _ => True⟩
  exact ⟨m, ⟨trivial, trivial, (), trivial, trivial⟩, clear (.algorithm ()) ()⟩

end CWE.CryptographicMethod
