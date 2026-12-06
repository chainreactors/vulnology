import Vulnology.CWE.CryptographicPasswordMethod

namespace VulnologyTests.Proofs.CryptographicPasswordMethod

theorem case_916_password_to_327 : (
open CWE CWE.CryptographicMethod in ∀ {U A W P B : Type} (m : PasswordHashWork U A W) (u : U) (algorithm : A)
    (use : Use A P B) (reviews : List (Review A P B)) (basis : B)
    (observed : m.generated u algorithm → use.selected = some (.algorithm algorithm)) (applies : basis ∈ use.applicable)
    (methodReview : m.passwordInput u → ∀ w, m.offlineTest u algorithm w → m.affordable u w →
      Adverse reviews (.algorithm algorithm) basis)
    (cheap : PasswordHashWithInsufficientEffort m u algorithm), UseOfBrokenOrRiskyCryptographicAlgorithm use reviews
) :=
@CWE.CryptographicMethod.password

theorem case_916_cheap_test_acceptable_method_to_327 : (
open CWE CWE.CryptographicMethod in ∃ m : PasswordHashWork Unit Unit Unit, PasswordHashWithInsufficientEffort m () () ∧
      ¬ UseOfBrokenOrRiskyCryptographicAlgorithm
        (⟨some (.algorithm ()), [()]⟩ : Use Unit Unit Unit) [⟨.algorithm (), (), .acceptable⟩]
) :=
@CWE.CryptographicMethod.cheap_test_acceptable_method

end VulnologyTests.Proofs.CryptographicPasswordMethod
