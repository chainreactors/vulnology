import Vulnology.CWE.CryptographicImplementationMethod

namespace VulnologyTests.Proofs.CryptographicImplementationMethod

theorem case_1240_implementation_to_327 : (
open CWE CWE.CryptographicMethod in ∀ {P A I S Proto : Type} (u : PrimitiveImplementation.Use P A I S)
    (findings : List (PrimitiveImplementation.Finding P A I S)) (reviews : List (Review A Proto S))
    (assessed : ∀ f ∈ findings, u.need = some f.subject.primitive → u.selected = some f.subject →
      f.standard ∈ u.applicable → Adverse reviews (.algorithm f.subject.algorithm) f.standard)
    (bad : UseOfCryptographicPrimitiveWithRiskyImplementation u findings), UseOfBrokenOrRiskyCryptographicAlgorithm (ofImplementation u) reviews
) :=
@CWE.CryptographicMethod.implementation

theorem case_1240_excluded_build_acceptable_method_to_327 : (
open CWE CWE.CryptographicMethod in ∃ (u : PrimitiveImplementation.Use Unit Unit Unit Unit) (fs : List (PrimitiveImplementation.Finding Unit Unit Unit Unit))
      (reviews : List (Review Unit Unit Unit)), UseOfCryptographicPrimitiveWithRiskyImplementation u fs ∧
      ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (ofImplementation u) reviews
) :=
@CWE.CryptographicMethod.excluded_build_acceptable_method

end VulnologyTests.Proofs.CryptographicImplementationMethod
