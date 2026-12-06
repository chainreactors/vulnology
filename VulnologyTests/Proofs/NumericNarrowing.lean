import Vulnology.CWE.NumericNarrowing

namespace VulnologyTests.Proofs.NumericNarrowing

theorem case_197_narrowing_implies_681 : (
open CWE in ∀ {Q V : Type} {m : NumericConversion Q V} {q}, NumericTruncation m q → IncorrectNumericConversion m q
) :=
@CWE.numericTruncation_implies_incorrectNumericConversion

end VulnologyTests.Proofs.NumericNarrowing
