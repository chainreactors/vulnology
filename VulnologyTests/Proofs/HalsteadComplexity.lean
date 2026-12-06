import Vulnology.CWE.HalsteadComplexity

namespace VulnologyTests.Proofs.HalsteadComplexity

theorem case_1122_to_1120_measure : (
open CWE in ∀ (k : Halstead.Measure) (xs : List Halstead.Token) (n : Halstead.Limit k), ExcessiveHalsteadComplexity k xs n ↔ ExcessiveCodeComplexity (Halstead.measure k) Halstead.Above xs n
) :=
fun k xs n => Iff.rfl

end VulnologyTests.Proofs.HalsteadComplexity
