import Vulnology.CWE.PositionalNumeral

namespace VulnologyTests.Proofs.PositionalNumeral

theorem case_1389_finite_quantity_equivalence : (
open CWE.Radix.Numeral in ∀ e : Evidence, e.test = true ↔ e.meaning
) :=
CWE.Radix.Numeral.Evidence.correct

end VulnologyTests.Proofs.PositionalNumeral
