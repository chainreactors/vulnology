import Vulnology.CWE.RadixConversion

namespace VulnologyTests.Proofs.RadixConversion

theorem case_1389_observed_numeric_disagreement : (
open CWE CWE.Radix in ∀ {I V : Type} (p : Parser I V) (i : I), p.agreement i = .numericOutcome → IncorrectParsingOfNumbersWithDifferentRadices p i → IncorrectTypeConversion p.conversion i
) :=
@CWE.Radix.numeric_disagreement_implies_704

theorem case_1389_radices_can_overlap_on_one_input : (
open CWE CWE.Radix in ∃ (p : Parser Unit Nat), IncorrectParsingOfNumbersWithDifferentRadices p () ∧ ¬ IncorrectTypeConversion p.conversion ()
) :=
CWE.Radix.different_radix_same_value

end VulnologyTests.Proofs.RadixConversion
