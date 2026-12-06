import Vulnology.CWE.RadixParsing

namespace VulnologyTests.Proofs.RadixParsing

theorem case_1389_approved_radix_handling : (
open CWE in ∀ {I V : Type} (p : Radix.Parser I V) (i : I), p.accountsFor i → ¬ IncorrectParsingOfNumbersWithDifferentRadices p i
) :=
@CWE.correctRadixHandling_excludes_1389

end VulnologyTests.Proofs.RadixParsing
