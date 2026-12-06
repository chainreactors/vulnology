import Vulnology.CWE.PreviousOutput

namespace VulnologyTests.Proofs.PreviousOutput

theorem case_342_single_possible_continuation : (
open CWE CWE.OutputHistory in ∀ {V : Type} (a : OutputHistory V) (h : List V), a.exact h ↔ width h a 1
) :=
@CWE.OutputHistory.exact_iff

theorem case_342_to_340 : (
open CWE CWE.OutputHistory in ∀ {S V : Type} {m : RandomScheme S (OutputHistory V)} {s : S} {h : List V} {minimum : Nat}, PredictableExactValueFromPreviousValues m s h → 1 < minimum → GenerationOfPredictableNumbersOrIdentifiers m s (minimumWidth h minimum)
) :=
@CWE.OutputHistory.exact_to_limit

theorem case_343_to_340 : (
open CWE CWE.OutputHistory in ∀ {S V : Type} {m : RandomScheme S (OutputHistory V)} {s : S} {h : List V} {comparison minimum : Nat}, PredictableValueRangeFromPreviousValues m s h comparison → comparison ≤ minimum → GenerationOfPredictableNumbersOrIdentifiers m s (minimumWidth h minimum)
) :=
@CWE.OutputHistory.range_to_limit

end VulnologyTests.Proofs.PreviousOutput
