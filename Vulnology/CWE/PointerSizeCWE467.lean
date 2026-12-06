import Vulnology.CWE.CalculationCore
import Vulnology.CWE.PointerExpressions

/-! CWE-467, Variant, Draft. sizeof a pointer when the intended query concerns
its pointed-to data. Neither a dereference nor an actually wrong numeric size
is added: pointer and pointee sizes may accidentally coincide. -/
namespace CWE

abbrev SizeofPointerInsteadOfPointee (m : PointerSizeQuery Occurrence Pointer)
    (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ pointer,
    m.evaluatesPointerSize occurrence pointer ∧ m.intendedPointeeSize occurrence pointer

theorem intendedQueriesUsePointeeSize_excludes_467
    {m : PointerSizeQuery Occurrence Pointer} {occurrence}
    (correct : ∀ pointer, m.intendedPointeeSize occurrence pointer →
      ¬ m.evaluatesPointerSize occurrence pointer) :
    ¬ SizeofPointerInsteadOfPointee m occurrence := by
  rintro ⟨_, pointer, actual, intended⟩
  exact correct pointer intended actual

end CWE
