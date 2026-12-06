import Vulnology.CWE.IntegerShift

/-! CWE-1335, Base, Draft. Negative or over-width counts on the same actual
integer shift. No fabricated result, incorrect-result or sensitive-use premise
is added. Defined/undefined behavior is selected by the source interpretation;
CWE taxonomy alone does not establish CWE-682. -/
namespace CWE

abbrev IncorrectBitwiseShiftOfInteger (m : IntegerShift Occurrence Word) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ word direction amount,
    m.executed occurrence word direction amount ∧ (amount < 0 ∨ (m.bits word : Int) ≤ amount)

theorem validActualShiftCounts_excludes_1335 {m : IntegerShift Occurrence Word} {occurrence}
    (valid : ∀ word direction amount, m.executed occurrence word direction amount → m.ValidCount word amount) :
    ¬ IncorrectBitwiseShiftOfInteger m occurrence := by
  rintro ⟨_, word, direction, amount, executed, negative | tooLarge⟩
  · have := (valid word direction amount executed).1; omega
  · have := (valid word direction amount executed).2; omega

theorem negativeActualShift_implies_1335 {m : IntegerShift Occurrence Word} {occurrence word direction amount}
    (scope : m.inScope occurrence) (executed : m.executed occurrence word direction amount)
    (negative : amount < 0) : IncorrectBitwiseShiftOfInteger m occurrence :=
  ⟨scope, word, direction, amount, executed, Or.inl negative⟩

theorem overWidthActualShift_implies_1335 {m : IntegerShift Occurrence Word} {occurrence word direction amount}
    (scope : m.inScope occurrence) (executed : m.executed occurrence word direction amount)
    (tooLarge : (m.bits word : Int) ≤ amount) : IncorrectBitwiseShiftOfInteger m occurrence :=
  ⟨scope, word, direction, amount, executed, Or.inr tooLarge⟩

end CWE
