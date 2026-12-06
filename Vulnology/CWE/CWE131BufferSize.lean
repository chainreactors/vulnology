import Vulnology.CWE.CalculationCore

/-! CWE-131, Base. A produced size intended for this buffer allocation violates
its independently approved sizing policy. Legitimate padding may be correct. -/
namespace CWE

structure BufferSizeCalculation (Request : Type u) (Buffer : Type v) where
  calculation : Calculation Request Int
  target : Request → Buffer
  needed : Request → Nat
  forAllocation : Request → Buffer → Int → Prop
  correctSufficient : ∀ request amount, calculation.correct request amount →
    (needed request : Int) ≤ amount

abbrev IncorrectBufferSize (m : BufferSizeCalculation Request Buffer) (request : Request) : Prop :=
  m.calculation.inScope request ∧ ∃ amount, m.calculation.produced request amount ∧
    m.forAllocation request (m.target request) amount ∧ ¬ m.calculation.correct request amount

theorem correctBufferSizes_exclude_incorrectBufferSize
    {m : BufferSizeCalculation Request Buffer}
    (correct : ∀ request amount, m.calculation.inScope request →
      m.calculation.produced request amount → m.forAllocation request (m.target request) amount →
        m.calculation.correct request amount) (request : Request) :
    ¬ IncorrectBufferSize m request := by
  rintro ⟨scope, amount, produced, used, wrong⟩
  exact wrong (correct request amount scope produced used)

end CWE
