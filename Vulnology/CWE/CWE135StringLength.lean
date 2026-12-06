import Vulnology.CWE.CWE682IncorrectCalculation

namespace CWE

/-- Bind the length calculation and its independent correctness policy to the
same string at the same occurrence. The representation can support multibyte
characters even when this particular string contains only ASCII. -/
structure StringLengthCalculation (Occurrence Text Result : Type) where
  text : Occurrence → Text
  multibyteCapable : Occurrence → Prop
  length : Calculation (Occurrence × Text) Result

def StringLengthCalculation.calculation (m : StringLengthCalculation Occurrence Text Result) :=
  m.length.reindex (fun site => (site, m.text site))

def IncorrectMultibyteStringLength (m : StringLengthCalculation Occurrence Text Result) (site : Occurrence) : Prop :=
  m.multibyteCapable site ∧ m.calculation.inScope site ∧
    ∃ result, m.calculation.produced site result ∧ ¬ m.calculation.correct site result

theorem incorrectStringLength_implies_incorrectCalculation
    {m : StringLengthCalculation Occurrence Text Result} {site}
    (wrong : IncorrectMultibyteStringLength m site)
    (used : ∀ result, m.calculation.produced site result → ¬ m.calculation.correct site result →
      ∃ use, m.calculation.consumed site result use) : IncorrectCalculation m.calculation site := by
  obtain ⟨_, scope, result, produced, incorrect⟩ := wrong
  obtain ⟨use, consumed⟩ := used result produced incorrect
  exact ⟨scope, result, use, produced, incorrect, consumed⟩

end CWE
