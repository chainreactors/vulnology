import Vulnology.CWE.CalculationCore
import Vulnology.CWE.UrlInputHandling

/-! CWE-177: actual improper handling of an input with some or all of its
content URL/hex encoded. Merely containing valid percent encoding is not a
defect, and a rejected malformed representation need not be one either. -/
namespace CWE

def ImproperHandlingOfUrlEncoding
    (m : UrlInputHandling Request Source Behavior) (request : Request) : Prop :=
  m.calculation.inScope request ∧ m.received request (m.source request) ∧
    m.urlEncoded (m.source request) ∧ ∃ behavior,
      m.calculation.produced request behavior ∧ ¬ m.calculation.correct request behavior

theorem correctUrlHandling_excludes_177
    {m : UrlInputHandling Request Source Behavior} {request}
    (correct : ∀ behavior, m.calculation.produced request behavior → m.calculation.correct request behavior) :
    ¬ ImproperHandlingOfUrlEncoding m request := by
  rintro ⟨_, _, _, behavior, actual, wrong⟩
  exact wrong (correct behavior actual)

end CWE
