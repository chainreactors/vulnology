import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.OccurrenceRule

/-! Required and additional special-element occurrences use shared grammar
slots. Observed positions and slot attribution must describe the same actual
input and handling result. Missing syntax requires no invented token witness. -/
namespace CWE

structure SpecialElementCardinality (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  observed : ObservedSpecialElements Input Wire Meaning (List SyntaxOccurrence)
  rule : Input → OccurrenceRule

end CWE
