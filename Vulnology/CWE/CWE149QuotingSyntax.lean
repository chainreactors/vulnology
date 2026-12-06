import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.OccurrenceRule
import Vulnology.CWE.QuotingSyntax

/-! CWE-149, Variant. Actual injected, missing, duplicated or malformed quote
use changes interpretation. Absence needs no fabricated quote occurrence. -/
namespace CWE

abbrev ImproperQuotingSyntaxNeutralization (m : QuotingSyntax Input Wire Meaning) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem quotingSyntaxNeutralization_implies_improperSpecialElementNeutralization
    {m : QuotingSyntax Input Wire Meaning} {input}
    (h : ImproperQuotingSyntaxNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
