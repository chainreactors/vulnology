import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.OccurrenceRule
import Vulnology.CWE.CWE166MissingSpecialElement

/-! CWE-167, Base. An actual forbidden occurrence or distinct occurrences
beyond the approved capacity accompany unintended handling of the same input. -/
namespace CWE

abbrev ImproperAdditionalSpecialElementHandling (m : SpecialElementCardinality Input Wire Meaning)
    (input : Input) : Prop :=
  m.observed.Failure (fun input uses => (m.rule input).Additional uses) input

theorem additionalSpecialElementHandling_implies_improperSpecialElementNeutralization
    {m : SpecialElementCardinality Input Wire Meaning} {input}
    (h : ImproperAdditionalSpecialElementHandling m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
