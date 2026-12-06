import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.OccurrenceRule
import Vulnology.CWE.SpecialElementCardinality

/-! CWE-166, Base. An expected special element is missing and handling the
same upstream input yields an unintended result. Correct rejection is allowed
by the approved handling policy; absence alone is not a weakness. -/
namespace CWE

abbrev ImproperMissingSpecialElementHandling (m : SpecialElementCardinality Input Wire Meaning)
    (input : Input) : Prop :=
  m.observed.Failure (fun input uses => (m.rule input).Missing uses) input

theorem missingSpecialElementHandling_implies_improperSpecialElementNeutralization
    {m : SpecialElementCardinality Input Wire Meaning} {input}
    (h : ImproperMissingSpecialElementHandling m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
