import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterValues
import Vulnology.CWE.CWE231ExtraValues

/-! CWE-232, Variant. A supplied value is not defined or supported for its
actual supported name. It may be lexically well-formed and correctly typed. -/
namespace CWE

abbrev ImproperUndefinedValueHandling (m : ValueHandling Input Wire Meaning Value) (input : Input) : Prop :=
  m.observed.Failure m.Undefined input

theorem undefinedValueHandling_implies_improperValueHandling
    {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperUndefinedValueHandling m input) :
    ImproperValueHandling m input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, undefined, changed⟩
  exact ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, Or.inr (Or.inr undefined), changed⟩

end CWE
