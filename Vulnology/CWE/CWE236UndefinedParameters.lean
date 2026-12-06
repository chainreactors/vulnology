import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.CWE235ExtraParameters

/-! CWE-236, Variant. An actual parameter/field/argument name is undefined or
unsupported. Its values need not be missing, malformed or unsupported. -/
namespace CWE

abbrev ImproperUndefinedParameterHandling (m : ParameterHandling Input Wire Meaning) (input : Input) : Prop :=
  m.observed.Failure m.Undefined input

theorem undefinedParameterHandling_implies_improperParameterHandling
    {m : ParameterHandling Input Wire Meaning} {input} (h : ImproperUndefinedParameterHandling m input) :
    ImproperParameterHandling m input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, undefined, changed⟩
  exact ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, Or.inr (Or.inr undefined), changed⟩

end CWE
