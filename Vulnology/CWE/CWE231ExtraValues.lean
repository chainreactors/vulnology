import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterValues
import Vulnology.CWE.CWE230MissingValues

/-! CWE-231, Variant. One actual named parameter carries forbidden or more
value occurrences than allowed. Repeated evidence of one position is not extra. -/
namespace CWE

abbrev ImproperExtraValueHandling (m : ValueHandling Input Wire Meaning Value) (input : Input) : Prop :=
  m.observed.Failure m.Extra input

theorem extraValueHandling_implies_improperValueHandling
    {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperExtraValueHandling m input) :
    ImproperValueHandling m input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, extra, changed⟩
  exact ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, Or.inr (Or.inl extra), changed⟩

end CWE
