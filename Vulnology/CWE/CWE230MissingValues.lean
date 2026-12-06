import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterValues
import Vulnology.CWE.CWE229ValueHandling

/-! CWE-230, Variant. The name is present but a required associated value is
absent, empty, blank or null. An entirely absent name is a different obligation. -/
namespace CWE

abbrev ImproperMissingValueHandling (m : ValueHandling Input Wire Meaning Value) (input : Input) : Prop :=
  m.observed.Failure m.Missing input

theorem missingValueHandling_implies_improperValueHandling
    {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperMissingValueHandling m input) :
    ImproperValueHandling m input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, missing, changed⟩
  exact ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, Or.inl missing, changed⟩

end CWE
