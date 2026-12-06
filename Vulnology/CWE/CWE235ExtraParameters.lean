import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.CWE233ParameterHandling

/-! CWE-235, Variant. Distinct actual occurrences of the same supported name
exceed its expected capacity. Unsupported names are a separate defect. -/
namespace CWE

abbrev ImproperExtraParameterHandling (m : ParameterHandling Input Wire Meaning) (input : Input) : Prop :=
  m.observed.Failure m.Extra input

theorem extraParameterHandling_implies_improperParameterHandling
    {m : ParameterHandling Input Wire Meaning} {input} (h : ImproperExtraParameterHandling m input) :
    ImproperParameterHandling m input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, extra, changed⟩
  exact ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, Or.inr (Or.inl extra), changed⟩

end CWE
