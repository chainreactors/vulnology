import Vulnology.Mod.ParameterHandling
import Vulnology.CWE.HandlingProjection
import Vulnology.CWE.MissingParameterPop

/-! CWE-234, Variant. Fewer arguments than expected are actually supplied, yet
the actual execution requests the expected number of stack pops and violates
handling intent. Missing arguments without this effect do not establish 234. -/
namespace CWE

abbrev FailureToHandleMissingParameter (m : MissingParameterPop Input Wire Meaning) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem missingParameterPop_implies_improperParameterHandling
    {m : MissingParameterPop Input Wire Meaning} {input} (h : FailureToHandleMissingParameter m input) :
    ImproperParameterHandling m.parameters input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed,
    ⟨missing, _, _⟩, changed⟩
  exact ⟨scope, received, wire, outcome, observation.parameters, produced, interpreted,
    ⟨observation, observed, rfl⟩, Or.inl missing, changed⟩

end CWE
