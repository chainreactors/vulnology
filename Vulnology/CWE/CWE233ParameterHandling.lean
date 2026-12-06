import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterHandling

/-! CWE-233, Base. Actual parameter/field/argument name multiplicity or support
violates its specification, and the same handling result deviates from intent. -/
namespace CWE

abbrev ImproperParameterHandling (m : ParameterHandling Input Wire Meaning) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem parameterHandling_implies_improperSyntacticStructureHandling
    {m : ParameterHandling Input Wire Meaning} {input} (h : ImproperParameterHandling m input) :
    ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Defect) input :=
  handlingObservationFailure_implies_improperSyntacticStructureHandling h

end CWE
