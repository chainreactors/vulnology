import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterValues
import Vulnology.CWE.ValueHandling

/-! CWE-229, Base. The expected values of an actual named parameter are absent,
extra or unsupported, and actual handling fails the approved intent. -/
namespace CWE

abbrev ImproperValueHandling (m : ValueHandling Input Wire Meaning Value) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem valueHandling_implies_improperSyntacticStructureHandling
    {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperValueHandling m input) :
    ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Defect) input :=
  handlingObservationFailure_implies_improperSyntacticStructureHandling h

end CWE
