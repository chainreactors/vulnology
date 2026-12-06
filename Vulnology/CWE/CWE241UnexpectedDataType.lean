import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.TypeHandling

/-! CWE-241, Base. A particular actual element has a type outside its approved
expectations, and actual handling is incorrect. Rejecting it correctly is safe. -/
namespace CWE

abbrev ImproperUnexpectedDataTypeHandling
    (m : ElementTypeHandling Input Wire Meaning Element Tag) (input : Input) : Prop :=
  m.observed.Failure m.Unexpected input

theorem unexpectedDataTypeHandling_implies_improperSyntacticStructureHandling
    {m : ElementTypeHandling Input Wire Meaning Element Tag} {input}
    (h : ImproperUnexpectedDataTypeHandling m input) :
    ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Unexpected) input :=
  handlingObservationFailure_implies_improperSyntacticStructureHandling h

end CWE
