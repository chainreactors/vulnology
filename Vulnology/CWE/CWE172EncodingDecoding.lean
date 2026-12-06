import Vulnology.Mod.DataTransformation
import Vulnology.CWE.CWE1474NonEquivalentTransformation

/-! CWE-172, Class. Encoding or decoding actually changes the data's meaning;
a different spelling, alternate valid encoding, or rejected conversion alone
does not establish this defect. -/
namespace CWE

abbrev ImproperEncodingOrDecoding
    (t : CodingTransformation Request Source Target Meaning) (request : Request) : Prop :=
  NonEquivalentTransformation t.representation request

theorem improperCoding_implies_nonEquivalentTransformation
    {t : CodingTransformation Request Source Target Meaning} {request : Request}
    (h : ImproperEncodingOrDecoding t request) :
    NonEquivalentTransformation t.representation request := h

end CWE
