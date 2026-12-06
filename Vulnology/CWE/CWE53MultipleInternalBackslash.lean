import Vulnology.CWE.PathFragment
import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.ParentPaths
import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.CWE52MultipleTrailingSlash

/-! CWE-53, Variant. The received spelling's exact original span is
interpreted in the admitted construction and resolves outside the required
resource policy. Same-object equivalence and content disclosure are separate. -/
namespace CWE

abbrev MultipleInternalBackslashPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Internal '\\' 2) request

end CWE
