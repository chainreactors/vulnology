import Vulnology.CWE.PathFragment
import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.ParentPaths
import Vulnology.CWE.ValidationExamples
import Vulnology.CWE.PathSpellingInput

/-! CWE-49, Variant. The received spelling's exact original span is
interpreted in the admitted construction and resolves outside the required
resource policy. Same-object equivalence and content disclosure are separate. -/
namespace CWE

abbrev TrailingSlashPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Trailing '/' 1) request

end CWE
