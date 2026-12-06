import Vulnology.CWE.PathSpelling
import Vulnology.CWE.CWE46TrailingSpace

/-! CWE-47, Variant. The original character form participates in the
admitted path's actual interpretation and non-policy resolution. Literal
characters, same-object identity and completed disclosure remain separate. -/
namespace CWE

abbrev LeadingSpacePathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Leading ' ' 1) request

end CWE
