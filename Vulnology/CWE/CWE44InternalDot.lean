import Vulnology.CWE.PathSpelling
import Vulnology.CWE.CWE43MultipleTrailingDot

/-! CWE-44, Variant. The original character form participates in the
admitted path's actual interpretation and non-policy resolution. Literal
characters, same-object identity and completed disclosure remain separate. -/
namespace CWE

abbrev InternalDotPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Internal '.' 1) request

end CWE
