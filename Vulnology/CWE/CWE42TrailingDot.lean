import Vulnology.CWE.PathSpelling

/-! CWE-42, Variant. The original character form participates in the
admitted path's actual interpretation and non-policy resolution. Literal
characters, same-object identity and completed disclosure remain separate. -/
namespace CWE

abbrev TrailingDotPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Trailing '.' 1) request

end CWE
