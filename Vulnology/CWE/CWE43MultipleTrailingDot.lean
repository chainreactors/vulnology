import Vulnology.CWE.PathSpelling
import Vulnology.CWE.CWE42TrailingDot

/-! CWE-43, Variant. The original character form participates in the
admitted path's actual interpretation and non-policy resolution. Literal
characters, same-object identity and completed disclosure remain separate. -/
namespace CWE

abbrev MultipleTrailingDotPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Trailing '.' 2) request

theorem multipleTrailingDot_implies_trailingDot
    {m : PathSpellingInput Request Resource} {request : Request}
    (h : MultipleTrailingDotPathInput m request) : TrailingDotPathInput m request :=
  pathSpellingFailure_weaken_form (fun _ form => PathSpellingSyntax.trailing_weaken_minimum (by decide) form) h

end CWE
