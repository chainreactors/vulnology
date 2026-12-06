import Vulnology.CWE.PathSpelling
import Vulnology.CWE.CWE44InternalDot

/-! CWE-45, Variant. The original character form participates in the
admitted path's actual interpretation and non-policy resolution. Literal
characters, same-object identity and completed disclosure remain separate. -/
namespace CWE

abbrev MultipleInternalDotPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Internal '.' 2) request

theorem multipleInternalDot_implies_internalDot
    {m : PathSpellingInput Request Resource} {request : Request}
    (h : MultipleInternalDotPathInput m request) : InternalDotPathInput m request := by
  apply pathSpellingFailure_weaken_form (h := h)
  rintro fragment ⟨before, after, count, lower, value⟩
  exact ⟨before, after, count, Nat.le_trans (by decide) lower, value⟩

end CWE
