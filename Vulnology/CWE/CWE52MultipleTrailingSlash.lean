import Vulnology.CWE.PathFragment
import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.ParentPaths
import Vulnology.CWE.ValidationExamples
import Vulnology.CWE.CWE51MultipleInternalSlash

/-! CWE-52, Variant. The received spelling's exact original span is
interpreted in the admitted construction and resolves outside the required
resource policy. Same-object equivalence and content disclosure are separate. -/
namespace CWE

abbrev MultipleTrailingSlashPathInput (m : PathSpellingInput Request Resource) (request : Request) : Prop :=
  m.Failure (PathSpellingSyntax.Trailing '/' 2) request

theorem multipleTrailingSlash_implies_trailingSlash
    {m : PathSpellingInput Request Resource} {request : Request}
    (h : MultipleTrailingSlashPathInput m request) : TrailingSlashPathInput m request :=
  pathSpellingFailure_weaken_form (fun _ form => PathSpellingSyntax.trailing_weaken_minimum (by decide) form) h

end CWE
