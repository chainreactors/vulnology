import Vulnology.Mod.PathRestriction
import Vulnology.CWE.CWE28DotDotBackslash

/-! CWE-29, Variant. The applied backslash parent component has an actual
preceding backslash in this same original input. -/
namespace CWE

abbrev BackslashDotDotBackslashTraversal (m : ParentPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .backslash ParentPathSyntax.Occurrence.Preceded request

theorem backslashDotDotBackslash_implies_dotDotBackslashTraversal
    {m : ParentPathInput Request Resource Directory} {request : Request}
    (h : BackslashDotDotBackslashTraversal m request) : DotDotBackslashTraversal m request :=
  parentInputTraversal_weaken_context (fun _ _ => trivial) h

end CWE
