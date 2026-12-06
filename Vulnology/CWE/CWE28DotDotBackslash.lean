import Vulnology.Mod.PathRestriction
import Vulnology.CWE.CWE25SlashDotDotSlash

/-! CWE-28, Variant. The actual source delimiter and interpretation are
backslash parent navigation, not merely a filename containing backslashes. -/
namespace CWE

abbrev DotDotBackslashTraversal (m : ParentPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .backslash (fun _ => True) request

theorem dotDotBackslash_implies_relativePathTraversal
    {m : ParentPathInput Request Resource Directory} {request : Request}
    (h : DotDotBackslashTraversal m request) : RelativePathTraversal m.restriction request :=
  parentInputTraversal_implies_relativePathTraversal h

end CWE
