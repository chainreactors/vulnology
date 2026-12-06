import Vulnology.Mod.PathRestriction
import Vulnology.CWE.ParentPathInput

/-! CWE-24, Variant. An original ../ occurrence is actually parent navigation
in an externally constructed path that escapes its required directory. -/
namespace CWE

abbrev DotDotSlashTraversal (m : ParentPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .slash (fun _ => True) request

theorem dotDotSlash_implies_relativePathTraversal
    {m : ParentPathInput Request Resource Directory} {request : Request}
    (h : DotDotSlashTraversal m request) : RelativePathTraversal m.restriction request :=
  parentInputTraversal_implies_relativePathTraversal h

end CWE
