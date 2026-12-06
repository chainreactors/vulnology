import Vulnology.CWE.RelativePathFragment
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.ParentPaths
import Vulnology.Mod.DataTransformation
import Vulnology.CWE.CWE34DoubledDotDotSlash

/-! CWE-35, Variant. The exact original .../...// spelling is bound to actual
parent navigation of the same escaping constructed path. -/
namespace CWE

abbrev DoubledTripleDotSlashTraversal (m : RelativePathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun value => value = ['.', '.', '.', '/', '.', '.', '.', '/', '/']) request

theorem doubledTripleDotSlash_implies_relativePathTraversal
    {m : RelativePathInput Request Resource Directory} {request : Request}
    (h : DoubledTripleDotSlashTraversal m request) : RelativePathTraversal m.restriction request :=
  relativeFragmentTraversal_implies_relativePathTraversal h

end CWE
