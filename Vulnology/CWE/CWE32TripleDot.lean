import Vulnology.CWE.RelativePathFragment
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.ParentPaths
import Vulnology.Mod.DataTransformation

/-! CWE-32, Variant. An original triple-dot fragment actually participates in
parent navigation. Native interpretation and filtering collapse are distinct
ways of satisfying the application contract. -/
namespace CWE

abbrev TripleDotTraversal (m : RelativePathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun value => value = ['.', '.', '.']) request

theorem tripleDot_implies_relativePathTraversal
    {m : RelativePathInput Request Resource Directory} {request : Request}
    (h : TripleDotTraversal m request) : RelativePathTraversal m.restriction request :=
  relativeFragmentTraversal_implies_relativePathTraversal h

end CWE
