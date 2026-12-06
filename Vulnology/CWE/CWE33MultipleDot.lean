import Vulnology.CWE.RelativePathFragment
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.ParentPaths
import Vulnology.Mod.DataTransformation
import Vulnology.CWE.CWE32TripleDot

/-! CWE-33, Variant. The original four-dot form is bound to its actual
interpretation and escaping construction; it is not a triple-dot substring. -/
namespace CWE

abbrev MultipleDotTraversal (m : RelativePathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun value => value = ['.', '.', '.', '.']) request

theorem multipleDot_implies_relativePathTraversal
    {m : RelativePathInput Request Resource Directory} {request : Request}
    (h : MultipleDotTraversal m request) : RelativePathTraversal m.restriction request :=
  relativeFragmentTraversal_implies_relativePathTraversal h

end CWE
