import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE39DriveLetterPath

/-! CWE-40, Variant. A complete server/share prefix is actually applied and
redirects the same path outside the intended namespace and directory. -/
namespace CWE

abbrev UNCSharePathTraversal (m : RootedPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun anchor => ∃ server volume, anchor = .share server volume) request

theorem uncShare_implies_absolutePathTraversal
    {m : RootedPathInput Request Resource Directory} {request : Request}
    (h : UNCSharePathTraversal m request) : AbsolutePathTraversal m.restriction request :=
  rootedInputTraversal_implies_absolutePathTraversal h

end CWE
