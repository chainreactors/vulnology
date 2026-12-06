import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.RootedPathInput

/-! CWE-37, Variant. A slash-root prefix in the original accepted input is
actually applied to the same escaping path resolution. -/
namespace CWE

abbrev SlashAbsolutePathTraversal (m : RootedPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun anchor => anchor = .slash) request

theorem slashAbsolute_implies_absolutePathTraversal
    {m : RootedPathInput Request Resource Directory} {request : Request}
    (h : SlashAbsolutePathTraversal m request) : AbsolutePathTraversal m.restriction request :=
  rootedInputTraversal_implies_absolutePathTraversal h

end CWE
