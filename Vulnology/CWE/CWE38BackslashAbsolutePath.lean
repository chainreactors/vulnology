import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE37SlashAbsolutePath

/-! CWE-38, Variant. A backslash-root prefix is applied using the actual root
context; a backslash that is merely literal data is insufficient. -/
namespace CWE

abbrev BackslashAbsolutePathTraversal (m : RootedPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun anchor => anchor = .backslash) request

theorem backslashAbsolute_implies_absolutePathTraversal
    {m : RootedPathInput Request Resource Directory} {request : Request}
    (h : BackslashAbsolutePathTraversal m request) : AbsolutePathTraversal m.restriction request :=
  rootedInputTraversal_implies_absolutePathTraversal h

end CWE
