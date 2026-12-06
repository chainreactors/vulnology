import Vulnology.CWE.DirectoryParentPaths
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.CWE27MultipleInternalSlash

/-! CWE-31, Variant. Original multiple internal backslash-parent components
are bound to an actual surviving parent occurrence and the same escaping path. -/
namespace CWE

abbrev MultipleInternalBackslashTraversal (m : MultipleParentInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .backslash request

theorem multipleInternalBackslash_implies_backslashDotDotBackslashTraversal
    {m : MultipleParentInput Request Resource Directory} {request : Request}
    (h : MultipleInternalBackslashTraversal m request) : BackslashDotDotBackslashTraversal m.directory.parent request :=
  multipleParentTraversal_implies_precededParent h

end CWE
