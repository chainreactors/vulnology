import Vulnology.CWE.ParentPaths
import Vulnology.CWE.CWE26DirectoryParentSlash

/-! CWE-30, Variant. The approved original directory context uses backslashes.
The same directory name and applied parent occurrence must come from this input. -/
namespace CWE

abbrev DirectoryParentBackslashTraversal (m : DirectoryParentInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .backslash request

theorem directoryParentBackslash_implies_backslashDotDotBackslashTraversal
    {m : DirectoryParentInput Request Resource Directory} {request : Request}
    (h : DirectoryParentBackslashTraversal m request) : BackslashDotDotBackslashTraversal m.parent request :=
  directoryParentTraversal_implies_precededParent h

end CWE
