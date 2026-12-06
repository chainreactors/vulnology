import Vulnology.CWE.DirectoryParentPaths
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.MultipleParentInput

/-! CWE-27, Variant. The original input has multiple consecutive internal ../
components after a normal directory, and an actual surviving occurrence
participates in the same constructed path's directory escape. -/
namespace CWE

abbrev MultipleInternalSlashTraversal (m : MultipleParentInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .slash request

theorem multipleInternalSlash_implies_slashDotDotSlashTraversal
    {m : MultipleParentInput Request Resource Directory} {request : Request}
    (h : MultipleInternalSlashTraversal m request) : SlashDotDotSlashTraversal m.directory.parent request :=
  multipleParentTraversal_implies_precededParent h

end CWE
