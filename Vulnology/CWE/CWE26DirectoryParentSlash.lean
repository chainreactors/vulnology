import Vulnology.CWE.ParentPaths
import Vulnology.CWE.DirectoryParentInput

/-! CWE-26, Variant. The actual original context includes /dir/../, with dir
being a normal component under the approved grammar, and parent navigation
participates in the same externally constructed path's escape. -/
namespace CWE

abbrev DirectoryParentSlashTraversal (m : DirectoryParentInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .slash request

theorem directoryParentSlash_implies_slashDotDotSlashTraversal
    {m : DirectoryParentInput Request Resource Directory} {request : Request}
    (h : DirectoryParentSlashTraversal m request) : SlashDotDotSlashTraversal m.parent request :=
  directoryParentTraversal_implies_precededParent h

end CWE
