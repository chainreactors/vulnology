import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.CWE22PathRestriction

/-! CWE-23, Base. Parent-navigation effects of this same path/target cause the
directory escape. The input need not be lexically free of a leading separator:
construction may append such input beneath a fixed directory. -/
namespace CWE

abbrev RelativePathTraversal (m : PathRestriction Request Resource Directory) (request : Request) : Prop :=
  m.reference.inScope request ∧ ∃ path target,
    m.Escape request path target ∧ m.parentTraversal request path target

theorem relativePathTraversal_implies_pathTraversal
    {m : PathRestriction Request Resource Directory} {request : Request}
    (h : RelativePathTraversal m request) : PathTraversal m request := by
  rcases h.2 with ⟨path, target, escape, _⟩
  exact ⟨h.1, path, target, escape⟩

end CWE
