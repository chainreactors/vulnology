import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.CWE23RelativePathTraversal

/-! CWE-36, Base. Rooted or volume-context path interpretation redirects this
same resolution away from the restricted base. Drive-relative Windows paths
must be interpreted using the actual per-drive context, not POSIX spelling. -/
namespace CWE

abbrev AbsolutePathTraversal (m : PathRestriction Request Resource Directory) (request : Request) : Prop :=
  m.reference.inScope request ∧ ∃ path target,
    m.Escape request path target ∧ m.baseRedirection request path target

theorem absolutePathTraversal_implies_pathTraversal
    {m : PathRestriction Request Resource Directory} {request : Request}
    (h : AbsolutePathTraversal m request) : PathTraversal m request := by
  rcases h.2 with ⟨path, target, escape, _⟩
  exact ⟨h.1, path, target, escape⟩

end CWE
