import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.PathRestriction

/-! CWE-22, Base. An externally constructed pathname can resolve outside its
intended directory due to special path elements. An actual file operation is
a separate obligation; external spelling alone does not establish escape. -/
namespace CWE

abbrev PathTraversal (m : PathRestriction Request Resource Directory) (request : Request) : Prop :=
  m.reference.inScope request ∧ ∃ path target, m.Escape request path target

theorem confinedResolutions_exclude_pathTraversal
    {m : PathRestriction Request Resource Directory}
    (confined : ∀ request path target, m.reference.inScope request →
      m.reference.supplied request path → m.reference.resolves request path target →
        m.beneath (m.root request) target) (request : Request) : ¬ PathTraversal m request := by
  rintro ⟨scope, path, target, supplied, _, _, resolves, outside⟩
  exact outside (confined request path target scope supplied resolves)

theorem usedPathTraversal_implies_incorrectResolution
    {m : PathRestriction Request Resource Directory} {request : Request}
    (h : PathTraversal m request)
    (used : ∀ path target, m.Escape request path target → m.reference.uses request path target) :
    IncorrectlyResolvedReference m.reference request := by
  rcases h.2 with ⟨path, target, escape⟩
  exact ⟨h.1, path, target, escape.1, escape.2.2.2.1, used path target escape,
    fun intended => escape.2.2.2.2 ((m.directoryPolicy request target).mp intended)⟩

end CWE
