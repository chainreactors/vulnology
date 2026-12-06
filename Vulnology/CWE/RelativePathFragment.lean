import Vulnology.Mod.PathRestriction
import Vulnology.CWE.PathFragment

/-! A source fragment is an exact original character span. Its application is
an approved interpretation of that fragment in the same path construction,
not a substring classifier or an observation from another resolution. -/
namespace CWE

universe u v w

structure RelativePathInput (Request : Type u) (Resource : Type v) (Directory : Type w) where
  restriction : PathRestriction Request Resource Directory
  source : Request → String
  constructs : Request → String → String → Prop
  applied : Request → PathFragment → String → Resource → Prop
  sourceBinding : ∀ request fragment path target,
    applied request fragment path target → fragment.render = source request
  constructionBinding : ∀ request fragment path target,
    applied request fragment path target → constructs request (source request) path
  navigationBinding : ∀ request fragment path target,
    applied request fragment path target → restriction.parentTraversal request path target

abbrev RelativePathInput.Traversal (m : RelativePathInput Request Resource Directory)
    (form : List Char → Prop) (request : Request) : Prop :=
  m.restriction.reference.inScope request ∧ ∃ fragment path target,
    form fragment.value ∧ m.applied request fragment path target ∧ m.restriction.Escape request path target

theorem relativeFragmentTraversal_implies_relativePathTraversal
    {m : RelativePathInput Request Resource Directory} {form : List Char → Prop} {request : Request}
    (h : m.Traversal form request) : RelativePathTraversal m.restriction request := by
  rcases h with ⟨scope, fragment, path, target, _, applied, escape⟩
  exact ⟨scope, path, target, escape, m.navigationBinding _ _ _ _ applied⟩

theorem safePathRestriction_excludes_relativeFragmentTraversal
    {m : RelativePathInput Request Resource Directory} {request : Request}
    (safe : ¬ PathTraversal m.restriction request) (form : List Char → Prop) :
    ¬ m.Traversal form request :=
  fun h => safe (relativePathTraversal_implies_pathTraversal
    (relativeFragmentTraversal_implies_relativePathTraversal h))

end CWE
