import Vulnology.Mod.PathRestriction
import Vulnology.CWE.ParentPathSyntax

/-! The exact original occurrence must participate in the same constructed
path's real parent-navigation interpretation. Seeing dot bytes is insufficient. -/
namespace CWE

universe u v w

structure ParentPathInput (Request : Type u) (Resource : Type v) (Directory : Type w) where
  restriction : PathRestriction Request Resource Directory
  source : Request → String
  constructs : Request → String → String → Prop
  applied : Request → ParentPathSyntax.Occurrence → String → Resource → Prop
  sourceBinding : ∀ request occurrence path target,
    applied request occurrence path target → occurrence.render = source request
  constructionBinding : ∀ request occurrence path target,
    applied request occurrence path target → constructs request (source request) path
  navigationBinding : ∀ request occurrence path target,
    applied request occurrence path target → restriction.parentTraversal request path target

abbrev ParentPathInput.Traversal (m : ParentPathInput Request Resource Directory)
    (separator : ParentPathSyntax.Separator) (context : ParentPathSyntax.Occurrence → Prop)
    (request : Request) : Prop :=
  m.restriction.reference.inScope request ∧ ∃ occurrence path target,
    occurrence.separator = separator ∧ context occurrence ∧ m.applied request occurrence path target ∧
      m.restriction.Escape request path target

theorem parentInputTraversal_implies_relativePathTraversal
    {m : ParentPathInput Request Resource Directory} {separator : ParentPathSyntax.Separator}
    {context : ParentPathSyntax.Occurrence → Prop} {request : Request}
    (h : m.Traversal separator context request) : RelativePathTraversal m.restriction request := by
  rcases h with ⟨scope, occurrence, path, target, _, _, applied, escape⟩
  exact ⟨scope, path, target, escape, m.navigationBinding _ _ _ _ applied⟩

theorem parentInputTraversal_weaken_context
    {m : ParentPathInput Request Resource Directory} {separator : ParentPathSyntax.Separator}
    {first second : ParentPathSyntax.Occurrence → Prop} {request : Request}
    (weaken : ∀ occurrence, first occurrence → second occurrence)
    (h : m.Traversal separator first request) : m.Traversal separator second request := by
  rcases h with ⟨scope, occurrence, path, target, spelling, context, applied, escape⟩
  exact ⟨scope, occurrence, path, target, spelling, weaken _ context, applied, escape⟩

theorem safePathRestriction_excludes_parentInputTraversal
    {m : ParentPathInput Request Resource Directory} {request : Request}
    (safe : ¬ PathTraversal m.restriction request)
    (separator : ParentPathSyntax.Separator) (context : ParentPathSyntax.Occurrence → Prop) :
    ¬ m.Traversal separator context request :=
  fun h => safe (relativePathTraversal_implies_pathTraversal
    (parentInputTraversal_implies_relativePathTraversal h))

theorem parentInputTraversal_separator_occurs_in_source
    {m : ParentPathInput Request Resource Directory} {request : Request}
    {separator : ParentPathSyntax.Separator} {context : ParentPathSyntax.Occurrence → Prop}
    (h : m.Traversal separator context request) : separator.character ∈ (m.source request).toList := by
  rcases h with ⟨_, occurrence, path, target, delimiter, _, applied, _⟩
  have present : occurrence.separator.character ∈ occurrence.render.toList := by
    simp [ParentPathSyntax.Occurrence.render]
  rw [delimiter, m.sourceBinding _ _ _ _ applied] at present
  exact present

end CWE
