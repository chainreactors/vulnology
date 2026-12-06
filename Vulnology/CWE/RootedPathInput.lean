import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRootSyntax

/-! A parsed original input must actually redirect the same constructed path
and target. Lexical recognition cannot itself establish this application or
an escape. Construction and directive application are host-approved bindings. -/
namespace CWE

universe u v w

structure RootedPathInput (Request : Type u) (Resource : Type v) (Directory : Type w) where
  restriction : PathRestriction Request Resource Directory
  source : Request → String
  parseSource : String → Option PathRootSyntax.Prefix
  constructs : Request → String → String → Prop
  applied : Request → PathRootSyntax.Prefix → String → Resource → Prop
  sourceBinding : ∀ request directive path target,
    applied request directive path target → parseSource (source request) = some directive
  constructionBinding : ∀ request directive path target,
    applied request directive path target → constructs request (source request) path
  redirectionBinding : ∀ request directive path target,
    applied request directive path target → restriction.baseRedirection request path target

abbrev RootedPathInput.Traversal (m : RootedPathInput Request Resource Directory)
    (form : PathRootSyntax.Anchor → Prop) (request : Request) : Prop :=
  m.restriction.reference.inScope request ∧ ∃ directive path target,
    form directive.anchor ∧ m.applied request directive path target ∧ m.restriction.Escape request path target

theorem rootedInputTraversal_implies_absolutePathTraversal
    {m : RootedPathInput Request Resource Directory} {form : PathRootSyntax.Anchor → Prop} {request : Request}
    (h : m.Traversal form request) : AbsolutePathTraversal m.restriction request := by
  rcases h with ⟨scope, directive, path, target, _, applied, escape⟩
  exact ⟨scope, path, target, escape, m.redirectionBinding request directive path target applied⟩

theorem rootedInputTraversal_uses_recognized_anchor
    {m : RootedPathInput Request Resource Directory} {form : PathRootSyntax.Anchor → Prop}
    {request : Request} {recognized : PathRootSyntax.Prefix}
    (parsed : m.parseSource (m.source request) = some recognized) (h : m.Traversal form request) :
    form recognized.anchor := by
  rcases h with ⟨_, directive, path, target, classified, applied, _⟩
  have same := Option.some.inj (parsed.symm.trans (m.sourceBinding request directive path target applied))
  cases same
  exact classified

theorem unrecognizedInput_excludes_rootedInputTraversal
    {m : RootedPathInput Request Resource Directory} {request : Request}
    (unrecognized : m.parseSource (m.source request) = none) (form : PathRootSyntax.Anchor → Prop) :
    ¬ m.Traversal form request := by
  rintro ⟨_, directive, path, target, _, applied, _⟩
  have recognized := m.sourceBinding request directive path target applied
  rw [unrecognized] at recognized
  cases recognized

theorem safePathRestriction_excludes_rootedInputTraversal
    {m : RootedPathInput Request Resource Directory} {request : Request}
    (safe : ¬ PathTraversal m.restriction request) (form : PathRootSyntax.Anchor → Prop) :
    ¬ m.Traversal form request :=
  fun h => safe (absolutePathTraversal_implies_pathTraversal
    (rootedInputTraversal_implies_absolutePathTraversal h))

end CWE
