import Vulnology.CWE.DirectoryParentPaths
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.ParentPathErasure

namespace CWE

universe u v w

structure MultipleParentInput (Request : Type u) (Resource : Type v) (Directory : Type w) where
  directory : DirectoryParentInput Request Resource Directory
  /-- Approved source-grammar component boundary before the run's directory. -/
  boundary : Request → List Char → Prop

abbrev MultipleParentInput.Traversal (m : MultipleParentInput Request Resource Directory)
    (separator : ParentPathSyntax.Separator) (request : Request) : Prop :=
  m.directory.parent.restriction.reference.inScope request ∧
    ∃ (run : ParentPathSyntax.Run) (index : Nat) (path : String) (target : Resource),
    run.separator = separator ∧ 2 ≤ run.count ∧ index < run.count ∧
      m.boundary request run.before ∧ m.directory.approvedName request run.separator run.directory ∧
        m.directory.parent.applied request (run.occurrence index) path target ∧
          m.directory.parent.restriction.Escape request path target

theorem multipleParentTraversal_implies_precededParent
    {m : MultipleParentInput Request Resource Directory} {separator : ParentPathSyntax.Separator} {request : Request}
    (h : m.Traversal separator request) :
    m.directory.parent.Traversal separator ParentPathSyntax.Occurrence.Preceded request := by
  rcases h with ⟨scope, run, index, path, target, delimiter, _, _, _, _, applied, escape⟩
  exact ⟨scope, run.occurrence index, path, target, delimiter, run.occurrence_preceded index, applied, escape⟩

theorem multipleParentTraversal_original_run_bound
    {m : MultipleParentInput Request Resource Directory} {separator : ParentPathSyntax.Separator} {request : Request}
    (h : m.Traversal separator request) : ∃ run : ParentPathSyntax.Run,
      run.separator = separator ∧ 2 ≤ run.count ∧ run.render = m.directory.parent.source request := by
  rcases h with ⟨_, run, index, path, target, delimiter, multiple, within, _, _, applied, _⟩
  exact ⟨run, delimiter, multiple, (run.occurrence_render within).symm.trans
    (m.directory.parent.sourceBinding _ _ _ _ applied)⟩

end CWE
