import Vulnology.CWE.DirectoryParentPaths
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.ParentPathRun

/-! A retained parent occurrence has a contiguous deletion strictly before
its original body. Exact output equality alone would lose occurrence identity. -/
namespace CWE.ParentPathSyntax

structure ErasedBefore (pattern : List Char) (original current : Occurrence) : Prop where
  nonempty : pattern ≠ []
  separator : current.separator = original.separator
  before : ∃ left right, original.before = left ++ pattern ++ right ∧ current.before = left ++ right
  after : current.after = original.after
  performed : DataTransform.eraseFirst pattern original.render.toList = current.render.toList

theorem ErasedBefore.before_shorter {pattern : List Char} {original current : Occurrence}
    (h : ErasedBefore pattern original current) : current.before.length < original.before.length := by
  rcases h.before with ⟨left, right, originalBefore, currentBefore⟩
  have positive := List.length_pos_iff.mpr h.nonempty
  simp only [originalBefore, currentBefore, List.length_append]
  omega

end CWE.ParentPathSyntax
