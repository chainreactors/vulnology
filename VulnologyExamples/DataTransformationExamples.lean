import Vulnology.Theories.DataTransform
import Vulnology.CWE.DataTransformation
import Vulnology.CWE.CWE182UnsafeCollapse

namespace CWE.TransformationExamples

abbrev Text := List Char

def stripParent (input : Text) : Text := DataTransform.eraseFirst ['.', '.', '/'] input
def noParent (input : Text) : Prop := DataTransform.containsFragment ['.', '.', '/'] input = false

instance (input : Text) : Decidable (noParent input) :=
  inferInstanceAs (Decidable (_ = false))

abbrev filtering (transform : Text → Text) (required : Text → Prop)
    (delivered : Text → Text → Prop := fun input output => output = transform input) : DataFilter Text Text where
  transformation := {
    inScope := fun _ => True
    input := id
    output := transform
    performed := fun _ input output => delivered input output
    required := fun _ => required }
  reduces := fun _ input output => List.Sublist output input ∧ input ≠ output
  reductionChanges := fun _ _ _ reduction => reduction.2

abbrev singlePass : DataFilter Text Text := filtering stripParent noParent

theorem nested_parent_is_exposed : UnsafeDataCollapse singlePass "....//".toList := by
  exact ⟨trivial, rfl, ⟨DataTransform.eraseFirst_sublist _ _, by decide⟩, by decide⟩

theorem collapse_has_actual_reduction :
    stripParent "....//".toList = "../".toList ∧
      (stripParent "....//".toList).length < "....//".toList.length := by
  decide

theorem harmless_reduction_is_not_collapse : ¬ UnsafeDataCollapse singlePass "../file".toList := by
  intro h
  exact h.2.2.2 (by decide)

theorem unsafe_unchanged_is_not_collapse :
    ¬ UnsafeDataCollapse (filtering id noParent) "../".toList := by
  intro h
  exact h.2.2.1.2 rfl

theorem unperformed_reduction_is_not_collapse :
    ¬ UnsafeDataCollapse (filtering stripParent noParent (fun _ _ => False)) "....//".toList :=
  fun h => h.2.1

abbrev checkedFilter : DataFilter Text Text :=
  filtering stripParent noParent
    (fun input output => DataTransform.transformThenValidate stripParent noParent input = some output)

theorem checked_all_inputs_safe (input : Text) : ¬ UnsafeDataCollapse checkedFilter input :=
  safeFilterOutputs_exclude_unsafeCollapse
    (f := checkedFilter)
    (fun _ _ delivered => DataTransform.transformThenValidate_returns_valid delivered) input

theorem checked_rejects_new_parent :
    DataTransform.transformThenValidate stripParent noParent "....//".toList = none := by
  rfl

end CWE.TransformationExamples
