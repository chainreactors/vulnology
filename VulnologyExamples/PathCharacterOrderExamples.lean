import Vulnology.CWE.PathCharacters
import Vulnology.Mod.ValidationOrder

/-! The official 44/45 relationship note is conditional: explicit filtering,
a decisive prior check, its accepted input and the invalidated output must all
refer to this same occurrence. Mere presence of an internal dot proves none. -/
namespace CWE.PathCharacterOrderExamples

open PathCharacterExamples TransformationExamples

def safePath (text : Text) : Prop :=
  PathCharacterExamples.intended (PathEquivalenceExamples.resolve (String.mk text))

instance (text : Text) : Decidable (safePath text) :=
  inferInstanceAs (Decidable (PathEquivalenceExamples.resolve (String.mk text) ≠ PathEquivalenceExamples.protectedObject))

abbrev dotFilter : DataFilter Text Text := filtering removeDots safePath
abbrev precheck : ValidationOrder dotFilter.transformation Nat :=
  ValidationOrderExamples.sequence removeDots safePath (fun input => some (decide (safePath input)))

theorem internal_dot_can_invalidate_precheck : ValidateBeforeFilter dotFilter precheck "protected/se.cret".toList := by
  exact ⟨⟨trivial, trivial, trivial⟩, rfl, trivial, (by decide : (0 : Nat) < 1),
    rfl, (by dsimp [safePath]; decide), (by dsimp [safePath]; decide)⟩

theorem internal_dots_can_invalidate_precheck : ValidateBeforeFilter dotFilter precheck "protected/se...cret".toList := by
  exact ⟨⟨trivial, trivial, trivial⟩, rfl, trivial, (by decide : (0 : Nat) < 1),
    rfl, (by dsimp [safePath]; decide), (by dsimp [safePath]; decide)⟩

theorem internal_dot_actually_reduces : removeDots "protected/se.cret".toList = "protected/secret".toList ∧
    List.Sublist (removeDots "protected/se.cret".toList) "protected/se.cret".toList := by
  exact ⟨rfl, List.filter_sublist⟩

theorem internal_dot_filter_collapses : UnsafeDataCollapse dotFilter "protected/se.cret".toList :=
  validateBeforeFilter_with_reduction_implies_unsafeCollapse internal_dot_can_invalidate_precheck
    ⟨List.filter_sublist, by decide⟩

abbrev rechecked : ValidationOrder dotFilter.transformation Nat :=
  { precheck with reliesOnPrecheck := fun _ => False }

theorem effective_recheck_excludes_order_defect (raw) : ¬ ValidateBeforeFilter dotFilter rechecked raw :=
  fun h => h.2.2.1

theorem safe_filtered_name_is_not_order_defect : ¬ ValidateBeforeFilter dotFilter precheck "public/report.txt".toList := by
  intro h
  apply h.2.2.2.2.2.2
  dsimp [safePath]
  decide

end CWE.PathCharacterOrderExamples
