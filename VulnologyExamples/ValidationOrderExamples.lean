import Vulnology.CWE.ValidationOrderCore
import Vulnology.Mod.DataTransformation
import VulnologyExamples.ValidationExamples
import Vulnology.CWE.CWE181ValidateBeforeFilter

namespace CWE.ValidationOrderExamples

open TransformationExamples

def notAdmin (input : Text) : Prop := input ≠ "admin".toList

instance (input : Text) : Decidable (notAdmin input) :=
  inferInstanceAs (Decidable (_ ≠ _))

def stripMarker (input : Text) : Text := DataTransform.eraseFirst ['X'] input

abbrev markerFilter : DataFilter Text Text := filtering stripMarker notAdmin

abbrev sequence (transform : Text → Text) (required : Text → Prop)
    (check : Text → Option Bool) :
    ValidationOrder (filtering transform required).transformation Nat where
  validation := {
    site := {
      inScope := fun _ => True
      received := fun _ => True
      mustValidate := fun _ => True
      check := check }
    extract := id
    valid := required }
  inputBinding := fun _ => rfl
  scopeBinding := fun _ => Iff.rfl
  propertyBinding := fun _ _ => Iff.rfl
  order := {
    before := Nat.lt
    irreflexive := Nat.lt_irrefl
    transitive := Nat.lt_trans }
  checkedAt := fun _ => 0
  transformedAt := fun _ => 1
  reliesOnPrecheck := fun _ => True
  requiresTransformFirst := fun _ => True

abbrev filterSequence : ValidationOrder markerFilter.transformation Nat :=
  sequence stripMarker notAdmin (fun input => some (decide (notAdmin input)))

theorem filtering_invalidates_precheck :
    ValidateBeforeFilter markerFilter filterSequence "adXmin".toList := by
  exact ⟨⟨trivial, trivial, trivial⟩, rfl, trivial,
    (by decide : (0 : Nat) < 1), rfl, by decide, by decide⟩

theorem filtered_value_collapses : UnsafeDataCollapse markerFilter "adXmin".toList :=
  validateBeforeFilter_with_reduction_implies_unsafeCollapse filtering_invalidates_precheck
    ⟨DataTransform.eraseFirst_sublist _ _, by decide⟩

theorem unchanged_safe_value_is_not_order_defect :
    ¬ ValidateBeforeFilter markerFilter filterSequence "guest".toList := by
  intro h
  exact h.2.2.2.2.2.2 (by decide)

theorem rejected_input_is_not_missed_by_filter :
    ¬ ValidateBeforeFilter markerFilter filterSequence "admin".toList := by
  intro h
  exact (by decide : ¬ (some false : Option Bool) = some true) h.2.2.2.2.1

abbrev recheckedFilter : ValidationOrder markerFilter.transformation Nat :=
  { filterSequence with reliesOnPrecheck := fun _ => False }

theorem effective_output_recheck_excludes_filter_order_defect (input : Text) :
    ¬ ValidateBeforeFilter markerFilter recheckedFilter input := fun h => h.2.2.1

/-- A small alias normalization, with resource interpretation defined by the
normal form. It makes no assumption about Unicode or a platform filesystem. -/
def normalize (input : Text) : Text :=
  if input = "ADMIN".toList then "admin".toList else input

theorem normalize_idempotent (input : Text) : normalize (normalize input) = normalize input := by
  simp only [normalize]
  split <;> simp_all

abbrev aliasCanonicalization : Canonicalization Text Text where
  transformation := (filtering normalize notAdmin).transformation
  canonical := fun value => normalize value = value
  equivalent := fun input output => normalize input = normalize output
  canonicalOutput := by
    rintro _ input output rfl
    exact normalize_idempotent input
  equivalentOutput := by
    rintro _ input output rfl
    exact (normalize_idempotent input).symm

abbrev canonicalSequence : ValidationOrder aliasCanonicalization.transformation Nat :=
  sequence normalize notAdmin (fun input => some (decide (notAdmin input)))

theorem alias_bypasses_early_validation :
    ValidateBeforeCanonicalize aliasCanonicalization canonicalSequence "ADMIN".toList := by
  exact ⟨⟨trivial, trivial, trivial⟩, rfl, trivial, trivial, ⟨true, rfl⟩,
    (by decide : (0 : Nat) < 1)⟩

theorem canonical_output_is_forbidden :
    ¬ notAdmin (normalize "ADMIN".toList) := by decide

abbrev canonicalFirst : ValidationOrder aliasCanonicalization.transformation Nat :=
  { canonicalSequence with checkedAt := fun _ => 1, transformedAt := fun _ => 0 }

theorem canonical_first_excludes_wrong_order (input : Text) :
    ¬ ValidateBeforeCanonicalize aliasCanonicalization canonicalFirst input :=
  canonicalizeFirst_excludes_validateBeforeCanonicalize (by decide : (0 : Nat) < 1)

abbrev filterFirst : ValidationOrder markerFilter.transformation Nat :=
  { filterSequence with checkedAt := fun _ => 1, transformedAt := fun _ => 0 }

theorem filter_first_excludes_wrong_order (input : Text) :
    ¬ ValidateBeforeFilter markerFilter filterFirst input :=
  filterFirst_excludes_validateBeforeFilter (by decide : (0 : Nat) < 1)

abbrev earlyFormatCheck : ValidationOrder aliasCanonicalization.transformation Nat :=
  { canonicalSequence with
      requiresTransformFirst := fun _ => False
      reliesOnPrecheck := fun _ => False }

theorem early_format_check_is_not_wrong_order (input : Text) :
    ¬ ValidateBeforeCanonicalize aliasCanonicalization earlyFormatCheck input := fun h => h.2.2.1

abbrev absentCheck : ValidationOrder aliasCanonicalization.transformation Nat :=
  sequence normalize notAdmin (fun _ => none)

theorem absent_check_is_not_early_validation (input : Text) :
    ¬ ValidateBeforeCanonicalize aliasCanonicalization absentCheck input := by
  rintro ⟨_, _, _, _, ⟨decision, checked⟩, _⟩
  cases checked

abbrev effectiveRecheck : ValidationOrder aliasCanonicalization.transformation Nat :=
  { canonicalSequence with reliesOnPrecheck := fun _ => False }

theorem effective_output_recheck_excludes_canonical_order_defect (input : Text) :
    ¬ ValidateBeforeCanonicalize aliasCanonicalization effectiveRecheck input := fun h => h.2.2.2.1

end CWE.ValidationOrderExamples
