import Vulnology.CWE.ValidationSite
import Vulnology.CWE.Validation

/-! CWE-20, Class. A required input property is not validated correctly.
Processing success or demonstrated exploitation is not a prerequisite. -/
namespace CWE

abbrev ImproperInputValidation (v : InputValidation Input) (input : Input) : Prop :=
  v.Applies input ∧ ¬ v.Correct input

theorem correctValidation_excludes_improperInputValidation
    {v : InputValidation Input} {input : Input} (correct : v.Correct input) :
    ¬ ImproperInputValidation v input := fun h => h.2 correct

theorem inputValidation_iff_missing_or_wrong {v : InputValidation Input} {input : Input} :
    ImproperInputValidation v input ↔ v.Applies input ∧
      (v.site.check input = none ∨ ∃ decision, v.site.check input = some decision ∧
        ¬ Decision.Agrees (v.property input) decision) := by
  exact and_congr_right (fun _ => Decision.incorrect_iff_absent_or_wrong _ _)

theorem guarded_processing_has_required_property
    {v : InputValidation Input} {input : Input} {processed : Prop}
    (correct : v.Correct input)
    (gate : processed → v.site.check input = some true) (used : processed) :
    v.property input := Decision.accepted_implies_property correct (gate used)

def InputValidation.requiringAlso (v : InputValidation Input) (other : Input → Prop) :
    InputValidation Input :=
  { v with property := fun input => v.property input ∧ other input }

theorem accepted_without_additional_requirement {v : InputValidation Input} {input : Input}
    {other : Input → Prop} (applies : v.Applies input) (accepted : v.site.check input = some true)
    (valid : v.property input) (omitted : ¬ other input) :
    ImproperInputValidation (v.requiringAlso other) input ∧ ¬ ImproperInputValidation v input := by
  refine ⟨⟨applies, fun correct => omitted ((Decision.accepted_implies_property correct accepted).2)⟩, ?_⟩
  exact correctValidation_excludes_improperInputValidation
    ⟨true, accepted, fun _ => valid, fun _ => rfl⟩

end CWE
