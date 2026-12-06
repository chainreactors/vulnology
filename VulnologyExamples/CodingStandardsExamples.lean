import Vulnology.Mod.CodingStandards
import Vulnology.Mod.SourceConventionsSource

namespace CWE.CodingStandardsExamples

open CodingStandards Conventions

def coding : Rule Unit Nat Nat := ⟨"coding", .general, fun _ => true, fun _ => .ok [4]⟩
def other : Rule Unit Nat Nat := { coding with id := "other" }
def clean : Rule Unit Nat Nat := { coding with inspect := fun _ => .ok [] }
def failed : Rule Unit Nat Nat := { coding with inspect := fun _ => .error 17 }
def outside : Rule Unit Nat Nat := { coding with applies := fun _ => false }

abbrev model (rules : List (Rule Unit Nat Nat)) (kind : ArtifactKind := .sourceCode) : Model Unit Nat Nat :=
  ⟨⟨(), kind, rules⟩, fun rule => rule.id = "coding"⟩

theorem a_general_coding_rule_needs_no_style_or_exploit :
    ImproperAdherenceToCodingStandards (model [coding]) ∧
      ¬ InappropriateSourceCodeStyle (model [coding]).assessment := by decide

theorem a_conforming_rule_does_not_erase_another_violation :
    ImproperAdherenceToCodingStandards (model [clean, coding]) := by decide

theorem coding_rules_can_constrain_development_artifacts :
    ImproperAdherenceToCodingStandards (model [coding] .architecture) := by decide

theorem a_different_purpose_with_the_same_facet_does_not_supply_a_witness :
    InsufficientAdherenceToConventions (model [other]).assessment ∧
      ¬ ImproperAdherenceToCodingStandards (model [other]) := by decide

theorem failure_of_an_unapproved_rule_does_not_supply_a_witness :
    coding.violated () ∧ ¬ ImproperAdherenceToCodingStandards (model []) := by decide

theorem conforming_selected_rules_exclude_a_witness :
    ¬ ImproperAdherenceToCodingStandards (model [clean, other]) := by decide

theorem an_out_of_scope_rule_is_not_conforming :
    outside.check () = .error .outsideScope ∧ ¬ outside.conforms () ∧
      ¬ ImproperAdherenceToCodingStandards (model [outside]) := ⟨rfl, by decide, by decide⟩

theorem an_inspection_error_is_not_conformance_or_violation :
    failed.check () = .error (.inspection 17) ∧ ¬ failed.conforms () ∧
      ¬ ImproperAdherenceToCodingStandards (model [failed]) := ⟨rfl, by decide, by decide⟩

theorem failed_inspections_do_not_erase_an_observed_witness :
    ImproperAdherenceToCodingStandards (model [coding, failed]) ∧
      failed.check () = .error (.inspection 17) := ⟨by decide, rfl⟩

abbrev policy : Text.Source.Policy :=
  ⟨"witness-source-conventions-policy/1", "unit", [⟨"indent", "spaces-only-indentation", none⟩]⟩
abbrev file : Text.File := ⟨"unit", "body\n\treturn\n"⟩

theorem original_source_check_retains_violation_sites :
    Text.Source.check policy file "indent" = .ok (.ok [2]) := rfl

theorem a_policy_for_another_artifact_is_rejected :
    Text.Source.check policy { file with scope := "other" } "indent" =
      .error (.scopeMismatch "unit" "other") := rfl

theorem an_empty_policy_is_not_a_conformance_assessment :
    Text.Source.check { policy with rules := [] } file "indent" = .error .noRules := rfl

theorem duplicate_rules_are_rejected :
    Text.Source.check { policy with rules := policy.rules ++ policy.rules } file "indent" =
      .error (.duplicateRule "indent") := rfl

theorem unknown_rule_syntax_is_not_a_conforming_rule :
    Text.Source.check { policy with rules := [⟨"indent", "unrecognized", none⟩] } file "indent" =
      .error (.invalidRule "indent" "unrecognized") := rfl

theorem missing_rule_is_not_a_conforming_rule :
    Text.Source.check policy file "absent" = .error (.missingRule "absent") := rfl

theorem unsupported_source_retains_the_original_error :
    Text.Source.check policy { file with bytes := "body\nbad\rline" } "indent" =
      .ok (.error (.inspection (.unsupportedSeparator 2))) := rfl

end CWE.CodingStandardsExamples
