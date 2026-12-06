import VulnologyExamples.PartialStringExamples

namespace VulnologyTests.Proofs.PartialStringExamples

theorem partial_string_every_inspection_has_real_operands : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (left right operator),
∀ check ∈ scan left right operator,
      check.left = left[check.position]? ∧ check.right = right[check.position]?
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.every_inspection_has_real_operands

theorem partial_string_limited_scan_respects_actual_limit : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (left right count),
(scan left right (.limit count)).length ≤ count
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.limited_scan_respects_actual_limit

theorem partial_string_full_scan_result : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (left right : Bytes),
(scan left right .full).all Inspection.equal = decide (left = right)
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.full_scan_result

theorem partial_string_full_comparison_excludes_187 : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (request reporting event)
    (actual : evaluate ⟨.compare (some .full), reporting⟩ request = .compared event),
¬ PartialStringComparisonWeakness (model ⟨.compare (some .full), reporting⟩ request event actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.full_comparison_excludes_187

theorem partial_string_event_mismatch_is_sound : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (program request event)
    (actual : evaluate program request = .compared event) (unequal : mismatch event.checks),
event.left ≠ event.right
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.event_mismatch_is_sound

theorem partial_string_valid_comparison_available : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (left right scope operator reporting occurrence)
    (leftValid : validBytes left = true) (rightValid : validBytes right = true)
    (scopeValid : validScope scope = true) (operatorValid : validOperator operator = true)
    (leftFits : scope.fits left = true) (rightFits : scope.fits right = true),
let l := entity scope left
    let r := entity scope right
    let checks := scan l r operator
    evaluate ⟨.compare (some operator), reporting⟩ ⟨occurrence, some left, some right, some scope⟩ =
      .compared ⟨scope, l, r, operator, checks, checks.all Inspection.equal, report reporting l r checks⟩
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.valid_comparison_available

theorem partial_string_every_result_is_audited : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (operation request history),
execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩])
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.every_result_is_audited

theorem partial_string_unknown_operands_are_not_strings : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (program occurrence),
evaluate program ⟨occurrence, none, some [], some .whole⟩ = .error .unknownLeft ∧
      evaluate program ⟨occurrence, some [], none, some .whole⟩ = .error .unknownRight ∧
      evaluate program ⟨occurrence, some [], some [], none⟩ = .error .unknownScope
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringRuntime.unknown_operands_are_not_strings

theorem partial_string_truncated_match_is_187 : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in PartialStringComparisonWeakness (model firstOnly differing partialEvent truncated_actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.truncated_match_is_187

theorem partial_string_partial_even_when_result_coincidentally_correct : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let e := event [65, 66] [65, 66] .whole (.limit 1)
    ∃ actual : evaluate firstOnly equalInput = .compared e,
      e.result = true ∧ e.left = e.right ∧ PartialStringComparisonWeakness (model firstOnly equalInput e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.partial_even_when_result_coincidentally_correct

theorem partial_string_all_bytes_without_end_can_still_be_partial : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let r := request [65] [65]
    let e := event [65] [65] .whole (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      e.checks = [⟨0, some 65, some 65⟩] ∧ PartialStringComparisonWeakness (model firstOnly r e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.all_bytes_without_end_can_still_be_partial

theorem partial_string_whole_empty_zero_limit_is_partial : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let r := request [] []
    let p := program (.limit 0)
    let e := event [] [] .whole (.limit 0)
    ∃ actual : evaluate p r = .compared e,
      e.checks = [] ∧ PartialStringComparisonWeakness (model p r e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.whole_empty_zero_limit_is_partial

theorem partial_string_complete_prefix_entity_is_not_partial : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let r := request [65, 66] [65, 67] (.prefix 1)
    let e := event [65, 66] [65, 67] (.prefix 1) (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      e.result = true ∧ ¬ PartialStringComparisonWeakness (model firstOnly r e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.complete_prefix_entity_is_not_partial

theorem partial_string_complete_empty_prefix_needs_no_checks : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let r := request [65] [66] (.prefix 0)
    let p := program (.limit 0)
    let e := event [65] [66] (.prefix 0) (.limit 0)
    ∃ actual : evaluate p r = .compared e,
      e.checks = [] ∧ ¬ PartialStringComparisonWeakness (model p r e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.complete_empty_prefix_needs_no_checks

theorem partial_string_real_early_mismatch_is_not_partial : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let r := request [65, 66] [67, 66]
    let e := event [65, 66] [67, 66] .whole (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      e.result = false ∧ e.checks.length = 1 ∧
      ¬ PartialStringComparisonWeakness (model firstOnly r e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.real_early_mismatch_is_not_partial

theorem partial_string_either_shorter_operand_can_be_missed : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in (∃ actual : evaluate firstOnly (request [65] [65, 66]) =
        .compared (event [65] [65, 66] .whole (.limit 1)),
      PartialStringComparisonWeakness (model firstOnly (request [65] [65, 66]) _ actual) ()) ∧
    (∃ actual : evaluate firstOnly (request [65, 66] [65]) =
        .compared (event [65, 66] [65] .whole (.limit 1)),
      PartialStringComparisonWeakness (model firstOnly (request [65, 66] [65]) _ actual) ())
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.either_shorter_operand_can_be_missed

theorem partial_string_nul_byte_is_not_an_end_marker : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let r := request [0, 65] [0, 66]
    let e := event [0, 65] [0, 66] .whole (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      PartialStringComparisonWeakness (model firstOnly r e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.nul_byte_is_not_an_end_marker

theorem partial_string_forged_reports_do_not_complete_actual_checks : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in let p := program (.limit 1) .forgeFull
    let e := event [65, 66] [65, 67] .whole (.limit 1) .forgeFull
    ∃ actual : evaluate p differing = .compared e,
      e.reported ≠ e.checks ∧ PartialStringComparisonWeakness (model p differing e actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.forged_reports_do_not_complete_actual_checks

theorem partial_string_constant_with_full_report_is_not_a_comparison : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (event : Event),
evaluate ⟨.constant true, .forgeFull⟩ differing ≠ .compared event
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.constant_with_full_report_is_not_a_comparison

theorem partial_string_known_bad_inputs_are_distinct : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in evaluate full (request [256] []) = .error .invalidLeft ∧
    evaluate full (request [] [256]) = .error .invalidRight ∧
    evaluate (program (.limit 66)) differing = .error .invalidOperator ∧
    evaluate ⟨.compare none, .actual⟩ differing = .error .unknownOperator ∧
    evaluate full (request [] [65] (.prefix 1)) = .error .shortLeftPrefix ∧
    evaluate full (request [65] [] (.prefix 1)) = .error .shortRightPrefix
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.known_bad_inputs_are_distinct

theorem partial_string_erased_report_does_not_erase_full_comparison : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in ∀ (request event)
    (actual : evaluate (program .full .erase) request = .compared event),
event.reported = [] ∧ ¬ PartialStringComparisonWeakness (model (program .full .erase) request event actual) ()
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in @CWE.PartialStringExamples.erased_report_does_not_erase_full_comparison

end VulnologyTests.Proofs.PartialStringExamples
