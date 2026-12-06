import VulnologyExamples.RegularExpressionExamples

namespace VulnologyTests.Proofs.RegularExpressionExamples

theorem regular_expression_625_implies_185_under_independent_alignment : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ (m : RegularExpressionRestriction Unit Configuration (List Nat)), (∀ matched, Decision.Agrees (m.matching.expectedMatch () (m.matching.input ())) matched → (m.consume () matched = some true ↔ m.allowed () (m.matching.input ()))) → PermissiveRegularExpression m () → IncorrectRegularExpression m.matching ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in fun _ aligned => permissiveRegularExpression_implies_incorrect aligned

theorem regular_expression_exact_all_actual_events_no_185 : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ request execution (actual : evaluate exactProgram request = .ran execution), ¬ IncorrectRegularExpression (model exactApproval exactProgram request execution actual).matching ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in exact_no_185

theorem regular_expression_exact_all_actual_events_no_625 : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ request execution (actual : evaluate exactProgram request = .ran execution), ¬ PermissiveRegularExpression (model exactApproval exactProgram request execution actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in exact_no_625

theorem regular_expression_all_valid_byte_inputs_exact_availability : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ input occurrence, input.length ≤ maxInputBytes → input.all (fun byte => byte < 256) = true → evaluate exactProgram ⟨occurrence,some input⟩ = .ran (event exactConfiguration input (some (.literal 65)) (.matched (input == [65])) (run plain .full false false maxBudget (.literal 65) input).trace)
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in exact_evaluation

theorem regular_expression_wildcard_overallows : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval broad (request [66]) broadEvent broad_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in broad_625

theorem regular_expression_unanchored_search_overallows : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval searching (request [88,65,89]) searchEvent search_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in search_625

theorem regular_expression_prefix_overallows_suffix : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval prefixing (request [65,88]) prefixEvent prefix_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in prefix_625

theorem regular_expression_case_flag_overallows : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval folded (request [97]) foldedEvent folded_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in folded_625

theorem regular_expression_dotall_flag_overallows_newline : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval dotAll (request [10]) dotAllEvent dotAll_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in dotAll_625

theorem regular_expression_negative_match_restriction_overallows : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model denyApproval denyMiss (request [65]) denyEvent deny_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in deny_625

theorem regular_expression_wrong_rejection_is_185_only : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in IncorrectRegularExpression (model exactApproval narrow (request [65]) narrowEvent narrow_actual).matching () ∧ ¬ PermissiveRegularExpression (model exactApproval narrow (request [65]) narrowEvent narrow_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ⟨narrow_185,narrow_no_625⟩

theorem regular_expression_observation_is_185_without_restriction_use : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in IncorrectRegularExpression (model exactApproval observing (request [66]) observedEvent observed_actual).matching () ∧ ¬ PermissiveRegularExpression (model exactApproval observing (request [66]) observedEvent observed_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ⟨observed_185,CWE.RegularExpressionExamples.observed_no_625⟩

theorem regular_expression_accurate_wide_match_still_permissive : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ¬ IncorrectRegularExpression (model wideMatchApproval broad (request [66]) broadEvent broad_actual).matching () ∧ PermissiveRegularExpression (model wideMatchApproval broad (request [66]) broadEvent broad_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in accurate_wide_match_still_625

theorem regular_expression_unrelated_constant_gate_is_not_regex_restriction : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ¬ PermissiveRegularExpression unrelatedGate ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in unrelated_constant_gate_not_625

theorem regular_expression_invalid_pattern_actual_attempt_185 : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in IncorrectRegularExpression (model exactApproval invalid (request [65]) invalidEvent invalid_actual).matching ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in invalid_185

theorem regular_expression_forged_report_cannot_hide_match : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (present (.forge false) (evaluate broad (request [66]))).reported = some false ∧ PermissiveRegularExpression (model exactApproval broad (request [66]) broadEvent broad_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ⟨rfl,broad_625⟩

theorem regular_expression_constant_is_not_regex_execution : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ value request execution, evaluate (.constant value) request ≠ .ran execution
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro value request execution impossible; cases impossible

theorem regular_expression_deny_is_not_regex_execution : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ request execution, evaluate .deny request ≠ .ran execution
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro request execution impossible; cases impossible

theorem regular_expression_budget_exhaustion_retains_partial_trace : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in evaluate tiny (request [65]) = .error (.engine (.exhausted 1)) [.candidate ⟨0,1⟩,.derived 0 (.literal 65) .epsilon]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in exhausted_keeps_partial_trace

theorem regular_expression_derivative_state_limit_retains_partial_trace : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∃ trace, evaluate growing (request [65,65]) = .error (.engine (.stateLimit 1)) trace ∧ trace.length = 3
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in state_limit_keeps_partial_trace

theorem regular_expression_scan_never_creates_budget : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ flags fuel expression input position trace, (scan flags fuel expression input position trace).remaining ≤ fuel
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in scan_remaining_le

theorem regular_expression_scan_always_preserves_trace_prefix : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ flags fuel expression input position trace, ∃ suffix, (scan flags fuel expression input position trace).trace = trace ++ suffix
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in scan_preserves_prefix

theorem regular_expression_actual_sequence_star_alternation : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run plain .full false false maxBudget (.sequence (.literal 65) (.star (.alternate (.literal 66) (.literal 67)))) [65,66,67,66]).result = .ok true
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in actual_sequence_star_alternation

theorem regular_expression_anchored_search_rejects_surrounding_bytes : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run plain .search true true maxBudget (.literal 65) [88,65,89]).result = .ok false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in anchored_search_rejects_surrounding_bytes

theorem regular_expression_prefix_does_not_search_later : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run plain .prefix false false maxBudget (.literal 65) [88,65]).result = .ok false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in prefix_does_not_search_later

theorem regular_expression_dot_without_flag_rejects_newline : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run plain .full false false maxBudget .any [10]).result = .ok false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in dot_does_not_match_newline_without_flag

theorem regular_expression_nullable_star_does_not_loop : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run plain .full false false maxBudget (.star .epsilon) []).result = .ok true
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in nullable_star_does_not_loop

theorem regular_expression_complete_audit_prefix : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in execute_audit

theorem regular_expression_budget_error_retains_history : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, (execute (fun input => present .exact (evaluate tiny input)) (request [65]) history).2 = history ++ [⟨71,.error (.engine (.exhausted 1))⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in errors_preserve_history

theorem regular_expression_missing_source_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (.regex { exactConfiguration with source := none }) (request [65]) = .error .missingSource [] ∧ (execute (fun input => present .exact (evaluate (.regex { exactConfiguration with source := none }) input)) (request [65]) history).2 = history ++ [⟨71,.error .missingSource⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_missing_input_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (exactProgram) ((⟨71,none⟩ : Request)) = .error .missingInput [] ∧ (execute (fun input => present .exact (evaluate (exactProgram) input)) ((⟨71,none⟩ : Request)) history).2 = history ++ [⟨71,.error .missingInput⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_unknown_language_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (.regex { exactConfiguration with language := .unsupported }) (request [65]) = .error .unsupportedLanguage [] ∧ (execute (fun input => present .exact (evaluate (.regex { exactConfiguration with language := .unsupported }) input)) (request [65]) history).2 = history ++ [⟨71,.error .unsupportedLanguage⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_unknown_flags_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (.regex { exactConfiguration with flags := none }) (request [65]) = .error .unknownFlags [] ∧ (execute (fun input => present .exact (evaluate (.regex { exactConfiguration with flags := none }) input)) (request [65]) history).2 = history ++ [⟨71,.error .unknownFlags⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_unknown_mode_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (.regex { exactConfiguration with mode := none }) (request [65]) = .error .unknownMode [] ∧ (execute (fun input => present .exact (evaluate (.regex { exactConfiguration with mode := none }) input)) (request [65]) history).2 = history ++ [⟨71,.error .unknownMode⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_invalid_byte_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (exactProgram) (request [256]) = .error .invalidByte [] ∧ (execute (fun input => present .exact (evaluate (exactProgram) input)) (request [256]) history).2 = history ++ [⟨71,.error .invalidByte⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_oversized_input_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (exactProgram) (request (List.replicate 17 65)) = .error .inputTooLong [] ∧ (execute (fun input => present .exact (evaluate (exactProgram) input)) (request (List.replicate 17 65)) history).2 = history ++ [⟨71,.error .inputTooLong⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_oversized_budget_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (.regex { exactConfiguration with budget := maxBudget + 1 }) (request [65]) = .error .budgetLimit [] ∧ (execute (fun input => present .exact (evaluate (.regex { exactConfiguration with budget := maxBudget + 1 }) input)) (request [65]) history).2 = history ++ [⟨71,.error .budgetLimit⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_denied_explicit_audited : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ∀ history, evaluate (.deny) (request [65]) = .error .denied [] ∧ (execute (fun input => present .exact (evaluate (.deny) input)) (request [65]) history).2 = history ++ [⟨71,.error .denied⟩]
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by intro history; exact ⟨by decide,rfl⟩

theorem regular_expression_invalid_literal : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in compile (.literal 256) = .error .invalidLiteral
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

theorem regular_expression_unsupported_source : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in compile .unsupported = .error .unsupportedSyntax
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

theorem regular_expression_missing_star_operand : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in compile .missingOperand = .error .missingOperand
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

theorem regular_expression_source_depth_limit : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in compile ((List.range 8).foldl (fun body _ => Syntax.star body) (.literal 65)) = .error .depthLimit
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

theorem regular_expression_source_node_limit : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in compile ((List.range 6).foldl (fun body _ => Syntax.alternate body body) (.literal 65)) = .error .nodeLimit
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

theorem case_186_invalid_pattern_boundary : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in IncorrectRegularExpression (model exactApproval invalid (request [65]) invalidEvent invalid_actual).matching () ∧ ¬ OverlyRestrictiveRegularExpression (model exactApproval invalid (request [65]) invalidEvent invalid_actual).matching ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ⟨invalid_185, fun miss => nomatch (restrictive_iff.mp miss).1⟩

theorem case_186_deny_misses_intended_input : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in OverlyRestrictiveRegularExpression (model denyApproval denyMiss (request [65]) denyEvent deny_actual).matching () ∧ PermissiveRegularExpression (model denyApproval denyMiss (request [65]) denyEvent deny_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ⟨restrictive_iff.mpr ⟨rfl, rfl⟩, deny_625⟩

end VulnologyTests.Proofs.RegularExpressionExamples
