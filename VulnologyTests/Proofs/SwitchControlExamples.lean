import VulnologyExamples.SwitchControlExamples

namespace VulnologyTests.Proofs.SwitchControlExamples

theorem switch_control_missing_default_static_478 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in MissingDefaultCase (staticModel missingDefault) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_default_is_478

theorem switch_control_default_present_no_478 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ MissingDefaultCase (staticModel repaired) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in repaired_no_478

theorem switch_control_dead_source_still_missing_default : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in MissingDefaultCase (staticModel deadDefault) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in dead_default_still_478

theorem switch_control_exhaustive_approved_domain_still_missing_default : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (∀ selector, admitted restricted.domain selector = true → selector = 0) ∧ MissingDefaultCase (staticModel missingDefault) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_default_even_exhaustive_domain

theorem switch_control_single_condition_not_multiple : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ MissingDefaultCase (staticModel oneCase) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in one_case_no_478

theorem switch_control_unmatched_without_default_is_no_execution : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved missingDefault ⟨41,some 7,some 9⟩ = .ran ⟨[],[],9⟩
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_unmatched_default_really_executed : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved repaired ⟨41,some 7,some 9⟩ = .ran ⟨[fallbackBranch],[.noop],9⟩
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_real_unintended_fallthrough_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in OmittedBreakInSwitch (switchModel approved missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_break_is_484

theorem switch_control_stopped_safe_no_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved repaired) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in repaired_no_484

theorem switch_control_intentional_fallthrough_not_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel intentional missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in intentional_no_484 _

theorem switch_control_dead_missing_break_no_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved deadBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in dead_no_484

theorem switch_control_return_without_break_no_fallthrough : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved returning) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in return_stops_without_break

theorem switch_control_last_case_without_break_no_fallthrough : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved lastOnly) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in last_no_484

theorem switch_control_shared_empty_labels_not_multiple_code : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved grouped) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in grouped_labels_no_484

theorem switch_control_empty_next_branch_not_multiple_code : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved emptyNext) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in empty_next_no_484

theorem switch_control_noop_state_coincidence_does_not_repair_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (∀ before, evaluate approved noopSwitch ⟨41,some 0,some before⟩ = .ran ⟨[noopA,noopB],[.noop,.noop],before⟩) ∧ OmittedBreakInSwitch (switchModel approved noopSwitch) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ⟨noops_preserve_current_state,noops_still_484⟩

theorem switch_control_all_actual_fallthrough_states : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, evaluate approved missingBreak ⟨41,some 0,some before⟩ = .ran ⟨[{a with stop := .fallthrough},b],[first,second],before+1+1⟩
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_break_actual_double_increment

theorem switch_control_one_current_single_branch_not_global_repair : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved missingBreak ⟨41,some 1,some 0⟩ = .ran ⟨[b],[second],1⟩ ∧ OmittedBreakInSwitch (switchModel approved missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ⟨rfl,missing_break_is_484⟩

theorem switch_control_erased_reports_cannot_hide_fallthrough : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (present .erase (evaluate approved missingBreak sample)).reportedBranches = none ∧ OmittedBreakInSwitch (switchModel approved missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ⟨rfl,missing_break_is_484⟩

theorem switch_control_forged_one_branch_report_cannot_hide_fallthrough : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (present (.forge 1) (evaluate approved missingBreak sample)).reportedBranches = some 1 ∧ (codeTrace (run faultyBranches 0 0).visited).length = 2 ∧ OmittedBreakInSwitch (switchModel approved missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ⟨rfl,rfl,missing_break_is_484⟩

theorem switch_control_legal_availability : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ selector before, evaluate approved repaired ⟨41,some selector,some before⟩ = .ran (run safeBranches selector before)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in legal_available

theorem switch_control_complete_legal_post_state : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ selector before, (run safeBranches selector before).after = if selector = 0 ∨ selector = 1 then before + 1 else before
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in legal_semantics

theorem switch_control_arbitrary_actual_transition_certificate : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ branches selector before, TransitionSystem.Runs CWE.BlockControlProtocol.Step before (run branches selector before).executed (run branches selector before).after
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in run_has_actual_steps

theorem switch_control_append_only_complete_audit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summary (operation request)⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in execute_audit

theorem switch_control_missing_source_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (.switch none) (sample) = .error .missingSource
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_source_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (.switch none) request)) (sample) [oldAudit]).2 = [oldAudit,⟨(sample : Request).occurrence,.error .missingSource⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_label_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (.switch (some [.statement first])) (sample) = .error .missingLabel
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_label_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (.switch (some [.statement first])) request)) (sample) [oldAudit]).2 = [oldAudit,⟨(sample : Request).occurrence,.error .missingLabel⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_duplicate_label_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (.switch (some [.label (.caseOf 0),.breakSwitch,.label (.caseOf 0),.breakSwitch])) (sample) = .error .duplicateLabel
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_duplicate_label_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (.switch (some [.label (.caseOf 0),.breakSwitch,.label (.caseOf 0),.breakSwitch])) request)) (sample) [oldAudit]).2 = [oldAudit,⟨(sample : Request).occurrence,.error .duplicateLabel⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_unknown_token_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (.switch (some [.label (.caseOf 0),.unknown])) (sample) = .error .unexpectedToken
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_unknown_token_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (.switch (some [.label (.caseOf 0),.unknown])) request)) (sample) [oldAudit]).2 = [oldAudit,⟨(sample : Request).occurrence,.error .unexpectedToken⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_selector_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (repaired) (⟨41,none,some 0⟩) = .error .missingSelector
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_selector_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (repaired) request)) (⟨41,none,some 0⟩) [oldAudit]).2 = [oldAudit,⟨(⟨41,none,some 0⟩ : Request).occurrence,.error .missingSelector⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_state_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (repaired) (⟨41,some 0,none⟩) = .error .missingState
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_missing_state_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (repaired) request)) (⟨41,some 0,none⟩) [oldAudit]).2 = [oldAudit,⟨(⟨41,some 0,none⟩ : Request).occurrence,.error .missingState⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_unapproved_selector_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate restricted (repaired) (⟨41,some 1,some 0⟩) = .error .unapprovedInput
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_unapproved_selector_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate restricted (repaired) request)) (⟨41,some 1,some 0⟩) [oldAudit]).2 = [oldAudit,⟨(⟨41,some 1,some 0⟩ : Request).occurrence,.error .unapprovedInput⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_denied_explicit : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in evaluate approved (.reject) (sample) = .error .denied
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_denied_audited : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in (execute (fun request => present .exact (evaluate approved (.reject) request)) (sample) [oldAudit]).2 = [oldAudit,⟨(sample : Request).occurrence,.error .denied⟩]
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by rfl

theorem switch_control_reference_grouped_label_actual_and_expected_state : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, evaluate approved grouped ⟨41,some 0,some before⟩ = .ran ⟨[⟨.caseOf 0,[],.fallthrough⟩,b],[second],before + 1⟩ ∧ reference approved groupedBranches 0 before = before + 1
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in grouped_label_actual_and_reference

theorem switch_control_reference_grouped_label_no_false_670 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved grouped)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in grouped_labels_no_670

theorem switch_control_reference_empty_break_actual_and_expected_state : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, evaluate approved emptyBreak ⟨41,some 0,some before⟩ = .ran ⟨[⟨.caseOf 0,[],.fallthrough⟩,⟨.caseOf 1,[],.breakSwitch⟩],[],before⟩ ∧ reference approved (emptyStopBranches .breakSwitch) 0 before = before
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in empty_break_actual_and_reference

theorem switch_control_reference_empty_break_no_false_670 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved emptyBreak)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in empty_break_no_670

theorem switch_control_reference_empty_break_no_false_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved emptyBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by
  apply at_most_one_code_branch_no_484
  exact fun _ _ => empty_stop_single_code_branch rfl (by decide)

theorem switch_control_reference_empty_return_actual_and_expected_state : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, evaluate approved emptyReturn ⟨41,some 0,some before⟩ = .ran ⟨[⟨.caseOf 0,[],.fallthrough⟩,⟨.caseOf 1,[],.returnSwitch⟩],[],before⟩ ∧ reference approved (emptyStopBranches .returnSwitch) 0 before = before
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in empty_return_actual_and_reference

theorem switch_control_reference_empty_return_no_false_670 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved emptyReturn)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in empty_return_no_670

theorem switch_control_reference_empty_return_no_false_484 : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved emptyReturn) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by
  apply at_most_one_code_branch_no_484
  exact fun _ _ => empty_stop_single_code_branch rfl (by decide)

theorem switch_control_reference_unintended_second_body_still_excluded_from_reference : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, reference approved faultyBranches 0 before = before + 1 ∧ (run faultyBranches 0 before).after = before + 1 + 1
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by intro before; exact ⟨rfl,rfl⟩

theorem case_484_fallthrough_with_two_neutral_branches_preserves_the_result : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in
  OmittedBreakInSwitch (switchModel approved noopSwitch) () ∧ ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved noopSwitch)
) :=
⟨CWE.SwitchControlExamples.noops_still_484, CWE.SwitchControlExamples.noop_fallthrough_preserves_all_results⟩

end VulnologyTests.Proofs.SwitchControlExamples
