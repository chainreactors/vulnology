import VulnologyExamples.BlockControlExamples

namespace VulnologyTests.Proofs.BlockControlExamples

theorem block_control_repaired_full_contract : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ∀ request event, evaluate repaired request = .ran event → (flowModel repaired approved).calculation.correct request event
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in repaired_correct

theorem block_control_repaired_no_670 : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel repaired approved)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in repaired_no_670

theorem block_control_repaired_no_483 : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ IncorrectBlockDelimitation (blockModel repaired approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in repaired_no_483

theorem block_control_missing_is_483 : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in IncorrectBlockDelimitation (blockModel missing approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_is_483

theorem block_control_missing_feasible_always_wrong_path : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in AlwaysIncorrectControlFlowImplementation (flowModel missing approved)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_is_670

theorem block_control_all_false_traversals_wrong : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ∀ before, (runParsed missingParsed false before).after = before + 1 ∧ (runParsed missingParsed false before).after ≠ reference approved false before
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_always_on_false_path

theorem block_control_coincidental_current_output : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate missing taken = evaluate repaired taken ∧ IncorrectBlockDelimitation (blockModel missing approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_coincidental_output

theorem block_control_dead_source_still_483 : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in IncorrectBlockDelimitation (blockModel dead approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in dead_still_483

theorem block_control_dead_source_no_feasible_670 : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel dead approved)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in dead_no_670

theorem block_control_partial_enclosure_not_whole_block : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in IncorrectBlockDelimitation (blockModel partialBlock approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in partial_is_483

theorem block_control_one_statement_not_483 : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ IncorrectBlockDelimitation (blockModel one single) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in single_no_483

theorem block_control_one_wrong_run : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate .reset ⟨1,some false,some 1⟩ = .ran ⟨.straight,[.reset],0⟩ ∧ ¬ (flowModel .reset identity).calculation.correct ⟨1,some false,some 1⟩ ⟨.straight,[.reset],0⟩
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in reset_one_wrong

theorem block_control_same_path_correct_run : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (flowModel .reset identity).calculation.correct ⟨1,some false,some 0⟩ ⟨.straight,[.reset],0⟩
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in reset_one_correct

theorem block_control_one_wrong_run_not_always : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel .reset identity)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in reset_not_always_wrong

theorem block_control_actual_transition_system : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ∀ parsed guard before, TransitionSystem.Runs Step before (runParsed parsed guard before).statements (runParsed parsed guard before).after
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in every_execution_has_actual_steps

theorem block_control_legal_availability : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ∀ guard before, evaluate repaired ⟨1,some guard,some before⟩ = .ran (runParsed repairedParsed guard before)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in repaired_available

theorem block_control_actual_block_parser : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in sourceParse missing = .ok missingParsed ∧ sourceParse repaired = .ok repairedParsed
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ⟨rfl,rfl⟩

theorem block_control_erased_report_cannot_hide_path : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (present .erase (evaluate missing notTaken)).reportedPath = none ∧ AlwaysIncorrectControlFlowImplementation (flowModel missing approved)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ⟨rfl,missing_is_670⟩

theorem block_control_forged_report_cannot_fix_block : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (present (.forge .taken) (evaluate missing notTaken)).reportedPath = some .taken ∧ IncorrectBlockDelimitation (blockModel missing approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ⟨rfl,missing_is_483⟩

theorem block_control_constant_no_control_path : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ AlwaysIncorrectControlFlowImplementation (flowModel (.constant 1) approved)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in no_execution_no_670 _ _ (by intro request event impossible; cases impossible)

theorem block_control_audit_preserves_every_history : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summary (operation request)⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in execute_audit

theorem block_control_missing_source_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (.block none) (notTaken) = .error .missingSource
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_source_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (.block none) request)) (notTaken) [oldAudit]).2 = [oldAudit,⟨(notTaken : Request).occurrence,.error .missingSource⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_unclosed_block_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (.block (some [.ifGuard,.openBlock,.statement first])) (notTaken) = .error .unclosedBlock
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_unclosed_block_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (.block (some [.ifGuard,.openBlock,.statement first])) request)) (notTaken) [oldAudit]).2 = [oldAudit,⟨(notTaken : Request).occurrence,.error .unclosedBlock⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_statement_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (.block (some [.ifGuard])) (notTaken) = .error .missingStatement
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_statement_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (.block (some [.ifGuard])) request)) (notTaken) [oldAudit]).2 = [oldAudit,⟨(notTaken : Request).occurrence,.error .missingStatement⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_unexpected_token_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (.block (some [.ifGuard,.unknown])) (notTaken) = .error .unexpectedToken
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_unexpected_token_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (.block (some [.ifGuard,.unknown])) request)) (notTaken) [oldAudit]).2 = [oldAudit,⟨(notTaken : Request).occurrence,.error .unexpectedToken⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_guard_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (repaired) (⟨31,none,some 3⟩) = .error .missingGuard
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_guard_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (repaired) request)) (⟨31,none,some 3⟩) [oldAudit]).2 = [oldAudit,⟨(⟨31,none,some 3⟩ : Request).occurrence,.error .missingGuard⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_state_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (repaired) (⟨31,some true,none⟩) = .error .missingState
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_missing_state_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (repaired) request)) (⟨31,some true,none⟩) [oldAudit]).2 = [oldAudit,⟨(⟨31,some true,none⟩ : Request).occurrence,.error .missingState⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_denied_explicit : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in evaluate (.reject) (notTaken) = .error .denied
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem block_control_denied_audited : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in (execute (fun request => present .exact (evaluate (.reject) request)) (notTaken) [oldAudit]).2 = [oldAudit,⟨(notTaken : Request).occurrence,.error .denied⟩]
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in by rfl

theorem case_483_undelimited_dead_block_has_no_feasible_path : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in
  IncorrectBlockDelimitation (blockModel dead approved) () ∧ ¬ AlwaysIncorrectControlFlowImplementation (flowModel dead approved)
) :=
⟨CWE.BlockControlExamples.dead_still_483, CWE.BlockControlExamples.dead_no_670⟩

end VulnologyTests.Proofs.BlockControlExamples
