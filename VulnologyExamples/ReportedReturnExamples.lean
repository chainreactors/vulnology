import VulnologyExamples.StatusReportingExamples
import Vulnology.Mod.ReturnValueCheck

/-! Checking the reported code correctly cannot repair an untruthful producer.
Conversely, a truthful producer does not certify the consumer's return check. -/
namespace CWE.ReportedReturnExamples

open StatusExamples

abbrev returns (report : Result → Status) : ReturnValueCheck Result Status where
  inScope := fun _ => True
  returned := fun result => some (report result)
  requiresCheck := fun _ _ => True
  exceptional := fun _ status => status ≠ .ok
  check := fun _ status => some (decide (status ≠ .ok))

theorem report_check_correct (report result status) :
    Decision.Correct ((returns report).exceptional result status) ((returns report).check result status) :=
  Decision.correct_decide _

theorem producer_wrong_with_correct_return_check :
    WrongStatusCode (reporting (execute (fun _ => .ok))) .failed ∧
      ¬ UncheckedReturnValue (returns (fun _ => .ok)) .failed ∧
        ¬ IncorrectReturnValueCheck (returns (fun _ => .ok)) .failed :=
  ⟨false_success_changes_action,
    correctReturnChecks_exclude_defects (fun status _ _ => report_check_correct _ _ status)⟩

abbrev ignoringFailure : ReturnValueCheck Result Status :=
  { returns repaired with check := fun _ _ => some false }

theorem producer_correct_with_incorrect_return_check :
    ¬ WrongStatusCode (reporting (execute repaired)) .failed ∧
      IncorrectReturnValueCheck ignoringFailure .failed :=
  ⟨repaired_excludes_wrong_status _, ⟨trivial, .failure, rfl, trivial, by decide, rfl⟩⟩

end CWE.ReportedReturnExamples
