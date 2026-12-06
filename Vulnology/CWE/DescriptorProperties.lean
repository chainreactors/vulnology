import Vulnology.CWE.DescriptorInterpretation

namespace CWE.DescriptorRuntime

theorem read_mode_does_not_grant_write : Mode.read.allows .write = false := rfl
theorem write_mode_does_not_grant_read : Mode.write.allows .read = false := rfl

theorem fail_retains_first_error {machine : Machine} {reason : Failure}
    (failed : machine.failure = some reason) (index : Nat) (later : Failure) :
    fail machine index later = machine := by simp [fail,failed]

theorem failed_machine_does_not_run_suffix
    (processContext : ProcessInformationRuntime.ProcessContext) (context : Context)
    {machine : Machine} {reason : Failure} (failed : machine.failure = some reason)
    (commands : List (Input × Nat)) : runIndexed processContext context commands machine = machine := by
  cases commands with
  | nil => rfl
  | cons command rest => cases command; simp [runIndexed,failed]

theorem execute_preserves_private_evaluation (request : Request) (history : List Audit) :
    (execute request history).1 = evaluate request := rfl

theorem execute_appends_complete_redacted_history (request : Request) (history : List Audit) :
    (execute request history).2 = history ++ [⟨request.occurrence,summarize (evaluate request)⟩] := rfl

theorem capture_is_canonical (request : Request) (history : List Audit) :
    (capture request history).result = execute request history := rfl

theorem actualRun_cannot_replace_the_evaluation (execution : ActualRun) :
    execution.result.1 = evaluate execution.request := by
  rw [← execution.actual]
  rfl

theorem inherited_projection_binds_original_handle_and_resource
    {run : AdmittedRun} {occurrence parent child descriptor resource}
    (inherited : (descriptorModel run).retainedAndInherited occurrence parent child descriptor resource) :
    ∃ exposure ∈ run.machine.exposures,
      exposure.invocation.actual.occurrence = occurrence ∧
      exposure.invocation.parent = parent ∧ exposure.slot.owner = child ∧
      exposure.opening.handle = descriptor ∧ exposure.resource = resource := by
  obtain ⟨exposure,⟨present,actual⟩,sameParent,sameChild,sameHandle,sameResource⟩ := inherited
  exact ⟨exposure,present,actual,sameParent,sameChild,sameHandle,sameResource⟩

/-- Resource availability has no operation argument or completed-I/O test. -/
theorem available_projection_is_actual_receipt
    {run : AdmittedRun} {occurrence actor resource}
    (available : (privateModel run).available occurrence actor resource) :
    ∃ exposure ∈ run.machine.exposures,
      exposure.invocation.actual.occurrence = occurrence ∧
      exposure.slot.owner = actor ∧ exposure.resource = resource := by
  obtain ⟨exposure,⟨present,actual⟩,sameActor,sameResource⟩ := available
  exact ⟨exposure,present,actual,sameActor,sameResource⟩

theorem admitted_projection_was_fully_checked (run : AdmittedRun) :
    checkedAuthority run.machine = .ok run.authority := run.checked

theorem rejected_projection_retains_canonical_execution (execution : ActualRun) (reason : Failure) :
    (rejectAdmission execution reason).execution = execution := rfl

theorem rejected_projection_appends_redacted_diagnostic (execution : ActualRun) (reason : Failure) :
    (rejectAdmission execution reason).history = execution.result.2 ++ [⟨execution.request.occurrence,
      {(summarize execution.result.1) with
        trace := (summarize execution.result.1).trace ++ [.failed reason]
        error := some reason}⟩] := rfl

end CWE.DescriptorRuntime
