import Vulnology.CWE.EnterpriseExit
import Vulnology.CWE.CWE705ControlFlowScoping

namespace CWE.EnterpriseInvocation

/-- The host correlates an invocation with the stopped task and separately
specifies whether that task must resume. The site is the subject of the flow. -/
theorem stopped_at_required_continuation {call : EnterpriseInvocation S T} {systemExit : T}
    {flow : ControlResume.Model Run S Condition L} {run : Run} {trigger : ControlResume.Trigger Condition}
    (use : J2EEUseOfSystemExit call systemExit) (scope : flow.inScope run)
    (specified : flow.specified run call.site trigger)
    (stopped : call.target = systemExit → flow.performs run call.site trigger none)
    (mustResume : ¬ flow.conforms run call.site trigger none) :
    IncorrectControlFlowScoping flow run :=
  ⟨scope, call.site, trigger, none, specified, stopped use.2, mustResume⟩

theorem permitted_stop (site : S) (systemExit : T) :
    J2EEUseOfSystemExit ⟨site, systemExit, true⟩ systemExit ∧
      ¬ IncorrectControlFlowScoping (ControlResume.Observation.model
        (⟨site, .completed, none, fun _ => True⟩ : ControlResume.Observation S Unit Unit)) () := by
  exact ⟨⟨rfl, rfl⟩, fun h => (ControlResume.Observation.incorrect_iff _).mp h trivial⟩

end CWE.EnterpriseInvocation
