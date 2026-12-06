import Vulnology.CWE.EnterpriseExitContinuation

namespace VulnologyTests.Proofs.EnterpriseExitContinuation

theorem case_382_stopped_task : (
open CWE in ∀ {S T Run Condition L : Type} {call : EnterpriseInvocation S T} {systemExit : T} {flow : ControlResume.Model Run S Condition L} {run : Run} {trigger : ControlResume.Trigger Condition}, J2EEUseOfSystemExit call systemExit → flow.inScope run → flow.specified run call.site trigger → (call.target = systemExit → flow.performs run call.site trigger none) → ¬ flow.conforms run call.site trigger none → IncorrectControlFlowScoping flow run
) :=
@CWE.EnterpriseInvocation.stopped_at_required_continuation

theorem case_382_permitted_stop : (
open CWE in ∀ {S T : Type} (site : S) (systemExit : T), J2EEUseOfSystemExit ⟨site, systemExit, true⟩ systemExit ∧ ¬ IncorrectControlFlowScoping (ControlResume.Observation.model (⟨site, .completed, none, fun _ => True⟩ : ControlResume.Observation S Unit Unit)) ()
) :=
@CWE.EnterpriseInvocation.permitted_stop

end VulnologyTests.Proofs.EnterpriseExitContinuation
