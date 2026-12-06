import Vulnology.CWE.HandlerControlPath

namespace VulnologyTests.Proofs.HandlerControlPath

theorem case_430_reachable_handler_entry : (
open CWE in ∀ {C E H L : Type} {m : HandlerAssignment C E H} {f : ControlFlow.Model C Unit E L} {c e}, f.inScope c → f.specified c () e → ∀ entry : H → L, (∀ h, m.available c e = some (some h) → f.performs c () e [entry h]) → (∀ h, f.conforms c () e [entry h] → m.permits c e h) → WrongHandlerAt m c e → InsufficientControlFlowManagement f c
) :=
@CWE.wrong_assignment_reaches_unexpected_path

theorem case_431_stop_forbidden : (
open CWE in ∀ {C E H L : Type} {m : HandlerProvision C E H} {f : ControlFlow.Model C Unit E L} {c e}, f.inScope c → f.specified c () e → (KnownMissingHandlerAt m c e → f.performs c () e []) → (¬ f.conforms c () e []) → MissingHandlerAt m c e → InsufficientControlFlowManagement f c
) :=
@CWE.missing_handler_stops_unexpectedly

end VulnologyTests.Proofs.HandlerControlPath
