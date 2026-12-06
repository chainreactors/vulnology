import Vulnology.CWE.CWE431MissingHandler
import Vulnology.CWE.CWE430HandlerAssignment
import Vulnology.CWE.CWE691ControlFlowManagement

namespace CWE

/-- A binding matters to the execution claim when control can actually reach the
assigned handler in the same component and case. The execution policy is independent. -/
theorem wrong_assignment_reaches_unexpected_path
    {m : HandlerAssignment C E H} {f : ControlFlow.Model C Unit E L} {c e}
    (scope : f.inScope c) (specified : f.specified c () e)
    (entry : H → L)
    (reachable : ∀ h, m.available c e = some (some h) → f.performs c () e [entry h])
    (approved : ∀ h, f.conforms c () e [entry h] → m.permits c e h)
    (wrong : WrongHandlerAt m c e) : InsufficientControlFlowManagement f c := by
  obtain ⟨_, _, _, h, selected, forbidden⟩ := wrong
  exact ⟨scope, (), e, [entry h], specified, reachable h selected, fun ok => forbidden (approved h ok)⟩

theorem missing_handler_stops_unexpectedly
    {m : HandlerProvision C E H} {f : ControlFlow.Model C Unit E L} {c e}
    (scope : f.inScope c) (specified : f.specified c () e)
    (stops : KnownMissingHandlerAt m c e → f.performs c () e [])
    (mustContinue : ¬ f.conforms c () e []) (missing : MissingHandlerAt m c e) :
    InsufficientControlFlowManagement f c :=
  ⟨scope, (), e, [], specified, stops missing.2.2.2, mustContinue⟩

end CWE
