import Vulnology.CWE.SignalExecution
import Vulnology.CWE.SensitiveSignalHandler

namespace CWE

variable {Machine Event Handler Signal Invocation Context Resource Scope : Type}

/-- CWE-432: another actual handler invocation is possible during the original
handler's sensitive interval on shared state requiring prevention. The two
invocations differ; handler functions and signal identities may coincide. -/
def DangerousSignalHandlerNotDisabled
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (contract : SignalHandlerExclusion execution Resource Scope) (initial : Machine) : Prop :=
  ∃ events before originalDelivery started between active incomingDelivery after
      original incoming originalSignal incomingSignal originalInvocation incomingInvocation
      originalInterrupted incomingInterrupted resource scope,
    TransitionSystem.Runs execution.step initial events before ∧
    execution.step before originalDelivery started ∧
    execution.inScope original ∧ execution.defined original ∧
    execution.delivers before originalDelivery started original originalSignal originalInvocation originalInterrupted ∧
    TransitionSystem.Runs execution.step started between active ∧
    contract.running active original originalInvocation ∧ contract.inScope resource scope ∧
    contract.sharedState original incoming resource scope ∧
    contract.requiresPrevention active original originalInvocation incoming resource scope ∧
    execution.inScope incoming ∧ execution.defined incoming ∧ originalInvocation ≠ incomingInvocation ∧
    execution.step active incomingDelivery after ∧
    execution.delivers active incomingDelivery after incoming incomingSignal incomingInvocation incomingInterrupted ∧
    contract.entryWhileSensitive active incomingDelivery after original originalInvocation incoming incomingInvocation resource scope

/-- A reachable-state protection invariant excludes all candidate entry windows.
It cannot be replaced by observing one masked or otherwise quiet execution. -/
def SignalHandlerExclusion.ProtectedAt
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    (contract : SignalHandlerExclusion execution Resource Scope) (state : Machine) : Prop :=
  ∀ original originalInvocation incoming resource scope,
    contract.running state original originalInvocation → contract.inScope resource scope →
    contract.sharedState original incoming resource scope →
    contract.requiresPrevention state original originalInvocation incoming resource scope →
    ∀ event after incomingSignal incomingInvocation incomingInterrupted,
      execution.step state event after →
      execution.delivers state event after incoming incomingSignal incomingInvocation incomingInterrupted →
      originalInvocation ≠ incomingInvocation →
      ¬ contract.entryWhileSensitive state event after original originalInvocation incoming incomingInvocation resource scope

theorem protection_invariant_excludes_dangerousSignalHandler
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {contract : SignalHandlerExclusion execution Resource Scope} {initial : Machine}
    (start : contract.ProtectedAt initial)
    (preserves : ∀ before event after, execution.step before event after →
      contract.ProtectedAt before → contract.ProtectedAt after) :
    ¬ DangerousSignalHandlerNotDisabled execution contract initial := by
  rintro ⟨events, before, originalDelivery, started, between, active, incomingDelivery, after,
    original, incoming, originalSignal, incomingSignal, originalInvocation, incomingInvocation,
    originalInterrupted, incomingInterrupted, resource, scope,
    run, entered, _, _, _, later, running, inScope, shared, required, _, _, different, moved, arrived, window⟩
  have beforeSafe := TransitionSystem.invariant preserves start run
  have startedSafe := preserves before originalDelivery started entered beforeSafe
  have activeSafe := TransitionSystem.invariant preserves startedSafe later
  exact activeSafe original originalInvocation incoming resource scope running inScope shared required
    incomingDelivery after incomingSignal incomingInvocation incomingInterrupted moved arrived different window

theorem absent_prevention_obligations_excludes_dangerousSignalHandler
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {contract : SignalHandlerExclusion execution Resource Scope} {initial : Machine}
    (absent : ∀ state original invocation incoming resource scope,
      ¬ contract.requiresPrevention state original invocation incoming resource scope) :
    ¬ DangerousSignalHandlerNotDisabled execution contract initial := by
  rintro ⟨_, _, _, _, _, active, _, _, original, incoming, _, _, invocation, _, _, _, resource, scope,
    _, _, _, _, _, _, _, _, _, required, _⟩
  exact absent active original invocation incoming resource scope required

end CWE
