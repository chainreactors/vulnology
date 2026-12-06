import Vulnology.CWE.SignalExecution
import Vulnology.Theories.ExecutionHistory

namespace CWE

variable {Machine Event Handler Signal Invocation Context Resource Assumption Scope Effect : Type}

/-- An actual signal-induced observation or operation is incompatible with
the independent resource contract of that exact interrupted continuation.
Temporary inconsistency before delivery is permitted; harm is not required. -/
def SignalTimingRace
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (contract : SignalTimingContract execution Resource Assumption) (initial : Machine) : Prop :=
  ∃ events before delivery entered between active action after handler signal invocation interrupted resource assumption,
    TransitionSystem.Runs execution.step initial events before ∧
    execution.step before delivery entered ∧ execution.inScope handler ∧ execution.defined handler ∧
    execution.delivers before delivery entered handler signal invocation interrupted ∧
    TransitionSystem.Runs execution.step entered between active ∧
    execution.executing active handler invocation ∧ execution.suspended active invocation interrupted ∧
    contract.sensitiveWork active interrupted resource assumption ∧
    execution.step active action after ∧ contract.access active action after handler invocation resource ∧
    ¬ contract.permitted active action interrupted resource assumption

/-- The transfer really occurs. An allowed nonlocal transfer, or a continuation
without a return requirement, does not establish this branch. -/
def SignalReturnRace
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (contract : SignalReturnContract execution) (initial : Machine) : Prop :=
  ∃ events before delivery entered between active action after handler signal invocation interrupted destination,
    TransitionSystem.Runs execution.step initial events before ∧
    execution.step before delivery entered ∧ execution.inScope handler ∧ execution.defined handler ∧
    execution.delivers before delivery entered handler signal invocation interrupted ∧
    TransitionSystem.Runs execution.step entered between active ∧
    execution.executing active handler invocation ∧ execution.suspended active invocation interrupted ∧
    contract.required interrupted ∧ execution.step active action after ∧
    contract.transfers active action after handler invocation destination ∧ ¬ contract.allowed interrupted destination

/-- Both counted occurrences are located in one state-bearing valid history.
Entry is the delivery itself. A body effect must follow its own delivery and
belong to that invocation; two invocation intervals may nest or interleave. -/
inductive SignalCountedOccurrence
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (contract : SignalCardinalityContract execution Scope Effect)
    (handler : Handler) (signal : Signal) (invocation : Invocation) (interrupted : Context)
    (scope : Scope) (history : List (TransitionSystem.History.Move Machine Event)) :
    SignalCardinalitySubject Effect → Prop where
  | entry {earlier later before delivery after}
      (located : history = earlier ++ [⟨before, delivery, after⟩] ++ later)
      (arrived : execution.delivers before delivery after handler signal invocation interrupted)
      (sameScope : contract.invocationScope before delivery after handler invocation scope) :
      SignalCountedOccurrence execution contract handler signal invocation interrupted scope history .handlerEntry
  | effect {earlier between later before delivery entered active action after operation}
      (located : history = earlier ++ [⟨before, delivery, entered⟩] ++ between ++ [⟨active, action, after⟩] ++ later)
      (arrived : execution.delivers before delivery entered handler signal invocation interrupted)
      (executing : execution.executing active handler invocation)
      (performed : contract.performs active action after handler invocation scope operation) :
      SignalCountedOccurrence execution contract handler signal invocation interrupted scope history (.effect operation)

/-- Signals may be equal, invocations may be sequential, and effect intervals
may nest. Valid establishes one feasible path containing both actual deliveries
and counted subjects; sorted external timestamps cannot replace it. -/
def SignalCardinalityRace
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (contract : SignalCardinalityContract execution Scope Effect) (initial : Machine) : Prop :=
  ∃ history final handler firstSignal secondSignal firstInvocation secondInvocation
      firstInterrupted secondInterrupted scope subject,
    TransitionSystem.History.Valid execution.step initial history final ∧
    execution.inScope handler ∧ execution.defined handler ∧
    contract.requiresAtMostOnce handler scope subject ∧ firstInvocation ≠ secondInvocation ∧
    SignalCountedOccurrence execution contract handler firstSignal firstInvocation firstInterrupted scope history subject ∧
    SignalCountedOccurrence execution contract handler secondSignal secondInvocation secondInterrupted scope history subject

/-- CWE-364 includes timing, required-return and intended-once violations.
The extended definition explicitly admits the last branch without concurrency.
Static CWE-479/828/831 facts are not alternatives in this definition. -/
def SignalHandlerRace
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (timing : SignalTimingContract execution Resource Assumption)
    (control : SignalReturnContract execution)
    (cardinality : SignalCardinalityContract execution Scope Effect) (initial : Machine) : Prop :=
  SignalTimingRace execution timing initial ∨ SignalReturnRace execution control initial ∨
    SignalCardinalityRace execution cardinality initial

theorem all_signal_contracts_preserved_excludes_race
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {timing : SignalTimingContract execution Resource Assumption}
    {control : SignalReturnContract execution}
    {cardinality : SignalCardinalityContract execution Scope Effect} {initial : Machine}
    (interactions : ¬ SignalTimingRace execution timing initial)
    (returns : ¬ SignalReturnRace execution control initial)
    (counts : ¬ SignalCardinalityRace execution cardinality initial) :
    ¬ SignalHandlerRace execution timing control cardinality initial := by
  rintro (violation | violation | violation)
  · exact interactions violation
  · exact returns violation
  · exact counts violation

theorem no_signal_deliveries_excludes_race
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {timing : SignalTimingContract execution Resource Assumption}
    {control : SignalReturnContract execution}
    {cardinality : SignalCardinalityContract execution Scope Effect} {initial : Machine}
    (absent : ∀ before event after handler signal invocation interrupted,
      ¬ execution.delivers before event after handler signal invocation interrupted) :
    ¬ SignalHandlerRace execution timing control cardinality initial := by
  apply all_signal_contracts_preserved_excludes_race
  · rintro ⟨_, before, event, after, _, _, _, _, handler, signal, invocation, interrupted,
      _, _, _, _, _, _, arrived, _⟩
    exact absent before event after handler signal invocation interrupted arrived
  · rintro ⟨_, before, event, after, _, _, _, _, handler, signal, invocation, interrupted,
      _, _, _, _, _, arrived, _⟩
    exact absent before event after handler signal invocation interrupted arrived
  · rintro ⟨_, _, handler, signal, _, invocation, _, interrupted, _, _, _, _, _, _, _, _, counted, _⟩
    cases counted with
    | entry _ arrived _ => exact absent _ _ _ handler signal invocation interrupted arrived
    | effect _ arrived _ _ => exact absent _ _ _ handler signal invocation interrupted arrived

theorem no_return_requirement_excludes_returnRace
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {contract : SignalReturnContract execution} {initial : Machine}
    (optional : ∀ context, ¬ contract.required context) : ¬ SignalReturnRace execution contract initial := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, interrupted, _, _, _, _, _, _, _, _, _, required, _⟩
  exact optional interrupted required

theorem no_cardinality_requirement_excludes_cardinalityRace
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {contract : SignalCardinalityContract execution Scope Effect} {initial : Machine}
    (unlimited : ∀ handler scope subject, ¬ contract.requiresAtMostOnce handler scope subject) :
    ¬ SignalCardinalityRace execution contract initial := by
  rintro ⟨_, _, handler, _, _, _, _, _, _, scope, subject, _, _, _, limited, _⟩
  exact unlimited handler scope subject limited

end CWE
