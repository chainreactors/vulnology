import Vulnology.CWE.CWE831MultipleSignalHandler
import Vulnology.CWE.SignalRaceCWE364

namespace CWE

variable {Machine Event Handler Signal Invocation Context Sequence Function : Type}
variable {Resource Assumption Scope Effect : Type}

/-- The two registrations can yield distinct actual entries of the same handler,
in one reachable history and one contract scope. The entry limit is independent. -/
def JointSignalEntries
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (contract : SignalCardinalityContract execution Scope Effect) (initial : Machine)
    (handler : Handler) (scope : Scope) (first second : Signal) : Prop :=
  ∃ history final i j interrupted₁ interrupted₂,
    TransitionSystem.History.Valid execution.step initial history final ∧ i ≠ j ∧
    SignalCountedOccurrence execution contract handler first i interrupted₁ scope history .handlerEntry ∧
    SignalCountedOccurrence execution contract handler second j interrupted₂ scope history .handlerEntry

theorem JointSignalEntries.symm
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {counts : SignalCardinalityContract execution Scope Effect} {initial handler scope a b}
    (entries : JointSignalEntries execution counts initial handler scope a b) :
    JointSignalEntries execution counts initial handler scope b a := by
  rcases entries with ⟨history, final, i, j, c, d, valid, ne, first, second⟩
  exact ⟨history, final, j, i, d, c, valid, Ne.symm ne, second, first⟩

theorem multiple_signals_with_joint_limited_entries_implies_race
    (code : SignalHandlerCode Handler Signal Sequence Function)
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (timing : SignalTimingContract execution Resource Assumption)
    (control : SignalReturnContract execution)
    (counts : SignalCardinalityContract execution Scope Effect) (initial : Machine)
    (handler : Handler) (scope : Scope)
    (inScope : code.inScope handler → execution.inScope handler)
    (defined : code.defined handler → execution.defined handler)
    (joint : ∀ a b, a ≠ b → code.associated handler a → code.associated handler b →
      JointSignalEntries execution counts initial handler scope a b)
    (limited : counts.requiresAtMostOnce handler scope .handlerEntry)
    (child : MultipleSignalsSameHandler code handler) :
    SignalHandlerRace execution timing control counts initial := by
  rcases child with ⟨hs, hd, a, b, ne, ha, hb⟩
  rcases joint a b ne ha hb with ⟨history, final, i, j, c, d, valid, distinct, first, second⟩
  exact Or.inr (Or.inr ⟨history, final, handler, a, b, i, j, c, d, scope, .handlerEntry,
    valid, inScope hs, defined hd, limited, distinct, first, second⟩)

end CWE
