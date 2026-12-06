namespace CWE

inductive ThreadEntry where | run | start | other
  deriving DecidableEq

/-- One resolved product invocation. Delegation from a runtime's start
implementation to the worker's run body is a separate call occurrence. -/
structure ThreadDispatch (Call Receiver : Type) where
  receiver : Call → Receiver
  thread : Receiver → Prop
  needsStart : Call → Receiver → Prop
  called : Call → ThreadEntry

def CallsThreadRunInsteadOfStart (m : ThreadDispatch C R) (call : C) : Prop :=
  m.thread (m.receiver call) ∧ m.needsStart call (m.receiver call) ∧ m.called call = .run

namespace ThreadDispatch

def observed (thread needsStart : Prop) (method : ThreadEntry) : ThreadDispatch Unit Unit where
  receiver _ := ()
  thread _ := thread
  needsStart _ _ := needsStart
  called _ := method

theorem observed_iff (t n : Prop) (method : ThreadEntry) :
    CallsThreadRunInsteadOfStart (observed t n method) () ↔ t ∧ n ∧ method = .run := Iff.rfl

theorem start_excludes {m : ThreadDispatch C R} {call : C} (started : m.called call = .start) :
    ¬ CallsThreadRunInsteadOfStart m call := fun h => ThreadEntry.noConfusion (started.symm.trans h.2.2)

end ThreadDispatch
end CWE
