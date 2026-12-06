import Vulnology.CWE.ExceptionDispatch

/-! CWE-248, Base. A function has thrown an exception that is not caught within
the approved propagation boundary. Catching and ignoring it is a different
weakness. No thrown exception provides no instance of this predicate. -/
namespace CWE

abbrev UncaughtException (m : ExceptionDispatch Call Exception) (call : Call) : Prop :=
  m.inScope call ∧ ∃ exception, m.thrown call = some exception ∧ ¬ m.caught call exception

theorem caughtExceptions_exclude_uncaughtException
    {m : ExceptionDispatch Call Exception} {call}
    (caught : ∀ exception, m.thrown call = some exception → m.caught call exception) :
    ¬ UncaughtException m call := by
  rintro ⟨_, exception, thrown, uncaught⟩
  exact uncaught (caught exception thrown)

end CWE
