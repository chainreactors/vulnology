import Vulnology.Mod.ExceptionalHandling
import Vulnology.Mod.ExceptionDispatch

/-! Interpret catch completion as a response only for the catch obligation.
This projection proves no property about what a caught exception's handler did.
Required catch policy and unusualness are supplied independently. -/
namespace CWE

def ExceptionDispatch.handling (m : ExceptionDispatch Call Exception)
    (unusual required : Call → Exception → Prop) : ExceptionalConditionHandling Call Exception Unit where
  inScope := m.inScope
  reached := fun call => ∃ exception, m.thrown call = some exception
  unusual := unusual
  holds := fun call exception => m.thrown call = some exception
  responded := fun call exception response =>
    (response = some () ∧ m.caught call exception) ∨ (response = none ∧ ¬ m.caught call exception)
  intended := fun call exception response => ¬ required call exception ∨ response = some ()

theorem uncaughtException_implies_requiredCatchHandlingFailure
    {m : ExceptionDispatch Call Exception} {unusual required : Call → Exception → Prop} {call}
    (h : UncaughtException m call)
    (rare : ∀ exception, m.thrown call = some exception → unusual call exception)
    (mustCatch : ∀ exception, m.thrown call = some exception → required call exception) :
    ImproperExceptionalConditionHandling (m.handling unusual required) call := by
  rcases h with ⟨scope, exception, thrown, uncaught⟩
  refine ⟨scope, ⟨exception, thrown⟩, exception, none, rare exception thrown, thrown,
    Or.inr ⟨rfl, uncaught⟩, ?_⟩
  rintro (optional | impossible)
  · exact optional (mustCatch exception thrown)
  · cases impossible

end CWE
