import Vulnology.Mod.ExceptionDispatch
import Vulnology.CWE.CWE705ControlFlowScoping

namespace CWE.ExceptionDispatch

def continuation (dispatch : ExceptionDispatch Call Exception)
    (observed : Call → Exception → Option (Option Location))
    (permitted : Call → Exception → Option Location → Prop) : ControlResume.Model Call Unit Exception Location where
  inScope := dispatch.inScope
  specified call _ trigger := ∃ exception, trigger = .detected exception ∧ dispatch.thrown call = some exception
  performs call _ trigger destination := ∃ exception, trigger = .detected exception ∧ observed call exception = some destination
  conforms call _ trigger destination := ∃ exception, trigger = .detected exception ∧ permitted call exception destination

theorem uncaught_implies_incorrectContinuation {dispatch : ExceptionDispatch Call Exception}
    {observed : Call → Exception → Option (Option Location)}
    {permitted : Call → Exception → Option Location → Prop} {call}
    (uncaught : UncaughtException dispatch call)
    (recorded : ∀ e, dispatch.thrown call = some e → ¬ dispatch.caught call e →
      ∃ destination, observed call e = some destination)
    (requiresCatch : ∀ e destination, dispatch.thrown call = some e →
      observed call e = some destination → permitted call e destination → dispatch.caught call e) :
    IncorrectControlFlowScoping (dispatch.continuation observed permitted) call := by
  obtain ⟨scope, exception, thrown, escaped⟩ := uncaught
  obtain ⟨destination, reached⟩ := recorded exception thrown escaped
  refine ⟨scope, (), .detected exception, destination, ⟨exception, rfl, thrown⟩,
    ⟨exception, rfl, reached⟩, ?_⟩
  rintro ⟨other, trigger, allowed⟩
  cases trigger
  exact escaped (requiresCatch exception destination thrown reached allowed)

end CWE.ExceptionDispatch
