import Vulnology.CWE.SignalHandlerCode

/-! CWE-479 is a property of a defined handler's code. An actual invocation,
second overlapping call, attacker and corruption are not definition premises. -/
namespace CWE

abbrev SignalHandlerNonReentrantCall
    (m : SignalHandlerCode Handler Signal Sequence Function) (handler : Handler) : Prop :=
  m.inScope handler ∧ m.defined handler ∧
    ∃ sequence function, m.contains handler sequence ∧ m.calls sequence function ∧
      m.nonReentrantFunction function

theorem no_handler_calls_excludes_non_reentrant_handler_call
    {m : SignalHandlerCode Handler Signal Sequence Function} {handler}
    (none : ∀ sequence function, m.contains handler sequence → ¬ m.calls sequence function) :
    ¬ SignalHandlerNonReentrantCall m handler := by
  rintro ⟨_,_,sequence,function,body,call,_⟩
  exact none sequence function body call

end CWE
