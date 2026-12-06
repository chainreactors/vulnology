import Vulnology.CWE.SignalHandlerCode

/-! CWE-828 includes non-call code sequences. Pure/local functionality that
is safe when interrupted is not classified merely because interruption is
possible. Call-specific evidence is one explicit source of asynchronous unsafety. -/
namespace CWE

abbrev SignalHandlerAsyncUnsafe
    (m : SignalHandlerCode Handler Signal Sequence Function) (handler : Handler) : Prop :=
  m.inScope handler ∧ m.defined handler ∧
    ∃ sequence, m.contains handler sequence ∧ m.AsyncUnsafeAt handler sequence

theorem all_handler_code_async_safe_excludes_async_unsafe
    {m : SignalHandlerCode Handler Signal Sequence Function} {handler}
    (safe : ∀ sequence, m.contains handler sequence → ¬ m.AsyncUnsafeAt handler sequence) :
    ¬ SignalHandlerAsyncUnsafe m handler := by
  rintro ⟨_,_,sequence,body,unsafety⟩
  exact safe sequence body unsafety

end CWE
