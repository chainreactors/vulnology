import Vulnology.CWE.CWE479SignalNonReentrantCall
import Vulnology.CWE.CWE828SignalAsyncUnsafe

/-! Semantic code inclusion, independent of catalogue parent edges. -/
namespace CWE

theorem non_reentrant_handler_call_implies_async_unsafe
    {m : SignalHandlerCode Handler Signal Sequence Function} {handler}
    (call : SignalHandlerNonReentrantCall m handler) : SignalHandlerAsyncUnsafe m handler := by
  rcases call with ⟨scope,defined,sequence,function,body,invoked,nonReentrant⟩
  exact ⟨scope,defined,sequence,body,Or.inl (Or.inr (Or.inr ⟨function,invoked,nonReentrant⟩))⟩

end CWE
