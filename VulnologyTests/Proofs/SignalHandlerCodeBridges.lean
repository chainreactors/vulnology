import Vulnology.CWE.SignalHandlerCodeBridges

namespace VulnologyTests.Proofs.SignalHandlerCodeBridges

theorem case_479_nonreentrant_call_implies_828 : (
open CWE in ∀ {H S Q F : Type} {m : SignalHandlerCode H S Q F} {h : H}, SignalHandlerNonReentrantCall m h → SignalHandlerAsyncUnsafe m h
) :=
@CWE.non_reentrant_handler_call_implies_async_unsafe

end VulnologyTests.Proofs.SignalHandlerCodeBridges
