import Vulnology.CWE.UninitializedPointerExecution

namespace VulnologyTests.Proofs.UninitializedPointerExecution

theorem uninitialized_pointer_all_canonical_checked_uses : (
open CWE CWE.InitializationProtocol in ∀ (program : Program) (environment : Environment) (context : UseContext program environment), program.reading = .checked → ∀ (isPointer : Target → Prop) (use : Use), ¬ AccessOfUninitializedPointer context.model isPointer use
) :=
by intro program environment context checked isPointer use; exact CWE.InitializationProtocol.checked_context_excludes_uninitializedPointerUse context checked isPointer use

end VulnologyTests.Proofs.UninitializedPointerExecution
