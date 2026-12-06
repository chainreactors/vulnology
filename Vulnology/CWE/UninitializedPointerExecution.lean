import Vulnology.CWE.InitializationUseCWE824
import Vulnology.CWE.InitializationExecution

namespace CWE.InitializationProtocol

/-- Pointer classification is independently bound to the very storage read by
this canonical execution, not to a different pointer or its pointee. -/
theorem UseContext.uninitializedPointer_of_knownState
    (context : UseContext program environment) (isPointer : Target → Prop)
    (pointer : isPointer context.target) {object resource settings}
    (resolved : resolveTarget environment context.state context.target = .ok (object, resource, settings))
    (missing : initializationState environment context.state context.target = .ok .uninitialized) :
    AccessOfUninitializedPointer context.model isPointer context.execution := by
  apply uninitializedResourceUse_with_pointer_identity (context.uninitializedResource_of_knownState resolved missing)
  rintro target moment ⟨_, rfl, _⟩
  exact pointer

theorem checked_context_excludes_uninitializedPointerUse
    (context : UseContext program environment) (checked : program.reading = .checked)
    (isPointer : Target → Prop) (use : Use) :
    ¬ AccessOfUninitializedPointer context.model isPointer use :=
  fun actual => checked_context_excludes_uninitializedResourceUse context checked use
    (uninitializedPointerUse_is_same_uninitializedResourceUse actual)

end CWE.InitializationProtocol
