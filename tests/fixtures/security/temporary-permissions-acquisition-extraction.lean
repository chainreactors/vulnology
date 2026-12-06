/-! Complete Action equality against the original committed function. The old
body is preserved only as an independent extraction boundary fixture. -/
namespace CWE.TemporaryFileExecution.AcquisitionExtractionBoundary

open TemporaryPermissions

private def originalObserveAcquisition (file : Resource) (creation acquisition : Nat) : Action Unit := do
  let state ← get
  let observer ← liftExcept (CheckedInput.require Failure.unknownObserver state.observer)
  for action in [ModeAction.read, ModeAction.write] do
    let permission ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
      state.environment observer file action)
    if permission.granted then
      let intended ← checkedScope (TemporaryPermissionsRuntime.intendedFileAction
        state.environment observer file action)
      let _ ← emit (.configured ⟨file, creation, acquisition, permission, intended⟩)

theorem extraction_preserves_the_original_complete_action
    (file : Resource) (creation acquisition : Nat) :
    observeAcquisition file creation acquisition =
      originalObserveAcquisition file creation acquisition := by
  unfold observeAcquisition originalObserveAcquisition
  apply congrArg (fun continuation : State → Action Unit =>
    (get : Action State) >>= continuation)
  funext state
  apply congrArg (fun continuation : Nat → Action Unit =>
    (liftExcept (CheckedInput.require Failure.unknownObserver state.observer) : Action Nat) >>=
      continuation)
  funext observer
  apply congrArg (fun loop : Action PUnit => loop >>= fun _ => pure PUnit.unit)
  apply congrArg (fun body : ModeAction → PUnit → Action (ForInStep PUnit) =>
    forIn [ModeAction.read, ModeAction.write] PUnit.unit body)
  funext action accumulator
  simp only [observeAcquisitionAction, bind_assoc]
  apply congrArg (fun continuation : TemporaryPermissionsRuntime.PermissionObservation →
      Action (ForInStep PUnit) =>
    checkedScope (TemporaryPermissionsRuntime.configuredPermission
      state.environment observer file action) >>= continuation)
  funext permission
  cases granted : permission.granted <;>
    simp only [granted, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]

end CWE.TemporaryFileExecution.AcquisitionExtractionBoundary
