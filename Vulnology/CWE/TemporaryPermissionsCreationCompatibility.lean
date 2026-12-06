import Vulnology.Mod.TemporaryPermissionsAdmission

/-! Validation-only frozen creation equation, copied from7de8ee866.
No production creation/preparation/commit implementation is duplicated. -/
namespace CWE.TemporaryFileExecution.CreationCompatibility

open TemporaryPermissions

private def frozenCreate (input : Creation) : Action Unit := do
  let state ← get
  let creator ← liftExcept (CheckedInput.require Failure.unknownCreator state.creator)
  let parent ← atPath input.directory
  if parent.node.body != .directory then throw (.scoped (.file .notDirectory))
  let scheme ← liftExcept (CheckedInput.require (Failure.unknownCreationScheme input.id) input.scheme)
  let mode ← liftExcept ((creationMode scheme input.requested input.apiDefault input.umask).mapError
    (Failure.creationMode input.id))
  let group ← liftExcept (CheckedInput.require (Failure.unknownCreationGroup input.id) input.group)
  let _ ← checkedScope (TemporaryPermissionsRuntime.searchAncestors state.environment creator parent)
  let search ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
    state.environment creator parent .searchOrExecute)
  checkedScope (TemporaryPermissionsRuntime.requireGrant search)
  let write ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
    state.environment creator parent .write)
  checkedScope (TemporaryPermissionsRuntime.requireGrant write)
  if state.environment.controls.any (fun entry => entry.1 == input.id) then
    throw (.preexistingControl input.id)
  let next ← stored (FileStoreOperations.createFile state.environment.routes
    [(parent.path, write.granted)] state.files.store input.directory input.name input.id (.data input.values))
  let control : TemporaryPermissionsRuntime.NodeControl :=
    ⟨some scheme, some mode.effective, some creator, some group⟩
  modify fun current => {current with
    files := {current.files with store := next}
    environment := {current.environment with
      controls := current.environment.controls ++ [(input.id, control)]}
    version := current.version + 1}
  let file ← atPath (parent.path ++ [input.name])
  let actualDirectory ← atPath parent.path
  if file.node.id != input.id || file.node.parent != some actualDirectory.node.id then
    throw .inconsistentCreation
  let _ ← emit (.created creator group file actualDirectory mode)
  probeDiscovery actualDirectory
  probeRead file


theorem observed_creation_is_the_exact_frozen_action_for_every_input
    (input : Creation) : createTemporary input = frozenCreate input := by
  rfl


private def frozenCommand : Command → Action Unit
  | .create input => frozenCreate input
  | .open path number intent => openResource path number intent
  | .read number => readHandle number
  | .list number => listHandle number

theorem observed_command_is_the_exact_frozen_command_for_every_constructor
    (next : Command) : command next = frozenCommand next := by
  cases next <;> simp only [command, frozenCommand,
    observed_creation_is_the_exact_frozen_action_for_every_input]

theorem observed_full_result_is_exactly_frozen_including_creation_for_every_request
    (request : Request) : evaluate request = evaluateUsing frozenCommand request := by
  have same : command = frozenCommand :=
    funext observed_command_is_the_exact_frozen_command_for_every_constructor
  change evaluateUsing command request = _
  rw [same]

end CWE.TemporaryFileExecution.CreationCompatibility
