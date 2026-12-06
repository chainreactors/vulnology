import Vulnology.CWE.PermissionAssignment
import Vulnology.CWE.TemporaryFileExposure
import Vulnology.CWE.TemporaryPermissionsModel

namespace CWE.TemporaryPermissions

theorem intended_file_grants_exclude_insecure_temporary_permissions
    {model : TemporaryFilePermissions Event Actor Resource Action} {event : Event}
    (correct : ∀ actor action,
      model.assignment.actual event actor (model.assignment.target event) action →
      model.assignment.intended event actor (model.assignment.target event) action) :
    ¬ InsecureTemporaryFilePermissions model event := by
  rintro ⟨actor, action, _, _, _, _, _, grant, unintended⟩
  exact unintended (correct actor action grant)

theorem temporary_file_weakness_requires_actual_acquisition
    {model : TemporaryFilePermissions Event Actor Resource Action} {event : Event}
    (weakness : InsecureTemporaryFilePermissions model event) :
    model.acquired event (model.assignment.target event) := by
  rcases weakness with ⟨_, _, _, _, _, acquired, _⟩
  exact acquired

theorem effective_file_weakness_retains_the_same_configured_grant
    {model : TemporaryFilePermissions Event Actor Resource Action}
    {effectiveAccess : Event → Actor → Resource → Action → Prop} {event : Event}
    (weakness : EffectivelyAccessibleTemporaryFilePermissions model effectiveAccess event) :
    InsecureTemporaryFilePermissions model event := by
  rcases weakness with ⟨actor, action, grant, _⟩
  exact ⟨actor, action, grant⟩

theorem blocked_effective_access_excludes_only_the_effective_refinement
    {model : TemporaryFilePermissions Event Actor Resource Action}
    {effectiveAccess : Event → Actor → Resource → Action → Prop} {event : Event}
    (blocked : ∀ actor action,
      ¬ effectiveAccess event actor (model.assignment.target event) action) :
    ¬ EffectivelyAccessibleTemporaryFilePermissions model effectiveAccess event := by
  rintro ⟨actor, action, _, access⟩
  exact blocked actor action access

theorem directory_weakness_retains_the_actual_created_file_and_parent
    {model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction} {event : Event}
    (weakness : InsecureTemporaryDirectoryPermissions model event) :
    model.temporaryFile event (model.file event) ∧
      model.createdIn event (model.file event) (model.control.target event) := by
  rcases weakness with ⟨_, _, _, _, _, temporary, created, _⟩
  exact ⟨temporary, created⟩

theorem no_creation_excludes_directory_temporary_file_weakness
    {model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction} {event : Event}
    (notCreated : ¬ model.createdIn event (model.file event) (model.control.target event)) :
    ¬ InsecureTemporaryDirectoryPermissions model event := by
  intro weakness
  exact notCreated (directory_weakness_retains_the_actual_created_file_and_parent weakness).2

theorem no_matching_directory_enablement_excludes_directory_weakness
    {model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction} {event : Event}
    (notEnabled : ∀ actor action exposure,
      ¬ model.directoryEnables event actor (model.control.target event) (model.file event) action exposure) :
    ¬ InsecureTemporaryDirectoryPermissions model event := by
  rintro ⟨actor, action, exposure, _, _, _, _, _, enabled, _⟩
  exact notEnabled actor action exposure enabled

theorem unknown_exposure_intent_is_not_denial_evidence
    {model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction} {event : Event}
    (unknown : ∀ actor exposure,
      model.exposureIntent event actor (model.file event) exposure = none) :
    ¬ InsecureTemporaryDirectoryPermissions model event := by
  rintro ⟨actor, _, exposure, _, _, _, _, _, _, denied⟩
  rw [unknown actor exposure] at denied
  contradiction

theorem intended_exposures_exclude_directory_weakness
    {model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction} {event : Event}
    (intended : ∀ actor exposure,
      model.exposureIntent event actor (model.file event) exposure = some true) :
    ¬ InsecureTemporaryDirectoryPermissions model event := by
  rintro ⟨actor, _, exposure, _, _, _, _, _, _, denied⟩
  rw [intended actor exposure] at denied
  contradiction

end CWE.TemporaryPermissions
