import Vulnology.Mod.TemporaryPermissionsModel
import Vulnology.CWE.TemporaryPermissionsMode

/-! Small synthetic countermodels establish independence between the generic
contracts. They are not filesystem executions or source-mapping coverage. -/
namespace CWE.TemporaryPermissions.ContractExamples

private def fileAssignment : PermissionAssignment Unit Nat Nat ModeAction :=
  { inScope := fun _ => True
    occurred := fun _ => True
    target := fun _ => 10
    phase := fun _ => .runtime
    intended := fun _ actor _ _ => actor = 0
    actual := fun _ actor resource action => actor = 1 ∧ resource = 10 ∧ action = .read }

private def fileModel : TemporaryFilePermissions Unit Nat Nat ModeAction :=
  { assignment := fileAssignment
    temporaryFile := fun _ resource => resource = 10
    acquired := fun _ resource => resource = 10
    fileRelevantAction := fun _ => True }

theorem actual_configured_grant_is_an_independent_weakness_witness :
    InsecureTemporaryFilePermissions fileModel () := by
  refine ⟨1, .read, ?_⟩
  simp [TemporaryFilePermissions.InsecureGrant, fileModel, fileAssignment,
    PermissionAssignment.UnintendedGrant]

theorem configured_grants_do_not_logically_supply_effective_access :
    InsecureTemporaryFilePermissions fileModel () ∧
      ¬ EffectivelyAccessibleTemporaryFilePermissions fileModel
        (fun _ _ _ _ => False) () := by
  constructor
  · exact actual_configured_grant_is_an_independent_weakness_witness
  · apply blocked_effective_access_excludes_only_the_effective_refinement
    intro _ _ impossible
    exact impossible

private def directoryAssignment : PermissionAssignment Unit Nat Nat ModeAction :=
  { inScope := fun _ => True
    occurred := fun _ => True
    target := fun _ => 20
    phase := fun _ => .runtime
    intended := fun _ _ _ _ => True
    actual := fun _ actor resource action => actor = 1 ∧ resource = 20 ∧ action = .read }

private def directoryModel : TemporaryDirectoryPermissions Unit Nat Nat ModeAction ModeAction :=
  { control := directoryAssignment
    file := fun _ => 10
    temporaryFile := fun _ resource => resource = 10
    createdIn := fun _ file directory => file = 10 ∧ directory = 20
    directoryEnables := fun _ actor directory file action exposure =>
      actor = 1 ∧ directory = 20 ∧ file = 10 ∧ action = .read ∧ exposure = .existence
    exposureIntent := fun _ _ _ _ => some false }

theorem intended_directory_grants_do_not_approve_target_file_exposure :
    (∀ actor resource action,
      directoryModel.control.intended () actor resource action) ∧
      InsecureTemporaryDirectoryPermissions directoryModel () := by
  constructor
  · intro _ _ _
    trivial
  · refine ⟨1, .read, .existence, ?_⟩
    simp [TemporaryDirectoryPermissions.InsecureExposure, directoryModel, directoryAssignment]

theorem filename_discovery_does_not_supply_target_file_access (accessAction : ModeAction) :
    directoryModel.directoryEnables () 1 20 10 .read .existence ∧
      ¬ directoryModel.directoryEnables () 1 20 10 .read (.access accessAction) := by
  simp [directoryModel]

private def unknownIntent : TemporaryDirectoryPermissions Unit Nat Nat ModeAction ModeAction :=
  { directoryModel with exposureIntent := fun _ _ _ _ => none }

theorem unknown_exposure_intent_cannot_be_used_as_explicit_denial :
    ¬ InsecureTemporaryDirectoryPermissions unknownIntent () := by
  apply unknown_exposure_intent_is_not_denial_evidence
  intro _ _
  rfl

private def siblingOnly : TemporaryDirectoryPermissions Unit Nat Nat ModeAction ModeAction :=
  { directoryModel with directoryEnables := fun _ _ _ file _ _ => file = 11 }

theorem exposing_a_different_file_is_not_evidence_about_the_created_file :
    ¬ InsecureTemporaryDirectoryPermissions siblingOnly () := by
  apply no_matching_directory_enablement_excludes_directory_weakness
  intro actor action exposure
  simp [siblingOnly, directoryModel]

private def noCreation : TemporaryDirectoryPermissions Unit Nat Nat ModeAction ModeAction :=
  { directoryModel with createdIn := fun _ _ _ => False }

theorem directory_metadata_without_creation_is_insufficient :
    ¬ InsecureTemporaryDirectoryPermissions noCreation () := by
  apply no_creation_excludes_directory_temporary_file_weakness
  intro impossible
  exact impossible

end CWE.TemporaryPermissions.ContractExamples
