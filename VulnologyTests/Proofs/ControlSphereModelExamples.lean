import VulnologyExamples.ControlSphereModelExamples

namespace VulnologyTests.Proofs.ControlSphereModelExamples

theorem control_sphere_nonsensitive_exposure_does_not_imply_200 : (
CWE.ExposureOfResourceToWrongSphere
    CWE.ControlSphereExamples.exposed () ∧
  ¬CWE.ExposureOfSensitiveInformation CWE.ControlSphereExamples.nonsensitive ()
) :=
@CWE.ControlSphereExamples.nonsensitive_exposure_does_not_imply_200

theorem control_sphere_configured_grant_does_not_imply_provision : (
CWE.IncorrectCriticalResourcePermissions
    CWE.ControlSphereExamples.permissions () ∧
  ¬CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereExamples.blocked ()
) :=
@CWE.ControlSphereExamples.configured_grant_does_not_imply_provision

theorem control_sphere_actual_embedding_does_not_supply_intent_alignment : (
CWE.ExposureOfSensitiveInformation
    CWE.ControlSphereExamples.information () ∧
  CWE.TransmissionOfPrivateResources CWE.ControlSphereExamples.privateResource () ∧
    CWE.ExposedSensitiveChildDescriptor CWE.ControlSphereExamples.descriptors () ∧
      CWE.ExposureOfBackupFile CWE.ControlSphereExamples.backups () ∧
        CWE.FilesOrDirectoriesAccessibleToUnauthorizedActors CWE.ControlSphereExamples.files () ∧
          CWE.IncorrectCriticalResourcePermissions CWE.ControlSphereExamples.permissions () ∧
            (∀ (observation sphere actor resource behavior : Unit),
                CWE.ControlSphereExamples.approved.provided observation sphere actor resource behavior) ∧
              ¬CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereExamples.approved ()
) :=
@CWE.ControlSphereExamples.actual_embedding_does_not_supply_intent_alignment

end VulnologyTests.Proofs.ControlSphereModelExamples
