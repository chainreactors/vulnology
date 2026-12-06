import VulnologyExamples.RetainedInformationTransferExamples

namespace VulnologyTests.Proofs.RetainedInformationTransferExamples

theorem case_212_and_669_retained_information_newly_readable_across_spheres : (
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ImproperRemovalBeforeStorageOrTransfer removal () ∧ IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff true false true))
) :=
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ⟨actual_unremoved_active_resource_is_212, newReadAcrossSpheres⟩

theorem case_212_recipient_already_held_the_same_read : (
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ImproperRemovalBeforeStorageOrTransfer removal () ∧ ¬ IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff true true true))
) :=
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ⟨actual_unremoved_active_resource_is_212, existingRead⟩

theorem case_212_missing_receipt_for_cross_sphere_arrival : (
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ImproperRemovalBeforeStorageOrTransfer removal () ∧ ¬ IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff true false false))
) :=
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ⟨actual_unremoved_active_resource_is_212, noCrossingRecorded⟩

theorem case_212_retained_information_within_the_same_sphere : (
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ImproperRemovalBeforeStorageOrTransfer removal () ∧ ¬ IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff false false true))
) :=
open CWE CWE.InformationRemoval CWE.InformationRemoval.Examples CWE.InformationTransferExamples in ⟨actual_unremoved_active_resource_is_212, fun h => h.1.1 rfl⟩

end VulnologyTests.Proofs.RetainedInformationTransferExamples
