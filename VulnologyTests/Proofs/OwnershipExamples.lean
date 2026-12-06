import VulnologyExamples.OwnershipExamples

namespace VulnologyTests.Proofs.OwnershipExamples

theorem ownership_proper_binding : (
open CWE CWE.OwnershipExamples in ∀ run request, (ownership run).Proper request ↔ (run request).owner = some request.expected
) :=
@CWE.OwnershipExamples.proper_iff

theorem ownership_repaired_check : (
open CWE CWE.OwnershipExamples in ∀ request, Decision.Correct ((ownership repaired).Proper request) ((ownership repaired).check request)
) :=
CWE.OwnershipExamples.repaired_correct_check

theorem ownership_repaired_assignment : (
open CWE CWE.OwnershipExamples in ∀ request, (ownership repaired).assigned request → (ownership repaired).Proper request
) :=
CWE.OwnershipExamples.repaired_correct_assignment

theorem ownership_repaired_management : (
open CWE CWE.OwnershipExamples in ∀ request, ¬ ImproperOwnershipManagement (ownership repaired) request
) :=
CWE.OwnershipExamples.repaired_excludes_282

theorem ownership_repaired_verification : (
open CWE CWE.OwnershipExamples in ∀ request, ¬ UnverifiedOwnership (critical repaired) request
) :=
CWE.OwnershipExamples.repaired_excludes_283

theorem ownership_wrong_assignment_detected : (
open CWE CWE.OwnershipExamples in ImproperOwnershipManagement (ownership wrongAssignment) assignmentRequest ∧ ¬ UnverifiedOwnership (critical wrongAssignment) assignmentRequest
) :=
CWE.OwnershipExamples.wrong_assignment_detected

theorem ownership_wrong_existing_rejected : (
open CWE CWE.OwnershipExamples in ¬ ImproperOwnershipManagement (ownership repaired) wrongExisting ∧ (repaired wrongExisting).check = some false
) :=
CWE.OwnershipExamples.wrong_existing_rejected

theorem ownership_absent_rejected : (
open CWE CWE.OwnershipExamples in ¬ ImproperOwnershipManagement (ownership repaired) ⟨.verify, 7, none⟩ ∧ (repaired ⟨.verify, 7, none⟩).check = some false
) :=
CWE.OwnershipExamples.absent_owner_rejected

theorem ownership_correct_unchecked : (
open CWE CWE.OwnershipExamples in UnverifiedOwnership (critical unchecked) correctExisting
) :=
CWE.OwnershipExamples.correct_owner_unchecked

theorem ownership_assignment_unchecked : (
open CWE CWE.OwnershipExamples in ImproperOwnershipManagement (ownership unchecked) assignmentRequest
) :=
CWE.OwnershipExamples.unchecked_assignment

theorem ownership_wrong_accepted : (
open CWE CWE.OwnershipExamples in UnverifiedOwnership (critical blindlyAccept) wrongExisting
) :=
CWE.OwnershipExamples.wrong_owner_accepted

theorem ownership_correct_rejected : (
open CWE CWE.OwnershipExamples in UnverifiedOwnership (critical alwaysReject) correctExisting
) :=
CWE.OwnershipExamples.correct_owner_rejected

theorem ownership_optional_verification : (
open CWE CWE.OwnershipExamples in ¬ ImproperOwnershipManagement { ownership unchecked with verificationRequired := fun _ => False } correctExisting
) :=
CWE.OwnershipExamples.optional_verification

theorem ownership_noncritical : (
open CWE CWE.OwnershipExamples in ∀ request, ¬ UnverifiedOwnership { critical unchecked with critical := fun _ => False } request
) :=
CWE.OwnershipExamples.noncritical_not_283

theorem ownership_unreached : (
open CWE CWE.OwnershipExamples in ∀ request, ¬ ImproperOwnershipManagement { ownership unchecked with reached := fun _ => False } request
) :=
CWE.OwnershipExamples.unreached_not_282

theorem ownership_outside_scope : (
open CWE CWE.OwnershipExamples in ∀ request, ¬ ImproperOwnershipManagement { ownership unchecked with inScope := fun _ => False } request
) :=
CWE.OwnershipExamples.outside_scope_not_282

theorem ownership_joint_owners : (
open CWE CWE.OwnershipExamples in jointOwners.Proper ()
) :=
CWE.OwnershipExamples.multiple_owners_proper

theorem ownership_alternative_owner : (
open CWE CWE.OwnershipExamples in (show OwnershipManagement Unit Nat Unit from { jointOwners with required := fun _ _ _ => False, actual := fun _ _ entity => entity = 1 }).Proper ()
) :=
CWE.OwnershipExamples.alternative_owner_proper

theorem ownership_missing_required_owner : (
open CWE CWE.OwnershipExamples in ¬ (show OwnershipManagement Unit Nat Unit from { jointOwners with actual := fun _ _ entity => entity = 1 }).Proper ()
) :=
CWE.OwnershipExamples.missing_required_joint_owner

end VulnologyTests.Proofs.OwnershipExamples
