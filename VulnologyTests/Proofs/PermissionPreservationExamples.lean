import VulnologyExamples.PermissionPreservationExamples

namespace VulnologyTests.Proofs.PermissionPreservationExamples

theorem permission_remap_equivalence : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ∀ request actor action, (assignment repaired).actual request actor request.target action ↔ (preservation repaired).Expected request actor action
) :=
CWE.PermissionPreservationExamples.repaired_preserves

theorem permission_preservation_safe : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ∀ request, ¬ ImproperPermissionPreservation (preservation repaired) request
) :=
CWE.PermissionPreservationExamples.repaired_excludes_281

theorem permission_preservation_wrong_owner : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ImproperPermissionPreservation (preservation rawCopy) remapRequest
) :=
CWE.PermissionPreservationExamples.wrong_owner_is_281

theorem permission_preservation_removed_grant : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ImproperPermissionPreservation (preservation stripPermissions) worldRequest
) :=
CWE.PermissionPreservationExamples.removed_grant_is_281

theorem permission_faithful_insecure : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ¬ ImproperPermissionPreservation (preservation repaired) worldRequest ∧ IncorrectCriticalResourcePermissions (critical repaired) worldRequest
) :=
CWE.PermissionPreservationExamples.faithful_but_insecure

theorem permission_secure_unfaithful : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ¬ IncorrectCriticalResourcePermissions (critical stripPermissions) worldRequest ∧ ImproperPermissionPreservation (preservation stripPermissions) worldRequest
) :=
CWE.PermissionPreservationExamples.secure_but_not_faithful

theorem permission_preservation_optional : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ∀ request, ¬ ImproperPermissionPreservation { preservation rawCopy with required := fun _ => False } request
) :=
CWE.PermissionPreservationExamples.no_requirement_no_281

end VulnologyTests.Proofs.PermissionPreservationExamples
