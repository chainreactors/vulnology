import Vulnology.CWE.FieldAliasExposure

namespace VulnologyTests.Proofs.FieldAliasExposure

theorem case_495_to_668 : (
open CWE CWE.MutableHandoff in ∀ {A O S : Type} {e : FieldAlias A O} {policy : WritePolicy Unit S A O}, PrivateDataStructureReturnedFromPublicMethod e → (∀ a, e.delivery.recipient = some a → ∀ o, e.delivery.Shared o → ∃ s, policy.member () s a ∧ policy.intended () s a o = some false) → ExposureOfResourceToWrongSphere (policy.exposure (fun _ => e.delivery)) ()
) :=
@CWE.FieldAlias.returned_exposure

theorem case_496_to_668 : (
open CWE in ∀ {A O S B : Type} {e : FieldAlias A O} {policy : ControlSphereExposure Unit S A O B}, PublicDataAssignedToPrivateArrayTypedField e → (∀ a o, e.assigned = some o → e.publiclyHeld a o → ∃ s b, policy.provided () s a o b ∧ policy.intended () s a o b = some false) → ExposureOfResourceToWrongSphere (e.assignmentExposure policy) ()
) :=
@CWE.FieldAlias.assigned_exposure

end VulnologyTests.Proofs.FieldAliasExposure
