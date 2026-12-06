import Vulnology.CWE.FieldAlias
import Vulnology.CWE.MutableHandoffExposure

namespace CWE.FieldAlias

open MutableHandoff

variable {A O S B : Type}

theorem returned_exposure {e : FieldAlias A O} {policy : WritePolicy Unit S A O}
    (bad : PrivateDataStructureReturnedFromPublicMethod e)
    (denied : ∀ a, e.delivery.recipient = some a → ∀ o, e.delivery.Shared o →
      ∃ s, policy.member () s a ∧ policy.intended () s a o = some false) :
    ExposureOfResourceToWrongSphere (policy.exposure (fun _ => e.delivery)) () :=
  denied_handoff_exposes (observe := fun _ => e.delivery) bad.2.2 (fun a received _ => denied a received)

def assignmentExposure (e : FieldAlias A O) (policy : ControlSphereExposure Unit S A O B) :
    ControlSphereExposure Unit S A O B where
  provided q s a o b := e.assigned = some o ∧ e.publiclyHeld a o ∧ policy.provided q s a o b
  intended := policy.intended

theorem assigned_exposure {e : FieldAlias A O} {policy : ControlSphereExposure Unit S A O B}
    (bad : PublicDataAssignedToPrivateArrayTypedField e)
    (denied : ∀ a o, e.assigned = some o → e.publiclyHeld a o →
      ∃ s b, policy.provided () s a o b ∧ policy.intended () s a o b = some false) :
    ExposureOfResourceToWrongSphere (e.assignmentExposure policy) () := by
  obtain ⟨_,_,a,o,stored,held⟩ := bad
  obtain ⟨s,b,provided,intent⟩ := denied a o stored held
  exact actual_unintended_provision_is_668 (sphere := s) (actor := a) (resource := o) (behavior := b)
    ⟨stored,held,provided⟩ intent

end CWE.FieldAlias
