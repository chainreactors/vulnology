import Vulnology.CWE.InitializationUseCWE824
import Vulnology.CWE.InitializationUseObservation

namespace CWE.InitializationUse

theorem Observation.pointer_iff [DecidableEq Resource] (observation : Observation Resource) (isPointer : Resource → Prop) :
    AccessOfUninitializedPointer observation.model isPointer () ↔
      isPointer observation.resource ∧ observation.state = some .uninitialized := by
  constructor
  · rintro ⟨resource, moment, ⟨rfl, rfl⟩, pointer, _, missing⟩
    exact ⟨pointer, by simpa [model] using missing⟩
  · rintro ⟨pointer, missing⟩
    exact ⟨observation.resource, observation.occurrence, ⟨rfl, rfl⟩, pointer, ⟨rfl, rfl⟩, by simpa [model] using missing⟩

end CWE.InitializationUse
