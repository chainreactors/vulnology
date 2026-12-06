import Vulnology.CWE.UninitializedPointerObservation

namespace CWE.UninitializedPointerExamples

open InitializationUse

abbrev slot : Nat × Nat := (17, 23)
abbrev pointer (resource : Nat × Nat) : Prop := resource = slot

def observed (state : Option InitializationState) : Observation (Nat × Nat) := ⟨slot, 41, state, true, false⟩
def raw := observed (some .uninitialized)
def initialized := observed (some .initialized)
def unknown := observed none

theorem actual_pointer_use : AccessOfUninitializedPointer raw.model pointer () :=
  (raw.pointer_iff pointer).mpr ⟨rfl, rfl⟩

theorem resource_relation_keeps_the_same_use : UseOfUninitializedResource raw.model () :=
  uninitializedPointerUse_is_same_uninitializedResourceUse actual_pointer_use

theorem actual_use_needs_no_unreliable_result :
    AccessOfUninitializedPointer raw.model pointer () ∧ ¬ UseOfUninitializedVariable raw.model () := by
  refine ⟨actual_pointer_use, ?_⟩
  rintro ⟨unreliable, _⟩
  cases unreliable

theorem initialized_pointer_is_not_824 : ¬ AccessOfUninitializedPointer initialized.model pointer () := by
  rw [initialized.pointer_iff]
  simp [initialized, observed]

theorem unknown_state_is_not_known_uninitialized : ¬ AccessOfUninitializedPointer unknown.model pointer () := by
  rw [unknown.pointer_iff]
  simp [unknown, observed]

theorem integer_storage_does_not_become_pointer :
    UseOfUninitializedResource raw.model () ∧ ¬ AccessOfUninitializedPointer raw.model (fun _ => False) () := by
  refine ⟨resource_relation_keeps_the_same_use, ?_⟩
  rw [raw.pointer_iff]
  simp

theorem another_lifetime_does_not_supply_pointer_identity :
    ¬ AccessOfUninitializedPointer raw.model (fun resource => resource = (18, 23)) () := by
  rw [raw.pointer_iff]
  decide

def noUse : InitializationUse (Nat × Nat) Nat Unit := { raw.model with uses := fun _ _ _ => False }

theorem missing_initializer_without_use_is_not_824 : ¬ AccessOfUninitializedPointer noUse pointer () := by
  rintro ⟨_, _, _, _, used, _⟩
  cases used

def otherMoment : InitializationUse (Nat × Nat) Nat Unit :=
  { raw.model with uses := fun _ resource moment => resource = slot ∧ moment = 42 }

theorem state_at_another_moment_does_not_supply_use : ¬ AccessOfUninitializedPointer otherMoment pointer () := by
  rintro ⟨_, moment, ⟨_, scope⟩, _, ⟨_, use⟩, _⟩
  change moment = 41 at scope
  omega

end CWE.UninitializedPointerExamples
