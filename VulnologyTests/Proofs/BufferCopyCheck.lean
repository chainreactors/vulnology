import Vulnology.CWE.BufferCopyCheck

namespace VulnologyTests.Proofs.BufferCopyCheck

theorem case_120_guarded : (
open CWE CWE.BufferCopyCheck in ∀ {R B : Type} {m : BufferCopyCheck R B} {r : R}, (m.copies r → m.verified r) → ¬ BufferCopyWithoutCheckingSizeOfInput m r
) :=
open CWE CWE.BufferCopyCheck in fun h => checked_path h

theorem case_120_to_787 : (
open CWE CWE.BufferCopyCheck in ∀ {R B : Type} {m : BufferCopyCheck R B} {r : R}, m.mapped r → OutOfBoundsWrite m.access r
) :=
open CWE CWE.BufferCopyCheck in fun h => to_out_of_bounds_write h

theorem case_120_to_119 : (
open CWE CWE.BufferCopyCheck in ∀ {R B : Type} {m : BufferCopyCheck R B} {r : R}, m.mapped r → ImproperBufferBounds m.access r
) :=
open CWE CWE.BufferCopyCheck in fun h => to_improper_bounds h

theorem case_120_to_20 : (
open CWE CWE.BufferCopyCheck in ∀ {R B : Type} {m : BufferCopyCheck R B} {r : R}, ∀ required : R → Prop, m.mapped r → required r → ImproperInputValidation (m.validation required) r
) :=
open CWE CWE.BufferCopyCheck in fun _ bad duty => to_input_validation bad duty

theorem case_120_no_validation_duty : (
open CWE CWE.BufferCopyCheck in ∀ {R B : Type} {m : BufferCopyCheck R B} {r : R}, ∀ required : R → Prop, ¬ required r → ¬ ImproperInputValidation (m.validation required) r
) :=
open CWE CWE.BufferCopyCheck in fun _ absent => no_validation_duty absent

theorem case_120_unchecked_in_bounds : (
open CWE CWE.BufferCopyCheck in BufferCopyWithoutCheckingSizeOfInput (observation 1 2 True none False (· = 0) (· = 0)) () ∧ ¬ OutOfBoundsWrite (observation 1 2 True none False (· = 0) (· = 0)).access () ∧ ¬ ImproperBufferBounds (observation 1 2 True none False (· = 0) (· = 0)).access ()
) :=
open CWE CWE.BufferCopyCheck in by
  constructor
  · rw [observation_iff]; simp
  · have within : ¬ ImproperBufferBounds (observation 1 2 True none False (· = 0) (· = 0)).access () := by
      rintro ⟨_, side, i, access, outside⟩
      rcases access with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact outside (by simp [BufferPositionValid, observation])
    exact ⟨fun bad => within (outOfBoundsWrite_implies_improperBufferBounds bad), within⟩

theorem case_120_recorded_past_end : (
open CWE CWE.BufferCopyCheck in ∀ n : Nat, (observation n n True none False (fun _ => False) (· = (n : Int))).mapped ()
) :=
open CWE CWE.BufferCopyCheck in fun n => (mapped_iff ..).mpr ⟨trivial, rfl, (n : Int), rfl, Int.le_refl _⟩

theorem case_120_ignored_comparison : (
open CWE CWE.BufferCopyCheck in BufferCopyWithoutCheckingSizeOfInput (observation 1 2 True (some true) False (· = 0) (· = 0)) () ∧ ¬ (observation 1 2 True (some true) False (· = 0) (· = 0)).mapped ()
) :=
show (open CWE CWE.BufferCopyCheck in BufferCopyWithoutCheckingSizeOfInput (observation 1 2 True (some true) False (· = 0) (· = 0)) () ∧ ¬ (observation 1 2 True (some true) False (· = 0) (· = 0)).mapped ()) from (open CWE CWE.BufferCopyCheck in by rw [observation_iff, mapped_iff]; simp)

theorem case_120_equal_size : (
open CWE CWE.BufferCopyCheck in BufferCopyWithoutCheckingSizeOfInput (observation 2 2 True (some true) True (· = 0) (· = 0)) () ∧ ¬ (observation 2 2 True (some true) True (· = 0) (· = 0)).mapped ()
) :=
show (open CWE CWE.BufferCopyCheck in BufferCopyWithoutCheckingSizeOfInput (observation 2 2 True (some true) True (· = 0) (· = 0)) () ∧ ¬ (observation 2 2 True (some true) True (· = 0) (· = 0)).mapped ()) from (open CWE CWE.BufferCopyCheck in by rw [observation_iff, mapped_iff]; simp)

theorem case_120_read_only : (
open CWE CWE.BufferCopyCheck in ∀ n : Nat, ¬ BufferCopyWithoutCheckingSizeOfInput (observation n 0 False none False (fun _ => True) (fun _ => False)) ()
) :=
open CWE CWE.BufferCopyCheck in by intro n; rw [observation_iff]; simp

end VulnologyTests.Proofs.BufferCopyCheck
