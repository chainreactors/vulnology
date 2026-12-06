import Vulnology.CWE.ReferenceCountObservation
import Vulnology.CWE.IntegerRange

namespace CWE.ReferenceCountExamples

open ReferenceCounting

/-- The natural number denotes the whole lifetime, not a reusable address. -/
abbrev observed (before after intended : Int) : Observation Nat :=
  ⟨1, 1, before, after, intended, true, true, true⟩

abbrev missingIncrement := observed 1 1 2
abbrev missingDecrement := observed 2 2 1
abbrev excessiveIncrement := observed 1 3 2
abbrev prematureZero := observed 1 0 2
abbrev negativeCount := observed 1 (-1) 0

theorem missing_increment : ImproperReferenceCountUpdate missingIncrement.model :=
  missingIncrement.violated_iff.mp (by decide)

theorem missing_decrement : ImproperReferenceCountUpdate missingDecrement.model :=
  missingDecrement.violated_iff.mp (by decide)

theorem excessive_increment : ImproperReferenceCountUpdate excessiveIncrement.model :=
  excessiveIncrement.violated_iff.mp (by decide)

theorem premature_zero : ImproperReferenceCountUpdate prematureZero.model :=
  prematureZero.violated_iff.mp (by decide)

theorem negative_count : ImproperReferenceCountUpdate negativeCount.model :=
  negativeCount.violated_iff.mp (by decide)

theorem missing_update_has_resource_control_failure :
    ImproperResourceControl missingIncrement.model.protocol missingIncrement.model.initial :=
  missingIncrement.incorrect_implies_resourceControl missing_increment

theorem exact_update_is_safe (before delta : Int) :
    ¬ ImproperReferenceCountUpdate (observed before (before + delta) (before + delta)).model := by
  apply approvedReachableCountUpdates_exclude_improperReferenceCountUpdate
  intro history start event finish resource prior step _ _ _
  rcases step with ⟨rfl, rfl, _⟩
  rfl

theorem correct_increment : ¬ ImproperReferenceCountUpdate (observed 1 2 2).model :=
  exact_update_is_safe 1 1

theorem correct_decrement : ¬ ImproperReferenceCountUpdate (observed 2 1 1).model := by
  simpa using exact_update_is_safe 2 (-1)

theorem correct_batch : ¬ ImproperReferenceCountUpdate (observed 2 5 5).model :=
  exact_update_is_safe 2 3

theorem weak_reference_can_leave_count_unchanged :
    ¬ ImproperReferenceCountUpdate (observed 2 2 2).model := exact_update_is_safe 2 0

theorem approved_pinned_count_is_not_error :
    ¬ ImproperReferenceCountUpdate (observed 255 255 255).model := exact_update_is_safe 255 0

theorem unapproved_saturation_is_error :
    ImproperReferenceCountUpdate (observed 255 255 256).model :=
  (observed 255 255 256).violated_iff.mp (by decide)

def byte : IntegerRange := ⟨0, 255, by decide⟩
abbrev wrapped := observed 255 (byte.wrap 256) 256

theorem wrapped_reference_count_is_error : ImproperReferenceCountUpdate wrapped.model :=
  wrapped.violated_iff.mp (by decide)

abbrev ordinaryCounter : Observation Nat := { wrapped with managed := false }

theorem arithmetic_wrap_does_not_establish_reference_management :
    ¬ ImproperReferenceCountUpdate ordinaryCounter.model := by
  rw [ordinaryCounter.incorrect_iff]
  decide

abbrev unexecuted : Observation Nat := { missingIncrement with occurred := false }
abbrev outside : Observation Nat := { missingIncrement with inScope := false }
abbrev otherLifetime : Observation Nat := { missingIncrement with accountedResource := 2 }

theorem unexecuted_defect_is_not_actual_update : ¬ ImproperReferenceCountUpdate unexecuted.model := by
  rw [unexecuted.incorrect_iff]
  decide

theorem outside_scope : ¬ ImproperReferenceCountUpdate outside.model := by
  rw [outside.incorrect_iff]
  decide

theorem other_lifetime_cannot_supply_accounting_event :
    ¬ ImproperReferenceCountUpdate otherLifetime.model := by
  rw [otherLifetime.incorrect_iff]
  decide

/-- A bad accounting edge exists but no execution from the initial state can
reach it. This is separate from an absent edge or an approved count update. -/
abbrev unreachable : ReferenceCounting Bool Unit Nat :=
  { missingIncrement.model with protocol := {
      missingIncrement.model.protocol with
      step := fun before _ after => before = true ∧ after = true } }

theorem unreachable_bad_step_exists :
    unreachable.protocol.step true () true ∧ unreachable.IncorrectAt true () true 1 :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, by change ¬ (1 : Int) = 2; decide⟩

theorem unreachable_bad_step_is_not_executed : ¬ ImproperReferenceCountUpdate unreachable := by
  rintro ⟨history, before, event, after, resource, prior, step, _⟩
  have initial : before = false := by
    cases prior with
    | nil => rfl
    | cons move _ => cases move.1
  rw [initial] at step
  cases step.1

/-- The same numeric defect does not break an unrelated parent invariant.
The parent bridge therefore requires explicit contract alignment. -/
abbrev unrelatedControl : ReferenceCounting Bool Unit Nat :=
  { missingIncrement.model with protocol := {
      missingIncrement.model.protocol with controlled := fun _ _ => True } }

theorem unrelated_parent_invariant_is_not_broken :
    ImproperReferenceCountUpdate unrelatedControl ∧
      ¬ ImproperResourceControl unrelatedControl.protocol unrelatedControl.initial := by
  refine ⟨?_, ?_⟩
  · exact ⟨[], false, (), true, 1, .nil _, ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, by change ¬ (1 : Int) = 2; decide⟩
  · rintro ⟨_, _, _, broken⟩
    exact broken (fun _ _ => trivial)

end CWE.ReferenceCountExamples
