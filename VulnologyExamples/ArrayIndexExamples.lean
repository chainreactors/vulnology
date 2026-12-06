import VulnologyExamples.ValidationExamples
import VulnologyExamples.BufferBoundsExamples
import Vulnology.CWE.CWE129ArrayIndexValidation

namespace CWE.ArrayIndexExamples

open BufferExamples

abbrev arrays (check : Request → Option Bool) : ArrayIndexValidation Request Nat where
  index := {
    site := ValidationExamples.site check
    target := Request.target
    position := Request.offset
    admissible := fun array position => BufferPositionValid (extents array) position }
  extent := extents
  actualBounds := by intro _ _; rfl
  untrustedInfluences := fun request position => position = request.offset
  calculatesOrUses := fun request array position => array = request.target ∧ position = request.offset

def checkIndex (request : Request) : Option Bool :=
  some (decide (0 ≤ request.offset ∧ request.offset < (extents request.target : Int)))

def checkOtherArray (request : Request) : Option Bool :=
  some (decide (0 ≤ request.offset ∧ request.offset < (extents 1 : Int)))

theorem wrong_array_bounds : ImproperArrayIndexValidation (arrays checkOtherArray) ⟨0, 4, false⟩ := by
  refine ⟨⟨⟨trivial, trivial, trivial⟩, ?_⟩, rfl, rfl, rfl⟩
  intro correct
  have valid := (arrays checkOtherArray).accepted_position_valid correct rfl
  change 0 ≤ (4 : Int) ∧ 4 < 4 at valid
  omega

theorem correct_for_all_inputs (input : Request) :
    ¬ ImproperArrayIndexValidation (arrays checkIndex) input :=
  correctArrayChecks_exclude_improperArrayIndexValidation
    (Decision.correct_decide (0 ≤ input.offset ∧ input.offset < (extents input.target : Int)))

theorem missing_check_without_memory_access :
    ImproperArrayIndexValidation (arrays (fun _ => none)) ⟨0, 1, false⟩ ∧
      ¬ ImproperBufferBounds (addressOnly extents) ⟨0, 1, false⟩ :=
  ⟨⟨⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩, rfl, rfl, rfl⟩,
    address_formation_is_not_an_access _ _⟩

abbrev trustedInput : ArrayIndexValidation Request Nat :=
  { arrays (fun _ => none) with untrustedInfluences := fun _ _ => False }

theorem missing_trusted_check_is_not_129 :
    ImproperIndexValidation trustedInput.index ⟨0, 1, false⟩ ∧
      ¬ ImproperArrayIndexValidation trustedInput ⟨0, 1, false⟩ :=
  ⟨⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩, fun h => h.2.1⟩

abbrev unrelatedInfluence : ArrayIndexValidation Request Nat :=
  { arrays (fun _ => none) with untrustedInfluences := fun request position => position = request.offset + 1 }

theorem unrelated_index_influence_is_not_129 :
    ¬ ImproperArrayIndexValidation unrelatedInfluence ⟨0, 1, false⟩ := by
  intro h
  have impossible : (1 : Int) = 1 + 1 := h.2.1
  omega

abbrev otherUse : ArrayIndexValidation Request Nat :=
  { arrays (fun _ => none) with
    calculatesOrUses := fun request array position => array = request.target + 1 ∧ position = request.offset }

theorem unused_array_target_is_not_129 :
    ¬ ImproperArrayIndexValidation otherUse ⟨0, 1, false⟩ := by
  intro h
  have impossible : (0 : Nat) = 1 := h.2.2.1
  omega

abbrev enforced : BufferAccess Request Nat where
  inScope := fun _ => True
  extent := extents
  reads := fun request array position => array = request.target ∧ position = request.offset ∧
    request.write = false ∧ checkIndex request = some true
  writes := fun request array position => array = request.target ∧ position = request.offset ∧
    request.write = true ∧ checkIndex request = some true

theorem enforced_all_inputs_safe (input : Request) : ¬ ImproperBufferBounds enforced input := by
  apply arrayIndexValidation_excludes_bufferBounds (arrays checkIndex) enforced
  · intro current _
    exact Decision.correct_decide (0 ≤ current.offset ∧ current.offset < (extents current.target : Int))
  · intro _; rfl
  · rintro current array position _ (read | write)
    · exact ⟨read.1, read.2.1, read.2.2.2⟩
    · exact ⟨write.1, write.2.1, write.2.2.2⟩

theorem ignoring_correct_check_is_unsafe :
    ¬ ImproperArrayIndexValidation (arrays checkIndex) ⟨0, 4, false⟩ ∧
      OutOfBoundsRead (raw extents) ⟨0, 4, false⟩ :=
  ⟨correct_for_all_inputs _, bufferOverread_implies_outOfBoundsRead past_end_read⟩

end CWE.ArrayIndexExamples
