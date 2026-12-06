import Vulnology.CWE.IncorrectBufferLengthObservation

namespace CWE.IncorrectBufferLengthExamples

open SequentialBufferAccess

def longRead : Observation := ⟨4, 0, 6, 5, 4, false, by decide⟩
def longWrite : Observation := { longRead with write := true }
def fits : Observation := ⟨4, 0, 4, 4, 4, false, by decide⟩
def wrongButFits : Observation := ⟨8, 0, 6, 6, 4, true, by decide⟩
def shorter : Observation := ⟨4, 0, 2, 2, 4, false, by decide⟩
def shifted : Observation := ⟨4, 2, 4, 3, 2, true, by decide⟩
def emptyBuffer : Observation := ⟨0, 0, 1, 1, 0, true, by decide⟩
def earlierPrefix : Observation := { longRead with observed := 4, withinRequested := by decide }
def noAccess : Observation := { longRead with observed := 0, withinRequested := by decide }
def independentBadStart : Observation := ⟨4, 4, 2, 1, 1, false, by decide⟩
def negativeStart : Observation := ⟨4, -2, 2, 2, 1, false, by decide⟩
def correctedNegativeStart : Observation := { negativeStart with requested := 1, observed := 1, withinRequested := by decide }

theorem actual_read_beyond_correct_length : IncorrectBufferAccessLength longRead.model () :=
  longRead.violated_iff.mp (by decide)

theorem actual_write_beyond_correct_length : IncorrectBufferAccessLength longWrite.model () :=
  longWrite.violated_iff.mp (by decide)

theorem shifted_start_keeps_length_units : IncorrectBufferAccessLength shifted.model () :=
  shifted.violated_iff.mp (by decide)

theorem any_byte_exceeds_empty_intent : IncorrectBufferAccessLength emptyBuffer.model () :=
  emptyBuffer.violated_iff.mp (by decide)

theorem actual_length_defect_lifts_to_bounds : ImproperBufferBounds longRead.access () :=
  incorrectBufferLength_implies_improperBounds actual_read_beyond_correct_length

theorem actual_iteration_is_removed_by_same_length_correction :
    ∃ operation buffer traversal index intended,
      longRead.model.performs () operation buffer traversal index ∧
      longRead.model.approvedLength () operation buffer intended ∧
      index < traversal.length ∧ ¬ index < intended :=
  incorrectBufferLength_has_same_access_excluded_by_correction actual_read_beyond_correct_length

theorem exact_length_is_not_wrong : ¬ IncorrectBufferAccessLength fits.model () := by
  rw [← fits.violated_iff]; decide

theorem incorrect_length_without_overrun_is_not_805 : ¬ IncorrectBufferAccessLength wrongButFits.model () := by
  rw [← wrongButFits.violated_iff]; decide

theorem short_copy_does_not_add_accesses : ¬ IncorrectBufferAccessLength shorter.model () := by
  rw [← shorter.violated_iff]; decide

theorem earlier_prefix_does_not_claim_future_access : ¬ IncorrectBufferAccessLength earlierPrefix.model () := by
  rw [← earlierPrefix.violated_iff]; decide

theorem known_empty_observation_does_not_supply_access : ¬ IncorrectBufferAccessLength noAccess.model () := by
  rw [← noAccess.violated_iff]; decide

theorem wrong_length_and_independent_overrun_are_insufficient :
    ImproperBufferBounds independentBadStart.access () ∧
    independentBadStart.requested ≠ independentBadStart.intended ∧
    ¬ IncorrectBufferAccessLength independentBadStart.model () := by
  refine ⟨⟨trivial, (), 4, Or.inl ⟨rfl, 0, by decide, rfl⟩, ?_⟩, by decide, ?_⟩
  · change ¬ (0 ≤ (4 : Int) ∧ 4 < 4); decide
  · rw [← independentBadStart.violated_iff]; decide

theorem causal_extra_access_can_coexist_with_another_address_defect :
    IncorrectBufferAccessLength negativeStart.model () ∧
    ImproperBufferBounds correctedNegativeStart.access () := by
  refine ⟨negativeStart.violated_iff.mp (by decide), ?_⟩
  refine ⟨trivial, (), -2, Or.inl ⟨rfl, 0, by decide, rfl⟩, ?_⟩
  change ¬ (0 ≤ (-2 : Int) ∧ -2 < 4); decide

/-- The approved length belongs to another actual-operation identity. -/
abbrev otherOperation : SequentialBufferAccess Unit Unit Bool where
  access := longRead.access
  performs _ operation _ traversal index := operation = false ∧ longRead.model.performs () () () traversal index
  withinLength := fun _ _ _ _ _ actual => longRead.model.withinLength _ _ _ _ _ actual.2
  actualAccess := fun _ _ _ _ _ actual => longRead.model.actualAccess _ _ _ _ _ actual.2
  approvedLength _ operation _ length := operation = true ∧ length = longRead.intended

theorem another_operation_cannot_supply_correct_length : ¬ IncorrectBufferAccessLength otherOperation () := by
  rintro ⟨_, operation, _, _, _, _, ⟨actual, _⟩, _, ⟨approved, _⟩, _⟩
  exact Bool.noConfusion (actual.symm.trans approved)

/-- The generic contract also covers descending traversal; the C++ source
frontend intentionally specializes only the forward byte-copy interpretation. -/
abbrev descending : SequentialBufferAccess Unit Unit Unit where
  access := {
    inScope _ := True
    extent _ := 4
    reads _ _ offset := offset = -1
    writes _ _ _ := False }
  performs _ _ _ traversal index := traversal = ⟨3, -1, 5, by decide⟩ ∧ index = 4
  withinLength := by rintro _ _ _ _ _ ⟨rfl, rfl⟩; decide
  actualAccess := by
    rintro _ _ _ _ _ ⟨rfl, rfl⟩
    apply Or.inl
    change (3 : Int) + 4 * (-1) = -1
    decide
  approvedLength _ _ _ length := length = 4

theorem descending_extra_access_is_length_controlled : IncorrectBufferAccessLength descending () := by
  refine ⟨trivial, (), (), ⟨3, -1, 5, by decide⟩, 4, 4, ⟨rfl, rfl⟩, by decide, rfl, Nat.le_refl _, ?_⟩
  change ¬ (0 ≤ (3 : Int) + 4 * (-1) ∧ 3 + 4 * (-1) < 4)
  decide

end CWE.IncorrectBufferLengthExamples
