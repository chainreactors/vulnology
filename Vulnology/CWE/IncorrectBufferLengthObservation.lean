import Vulnology.CWE.SequentialBufferObservation
import Vulnology.CWE.CWE805IncorrectBufferLength

namespace CWE.SequentialBufferAccess

theorem Observation.incorrectLength_iff (observation : Observation) :
    IncorrectBufferAccessLength observation.model () ↔
      ∃ index, index < observation.observed ∧ observation.intended ≤ index ∧
        ¬ BufferPositionValid observation.extent (observation.traversal.position index) := by
  constructor
  · rintro ⟨_, _, _, traversal, index, intended, ⟨rfl, actual⟩, _, approved, excluded, outside⟩
    change intended = observation.intended at approved
    subst intended
    exact ⟨index, actual, excluded, outside⟩
  · rintro ⟨index, actual, excluded, outside⟩
    refine ⟨trivial, (), (), observation.traversal, index, observation.intended,
      ⟨rfl, actual⟩, ?_, rfl, excluded, outside⟩
    change ¬ observation.requested = observation.intended
    have := observation.withinRequested
    omega

/-- Exact endpoint test for the witnessed forward prefix; no per-byte list is
allocated, so large counts cannot silently consume an unbounded proof budget. -/
def Observation.violated (observation : Observation) : Bool :=
  decide (observation.intended < observation.observed ∧
    (observation.start + observation.intended < 0 ∨
      (observation.extent : Int) ≤ observation.start + observation.observed - 1))

theorem Observation.violated_iff (observation : Observation) :
    observation.violated = true ↔ IncorrectBufferAccessLength observation.model () := by
  rw [observation.incorrectLength_iff]
  simp only [Observation.violated, decide_eq_true_eq, Observation.traversal,
    BufferTraversal.position, Int.mul_one, bufferPosition_invalid_iff]
  constructor
  · rintro ⟨nonempty, before | after⟩
    · exact ⟨observation.intended, nonempty, Nat.le_refl _, Or.inl before⟩
    · refine ⟨observation.observed - 1, by omega, by omega, Or.inr ?_⟩
      have : (↑(observation.observed - 1) : Int) = (observation.observed : Int) - 1 := by omega
      omega
  · rintro ⟨index, actual, excluded, before | after⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩

end CWE.SequentialBufferAccess
