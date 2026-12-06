import Vulnology.CWE.SequentialBufferAccess

namespace CWE.SequentialBufferAccess

/-- The observer attests every access in this prefix. `observed = 0` is an
explicit empty observation, never a replacement for missing runtime evidence.
A prefix does not assert completion of the requested operation. -/
structure Observation where
  extent : Nat
  start : Int
  requested : Nat
  observed : Nat
  intended : Nat
  write : Bool
  withinRequested : observed ≤ requested

def Observation.traversal (observation : Observation) : BufferTraversal :=
  ⟨observation.start, 1, observation.requested, by decide⟩

def Observation.access (observation : Observation) : BufferAccess Unit Unit where
  inScope _ := True
  extent _ := observation.extent
  reads _ _ offset := observation.write = false ∧
    ∃ index, index < observation.observed ∧ offset = observation.traversal.position index
  writes _ _ offset := observation.write = true ∧
    ∃ index, index < observation.observed ∧ offset = observation.traversal.position index

def Observation.model (observation : Observation) : SequentialBufferAccess Unit Unit Unit where
  access := observation.access
  performs _ _ _ traversal index := traversal = observation.traversal ∧ index < observation.observed
  withinLength := by
    rintro _ _ _ traversal index ⟨rfl, actual⟩
    exact Nat.lt_of_lt_of_le actual observation.withinRequested
  actualAccess := by
    rintro _ _ _ traversal index ⟨rfl, actual⟩
    cases mode : observation.write
    · exact Or.inl ⟨mode, index, actual, rfl⟩
    · exact Or.inr ⟨mode, index, actual, rfl⟩
  approvedLength _ _ _ intended := intended = observation.intended

end CWE.SequentialBufferAccess
