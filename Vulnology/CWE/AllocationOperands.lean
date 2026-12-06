import Vulnology.CWE.CWE131BufferSize
import Vulnology.Theories.ObservedCall

namespace CWE.BufferSizeCalculation

/-- The allocator receives the actual buffer identifier and requested byte count
together. The host supplies the intended target and its independent minimum. -/
def forMinimum (calls : Request → List (Buffer × Nat)) (target : Request → Buffer)
    (needed : Request → Nat) : BufferSizeCalculation Request Buffer :=
  let allocated := fun request buffer amount =>
    ∃ bytes : Nat, (buffer, bytes) ∈ calls request ∧ amount = (bytes : Int)
  { calculation := {
      inScope := fun _ => True
      produced := fun r n => allocated r (target r) n
      correct := fun r n => (needed r : Int) ≤ n
      consumed := fun r n use => use = .resourceManagement ∧ allocated r (target r) n }
    target, needed, forAllocation := allocated, correctSufficient := fun _ _ h => h }

theorem insufficient_iff {calls : R → List (B × Nat)} {target : R → B} {needed : R → Nat} {r} :
    IncorrectBufferSize (forMinimum calls target needed) r ↔
      ∃ bytes, (target r, bytes) ∈ calls r ∧ bytes < needed r := by
  constructor
  · rintro ⟨_, _, _, ⟨bytes, atTarget, rfl⟩, wrong⟩
    change ¬ (needed r : Int) ≤ (bytes : Int) at wrong
    exact ⟨bytes, atTarget, by omega⟩
  · rintro ⟨bytes, atTarget, short⟩
    refine ⟨trivial, bytes, ⟨bytes, atTarget, rfl⟩, ⟨bytes, atTarget, rfl⟩, ?_⟩
    change ¬ (needed r : Int) ≤ (bytes : Int)
    omega

end CWE.BufferSizeCalculation
