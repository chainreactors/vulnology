import Vulnology.CWE.ExcessiveMemorySize
import Vulnology.Theories.ObservedCall

namespace CWE.MemorySizeInput

/-- A direct replay records the singleton allocator call while varying only
the size field. Supply and trust refer to the selected request. The observed
result is independent of the call trace and absent when allocation fails. -/
def reservation (size : Nat) (outside : Prop) (calls : Nat → List (B × Nat))
    (completed : Option (B × Nat)) : MemorySizeInput Unit Unit B where
  supplied _ _ value := value = size
  untrusted _ _ := outside
  operandFrom _ value buffer bytes := calls value = [(buffer, bytes)] ∧
    ∃ other extent, calls other = [(buffer, extent)] ∧ extent ≠ bytes
  obtained _ buffer bytes := completed = some (buffer, bytes)

/-- A growing byte count witnesses a real dependence on the size field,
whereas changing only a buffer identifier or an admission flag cannot. -/
theorem footprint_iff (size : Nat) (outside : Prop) (calls : Nat → List (B × Nat))
    (completed : Option (B × Nat)) (buffer target : B) (bytes : Nat → Nat) (maximum : Nat)
    (trace : ∀ n, calls n = [(buffer, bytes n)]) (varies : bytes (size + 1) ≠ bytes size) :
    MemoryAllocationWithExcessiveSizeValue (reservation size outside calls completed) () target maximum ↔
      outside ∧ target = buffer ∧ completed = some (buffer, bytes size) ∧ maximum < bytes size := by
  constructor
  · rintro ⟨_, _, amount, rfl, external, ⟨selected, _⟩, done, excess⟩
    rw [trace] at selected
    cases selected
    exact ⟨external, rfl, done, excess⟩
  · rintro ⟨external, rfl, done, excess⟩
    exact ⟨(), size, bytes size, rfl, external, ⟨trace _, size + 1, bytes _, trace _, varies⟩, done, excess⟩

/-- A large fixed reservation is independent of the supplied size. -/
theorem constant (size : Nat) (outside : Prop) (fixed : List (B × Nat))
    (completed : Option (B × Nat)) (target : B) (maximum : Nat) :
    ¬ MemoryAllocationWithExcessiveSizeValue (reservation size outside (fun _ => fixed) completed) () target maximum := by
  rintro ⟨_, _, _, _, _, ⟨selected, _, _, other, different⟩, _, _⟩
  cases selected.symm.trans other
  exact different rfl

end CWE.MemorySizeInput
