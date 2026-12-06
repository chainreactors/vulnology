import Vulnology.CWE.PathOutputBuffer

namespace CWE.PathOutput.Examples

def call (ok : Bool) : FunctionUse Unit Unit Unit Unit Bool where
  contract := ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ _ result => result = ok,
               fun _ _ _ _ => True⟩
  inScope _ := True
  invokes _ _ _ _ result := result = ok

/-- An ABI with an approved maximum and a concrete caller-owned array.
All admitted output lengths are bounded; the maximum itself is admitted. -/
def buffers (capacity maximum : Nat) : Buffers Unit Unit Unit :=
  ⟨fun _ => True, fun _ _ => some (), fun _ _ => capacity, fun _ _ n => n ≤ maximum⟩

theorem exact_size (ok : Bool) (capacity maximum : Nat) :
    PathManipulationWithoutMaximumBuffer (call ok) (buffers capacity maximum) () ↔ capacity < maximum := by
  constructor
  · rintro ⟨_, _, _, _, _, _, n, size, less⟩
    exact Nat.lt_of_lt_of_le less size
  · intro short
    exact ⟨trivial, (), ⟨(), (), ok, rfl, trivial, trivial, rfl⟩, trivial, (), rfl,
      maximum, Nat.le_refl _, short⟩

def noWrites : BufferAccess Unit Unit :=
  ⟨fun _ => True, fun _ => 3, fun _ _ _ => False, fun _ _ _ => False⟩

def noValidation : ValidationSite Unit :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => none⟩

theorem refused : PathManipulationWithoutMaximumBuffer (call false) (buffers 3 4) () ∧
    ¬ OutOfBoundsWrite noWrites () ∧ ¬ UseOfPotentiallyDangerousFunction (call false) () ∧
    ¬ ImproperInputValidation (validation (call false) (buffers 3 4) noValidation) () := by
  refine ⟨(exact_size _ _ _).mpr (by decide), ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, wrote, _⟩
    exact wrote
  · rintro ⟨_, _, _, _, _, _, _, _, _, failed⟩
    exact failed.2 trivial
  · exact fun h => h.1.2.2

end CWE.PathOutput.Examples
