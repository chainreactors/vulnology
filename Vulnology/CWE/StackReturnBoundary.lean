import Vulnology.CWE.StackReturn
import Vulnology.Mod.PointerHistory

namespace CWE.FrameReturn.Examples
open ResourceTrace

/-- The returned object's lifetime ends. A later object may occupy the same
location even when the caller ignores the pointer throughout. -/
def records : List Record := [.allocate 0 8, .endLifetime 0, .expire 0, .allocate 1 8]

def callee : FrameReturn Unit Nat Nat :=
  ⟨fun _ pointer => pointer = 8, fun pointer object => pointer = 8 ∧ object = 0, fun _ object => object = 0⟩

theorem returns_local : ReturnOfStackVariableAddress callee () := ⟨8,0,rfl,⟨rfl,rfl⟩,rfl⟩

theorem ignored_reuse :
    ReturnOfStackVariableAddress callee () ∧ (history records).lifetimeEnded 0 ⟨1,by decide⟩ ∧
    recordAt records ⟨3,by decide⟩ = .allocate 1 8 ∧
    ¬ OperationAfterRelease (history records) 0 ⟨3,by decide⟩ ∧
    ¬ ExpiredPointerDereference (pointers records) 0 ⟨3,by decide⟩ := by
  refine ⟨returns_local, rfl, rfl, fun h => Bool.noConfusion h.2.1, ?_⟩
  rintro ⟨_,⟨address,impossible⟩,_,_⟩
  cases impossible

end CWE.FrameReturn.Examples
