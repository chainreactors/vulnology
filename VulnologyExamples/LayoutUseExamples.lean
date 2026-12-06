import Vulnology.CWE.LayoutInteraction
import Vulnology.CWE.LayoutIsolation

namespace CWE.LayoutExamples

/-- The record starts the field at byte 4, but the reader relies on offset 2. -/
def field : LayoutUse Nat := ⟨.memory, 4, (· = 2), True⟩

theorem wrong_offset : RelianceOnDataMemoryLayout field :=
  ⟨trivial, (by decide : (4 : Nat) ≠ 2)⟩

def internal : MachineFunctionIsolation Unit Unit Unit Unit Unit where
  used _ := True
  machineDependent _ := False
  details _ := ⟨fun _ _ => False, fun _ _ => False⟩
  forbidden _ _ _ := False
  reaches _ _ _ := True

theorem internal_error : RelianceOnDataMemoryLayout field ∧
    ¬ InsufficientEncapsulationOfMachineDependentFunctionality internal :=
  ⟨wrong_offset, fun ⟨_,_,dependent,_⟩ => dependent⟩

def separate : ComponentInteraction Unit Bool Unit where
  inScope _ := True
  integrates _ x y := x ≠ y
  independentlyCorrect _ x := x = true
  produces _ _ _ _ := True
  correct _ _ _ _ := False

theorem reader_already_incorrect : RelianceOnDataMemoryLayout field ∧ ¬ ImproperInteraction separate () := by
  refine ⟨wrong_offset, no_independently_correct_pair_excludes_435 (fun x y h pair => ?_)⟩
  exact h (pair.1.trans pair.2.symm)

end CWE.LayoutExamples
