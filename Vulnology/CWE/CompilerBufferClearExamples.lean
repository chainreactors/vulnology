import Vulnology.CWE.CompilerBufferClearSource

namespace CWE.CompilerBufferClear.Examples

open Source

def removed : Inventory :=
  ⟨"witness-compiler-buffer-clear/1", "source", "ir", "compiler", "probe",
    "x86_64-unknown-linux-gnu", "O2", 4, 4, 0, false, false⟩
def approved : Approval :=
  ⟨"witness-buffer-clear-approval/1", "source", "probe", true, [7], [7, 7, 7, 7]⟩
def retained : Inventory := {removed with target_clear_count := 4}
def partiallyRetained : Inventory := {removed with target_clear_count := 2}
def incomplete : Inventory := {removed with source_clear_count := 2}
def readAgain : Inventory := {retained with source_reads_after := true, target_reads_after := true}
def absent : Inventory := {removed with source_clear_count := 0}

theorem removed_clear : CompilerRemovesBufferClear (model removed approved) () := by decide
theorem refines_parent : CompilerOptimizationChangesProtection (model removed approved).toCompilerOptimization () :=
  compilerBufferClear_implies_733 removed_clear

/-- A different security mechanism can inhabit the same parent without a
buffer model. No assumption about disclosures, exploits or memory is added. -/
def changedCheck : CompilerOptimization Unit Unit :=
  ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ => True⟩
theorem non_buffer_protection : CompilerOptimizationChangesProtection changedCheck () :=
  ⟨(), trivial, trivial, trivial, trivial⟩

def noCompilation : CompilerOptimization Unit Unit := {changedCheck with compiled := fun _ => False}
def manualEdit : CompilerOptimization Unit Unit := {changedCheck with optimizes := fun _ => False}
theorem no_compilation : ¬ CompilerOptimizationChangesProtection noCompilation () := by
  rintro ⟨_, impossible, _⟩
  exact impossible
theorem manual_edit : ¬ CompilerOptimizationChangesProtection manualEdit () := by
  rintro ⟨_, _, impossible, _⟩
  exact impossible

end CWE.CompilerBufferClear.Examples
