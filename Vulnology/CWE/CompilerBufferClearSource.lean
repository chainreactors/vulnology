import Vulnology.Theories.Material
import Vulnology.CWE.CWE14CompilerBufferClear
import Vulnology.Theories.MemoryClearing

namespace CWE.CompilerBufferClear.Source

/-- Complete, strictly parsed source and LLVM store footprints. Counts denote
contiguous zeroed prefixes, never estimated counts of arbitrary instructions. -/
structure Inventory where
  format : String
  source_sha256 : String
  ir_sha256 : String
  compiler_sha256 : String
  function : String
  target : String
  optimization : String
  extent : Nat
  source_clear_count : Nat
  target_clear_count : Nat
  source_reads_after : Bool
  target_reads_after : Bool
  deriving Lean.FromJson

/-- Independently supplied security intent and memory at the return from the
external observer. The compiler cannot establish these application facts. -/
structure Approval where
  format : String
  source_sha256 : String
  function : String
  security_critical : Bool
  sensitive_values : List Int
  boundary_words : List Int
  deriving Lean.FromJson

def Inventory.wellFormed (input : Inventory) (policy : Approval) : Prop :=
  input.format = "witness-compiler-buffer-clear/1" ∧
    input.target = "x86_64-unknown-linux-gnu" ∧ input.optimization = "O2" ∧
    0 < input.extent ∧ input.extent ≤ 16 ∧
    input.source_clear_count ≤ input.extent ∧ input.target_clear_count ≤ input.extent ∧
    input.source_reads_after = input.target_reads_after ∧
    policy.format = "witness-buffer-clear-approval/1" ∧
    policy.source_sha256 = input.source_sha256 ∧ policy.function = input.function ∧
    policy.boundary_words.length = input.extent ∧
    (∀ word ∈ policy.boundary_words, 0 ≤ word ∧ word < 256) ∧
    (∀ word ∈ policy.sensitive_values, 0 < word ∧ word < 256)

instance (input : Inventory) (policy : Approval) : Decidable (input.wellFormed policy) := by
  unfold Inventory.wellFormed
  infer_instance

/-- Reuse the existing memory-clearing operation; source and target have the
same incoming physical bytes. A lifetime-end marker is not a memory write. -/
def before (input : Inventory) (policy : Approval) : List Int :=
  MemoryClearing.clearPrefix 0 input.source_clear_count policy.boundary_words

def after (input : Inventory) (policy : Approval) : List Int :=
  MemoryClearing.clearPrefix 0 input.target_clear_count policy.boundary_words

def sensitive (policy : Approval) (words : List Int) : Prop :=
  ∃ word ∈ policy.sensitive_values, word ∈ words

instance (policy : Approval) (words : List Int) : Decidable (sensitive policy words) := by
  unfold sensitive
  infer_instance

def model (input : Inventory) (policy : Approval) : BufferClearOptimization Unit Unit where
  compiled _ := input.wellFormed policy
  optimizes _ := input.optimization = "O2"
  protection _ _ := policy.security_critical = true ∧ 0 < input.source_clear_count
  altersProtection _ _ := input.source_clear_count ≠ input.target_clear_count
  sourceClearsSensitive _ _ := sensitive policy policy.boundary_words ∧ ¬ sensitive policy (before input policy)
  unreadAfterClear _ _ := input.source_reads_after = false
  targetLeavesUntouched _ _ := input.target_clear_count = 0 ∧ after input policy = policy.boundary_words

instance (input : Inventory) (policy : Approval) :
    Decidable (CompilerOptimizationChangesProtection (model input policy).toCompilerOptimization ()) := by
  unfold CompilerOptimizationChangesProtection CompilerOptimization.changedProtection model
  dsimp only
  exact decidable_of_iff' _ (exists_const Unit)

instance (input : Inventory) (policy : Approval) :
    Decidable (CompilerRemovesBufferClear (model input policy) ()) := by
  unfold CompilerRemovesBufferClear CompilerOptimization.changedProtection model
  dsimp only
  exact decidable_of_iff' _ (exists_const Unit)

/-- No new physical overwrite means every incoming byte remains; the result
does not depend on the sample secret chosen by a mapping. -/
theorem noStores_preserves_all_bytes {input : Inventory} (noneWritten : input.target_clear_count = 0)
    (policy : Approval) : after input policy = policy.boundary_words := by
  simp only [after, noneWritten, MemoryClearing.clearPrefix_zero]

theorem unchanged_clear_excludes_733 {input : Inventory} {policy : Approval}
    (same : input.source_clear_count = input.target_clear_count) :
    ¬ CompilerOptimizationChangesProtection (model input policy).toCompilerOptimization () := by
  rintro ⟨_, _, _, _, changed⟩
  exact changed same

end CWE.CompilerBufferClear.Source
