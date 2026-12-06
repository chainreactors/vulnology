import Vulnology.CWE.CWE1038InsecureAutomatedOptimization
import Vulnology.CWE.CompilerBufferClearSource

namespace CWE.CompilerOptimizationEffects

open CompilerBufferClear.Source

/-- Pair the two physical values at every position in the same selected
buffer. A changed public byte alone is not a security-violating effect. -/
abbrev Effect := List (Int × Int)

def observed (input : Inventory) (policy : Approval) : Effect :=
  (before input policy).zip (after input policy)

def changed (effect : Effect) : Prop :=
  ∃ pair ∈ effect, pair.1 ≠ pair.2

def restoresSensitive (policy : Approval) (effect : Effect) : Prop :=
  ∃ pair ∈ effect, pair.1 = 0 ∧ pair.2 ∈ policy.sensitive_values

instance (effect : Effect) : Decidable (changed effect) := by
  unfold changed
  infer_instance

instance (policy : Approval) (effect : Effect) : Decidable (restoresSensitive policy effect) := by
  unfold restoresSensitive
  infer_instance

/-- No extra source interpreter or compiler invocation: this projection uses
the two existing complete, hash-bound source/LLVM overwrite footprints. -/
def model (input : Inventory) (policy : Approval) : AutomatedOptimization Unit Unit Effect Unit where
  uses _ _ := input.wellFormed policy
  optimizesCodeAutomatically _ := input.optimization = "O2"
  canProduce _ _ effect := effect = observed input policy
  unintended _ _ effect := changed effect
  intendedSecurityAssumption _ _ := policy.security_critical = true
  mayViolate _ effect _ := restoresSensitive policy effect

def Assessment (input : Inventory) (policy : Approval) : Prop :=
  input.wellFormed policy ∧ input.optimization = "O2" ∧
    changed (observed input policy) ∧ policy.security_critical = true ∧
    restoresSensitive policy (observed input policy)

instance (input : Inventory) (policy : Approval) : Decidable (Assessment input policy) := by
  unfold Assessment
  infer_instance

theorem assessment_iff (input : Inventory) (policy : Approval) :
    Assessment input policy ↔ InsecureAutomatedOptimization (model input policy) () := by
  constructor
  · rintro ⟨known, automatic, different, intended, violates⟩
    exact ⟨(), observed input policy, (), known, automatic, rfl, different, intended, violates⟩
  · rintro ⟨_, effect, _, known, automatic, produced, different, intended, violates⟩
    cases produced
    exact ⟨known, automatic, different, intended, violates⟩

instance (input : Inventory) (policy : Approval) :
    Decidable (InsecureAutomatedOptimization (model input policy) ()) :=
  decidable_of_iff (Assessment input policy) (assessment_iff input policy)

theorem changedProtection_with_restoredSensitive {input : Inventory} {policy : Approval}
    (weakness : CompilerOptimizationChangesProtection (CompilerBufferClear.Source.model input policy).toCompilerOptimization ())
    (restored : restoresSensitive policy (observed input policy)) :
    InsecureAutomatedOptimization (model input policy) () := by
  obtain ⟨_, known, automatic, ⟨intended, _⟩, _⟩ := weakness
  obtain ⟨pair, member, cleared, sensitive⟩ := restored
  have positive : 0 < pair.2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, values⟩ := known
    exact (values pair.2 sensitive).1
  exact (assessment_iff input policy).mp
    ⟨known, automatic, ⟨pair, member, by omega⟩, intended, ⟨pair, member, cleared, sensitive⟩⟩

/-- An actual CWE-14 witness supplies a security-violating restored byte.
The implication uses the shared memory operation and the independently bound
sensitivity policy, not the catalogue edge from CWE-733 to CWE-1038. -/
theorem removed_sensitive_clear_implies_1038 {input : Inventory} {policy : Approval}
    (weakness : CompilerRemovesBufferClear (CompilerBufferClear.Source.model input policy) ()) :
    InsecureAutomatedOptimization (model input policy) () := by
  have changed := compilerBufferClear_implies_733 weakness
  obtain ⟨_, _, ⟨present, absent⟩, _, ⟨_, untouched⟩⟩ := weakness
  obtain ⟨word, selected, member⟩ := present
  have erased := MemoryClearing.erased_member_has_cleared_pair 0
    (fun value => value ∈ policy.sensitive_values) input.source_clear_count policy.boundary_words
    ⟨word, member, selected⟩ (fun value member selected => absent ⟨value, selected, member⟩)
  obtain ⟨pair, member, zero, selected⟩ := erased
  have actual : pair ∈ observed input policy := by
    simpa only [observed, untouched, before] using member
  exact changedProtection_with_restoredSensitive changed ⟨pair, actual, zero, selected⟩

end CWE.CompilerOptimizationEffects
