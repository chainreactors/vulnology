import Vulnology.CWE.DataRepresentation

namespace VulnologyTests.Proofs.DataRepresentation

theorem case_1093_distinct_feasible_alternative : (
open CWE in ∀ {L : Type} {d : DataRepresentation L} {current : L}, ExcessivelyComplexDataRepresentation d current → ∃ a, a ≠ current ∧ d.available a ∧ d.preserves current a ∧ d.simpler a current
) :=
@CWE.DataRepresentation.distinct_alternative

theorem case_1093_minimal_in_context : (
open CWE in ∀ {L : Type} {d : DataRepresentation L} {current : L}, (∀ a, d.available a → d.preserves current a → ¬ d.simpler a current) → ¬ ExcessivelyComplexDataRepresentation d current
) :=
@CWE.DataRepresentation.no_simpler

theorem case_1093_no_feasible_simplification : (
open CWE in ∀ {L : Type} (used available : L → Prop) (preserves : L → L → Prop)
    (measure : L → Option Nat) (current : L),
  (∀ a, available a → preserves current a → measure a = measure current) →
  ¬ ExcessivelyComplexDataRepresentation (DataRepresentation.measured used available preserves measure) current
) :=
open CWE in fun used available preserves measure current equal => DataRepresentation.no_simpler (by
  rintro a feasible same ⟨low, high, alternative, original, less⟩
  rw [equal a feasible same, original] at alternative
  cases alternative
  exact (Nat.lt_irrefl _) less)

end VulnologyTests.Proofs.DataRepresentation
