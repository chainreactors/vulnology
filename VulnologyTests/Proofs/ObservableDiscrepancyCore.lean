import Vulnology.CWE.ObservableDiscrepancyCore

namespace VulnologyTests.Proofs.ObservableDiscrepancyCore

theorem observable_discrepancy_public_classification_excludes_sensitive_exposure : (
open CWE in ∀ {R I A O : Type} (m : ObservableDifference R I A O), ObservableDiscrepancy m →
  let classified := {m with content := {m.content with sensitive := fun _ => False}}
  ObservableDiscrepancy classified ∧ ∀ r, ¬ ExposureOfSensitiveInformation classified.exposure r
) :=
open CWE in fun m discrepancy => by
  refine ⟨discrepancy, ?_⟩
  rintro r ⟨_, _, _, content, _⟩
  exact content.2.2.2

theorem observable_discrepancy_at_most_one_component_per_run : (
open CWE in ∀ {R I A B C V : Type} (m : InternalBehaviorDifference R I A B C V),
  (∀ r, (m.components r).length ≤ 1) → ¬ ObservableInternalBehavioralDiscrepancy m
) :=
open CWE in fun m small => by
  rintro ⟨_, l, r, _, _, _, _, _, atLeastTwo, _⟩
  rcases atLeastTwo with h | h
  · exact (Nat.not_lt_of_ge (small l)) h
  · exact (Nat.not_lt_of_ge (small r)) h

end VulnologyTests.Proofs.ObservableDiscrepancyCore
