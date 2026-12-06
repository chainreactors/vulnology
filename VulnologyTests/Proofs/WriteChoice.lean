import Vulnology.CWE.WriteChoice

namespace VulnologyTests.Proofs.WriteChoice

theorem case_123_one_unavailable_pair : (
open CWE CWE.WriteChoice in ∀ {S A C D V : Type} {m : WriteChoice S A C D V} {s a}, ∀ d v, (¬ m.CanStore s a d v) → ¬ WriteWhatWhereCondition m s a
) :=
CWE.WriteChoice.excluded_pair

theorem case_123_fixed_value : (
open CWE CWE.WriteChoice in ∀ {S A C D V : Type} {m : WriteChoice S A C D V} {s a}, ∀ (d : D) {written other : V}, other ≠ written → (∀ c v, m.available s a c → m.establishes s c d v → v = written) → ¬ WriteWhatWhereCondition m s a
) :=
CWE.WriteChoice.fixed_value

theorem case_123_separate_projections : (
open CWE CWE.WriteChoice in ∀ {S A C D V : Type} {m : WriteChoice S A C D V} {s a}, (∀ d, ∃ v, m.CanStore s a d v) → (∀ v, ∃ d, m.CanStore s a d v) → ∀ {d v}, (¬ m.CanStore s a d v) → (∀ d, ∃ v, m.CanStore s a d v) ∧ (∀ v, ∃ d, m.CanStore s a d v) ∧ ¬ WriteWhatWhereCondition m s a
) :=
CWE.WriteChoice.projections_do_not_suffice

end VulnologyTests.Proofs.WriteChoice
