import Vulnology.CWE.ReflectiveSelection

namespace VulnologyTests.Proofs.ReflectiveSelection

theorem case_470_control : (
open CWE CWE.ReflectiveSelection in ∀ p : Pair, p.controlled ↔ p.external = true ∧ p.comparison.isSome = true ∧ p.actual.isSome = true ∧ p.comparison ≠ p.actual
) :=
CWE.ReflectiveSelection.Pair.controlled_iff

theorem case_470_selection : (
open CWE CWE.ReflectiveSelection in ∀ p : Pair, p.weakness ↔ p.controlled ∧ p.reflective = true ∧ p.disallowed = true
) :=
CWE.ReflectiveSelection.Pair.weakness_iff

theorem case_470_checkpoint : (
open CWE CWE.ReflectiveSelection in ∀ {T P : Type} {e : Execution T (List P)} {t check} (required : T → P → Prop), (∀ path, e.reaches t path → check ∈ path) → ¬ e.missedCheckpoint required t check
) :=
@CWE.ReflectiveSelection.Execution.checked_paths

end VulnologyTests.Proofs.ReflectiveSelection
