import Vulnology.CWE.ShortCircuit

namespace VulnologyTests.Proofs.ShortCircuit

theorem case_768_reachable_effect : (
open CWE CWE.ShortCircuit in ∀ b : Observation, b.meaning ↔ ∃ t ∈ b.trials, t.rightValue.isSome = true ∧ t.rightChanged = true
) :=
CWE.ShortCircuit.Observation.meaning_iff

end VulnologyTests.Proofs.ShortCircuit
