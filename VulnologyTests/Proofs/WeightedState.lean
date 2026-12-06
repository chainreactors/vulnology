import Vulnology.CWE.WeightedState

namespace VulnologyTests.Proofs.WeightedState

theorem case_341_joint_mass : (
open CWE StatePrediction FiniteRandomness in ∀ {O V : Type} [DecidableEq V] (v : V) (groups : List (O × Law V)), mass v (pooled groups) = (groups.map fun g => mass v g.2.tickets).sum
) :=
@CWE.StatePrediction.pooled_mass

end VulnologyTests.Proofs.WeightedState
