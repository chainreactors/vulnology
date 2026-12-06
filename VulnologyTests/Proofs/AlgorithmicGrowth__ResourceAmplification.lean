import Vulnology.CWE.AlgorithmicGrowth
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.AlgorithmicGrowth__ResourceAmplification

theorem case_407_to_405_attributed_work : (
open CWE in ∀ {I : Type} (m : AlgorithmWork I) (p : GrowthRequirement) (e : PerformanceExposure I)
    (bound : Nat → Nat) (spent : I → Nat) (gate : I → Nat → Prop), InefficientAlgorithmicComplexity m p e → p.permits bound →
    (∀ i w, m.incurred i w → e.costlyBehavior i w → bound (m.size i) < w →
      e.inducible i w ∧ spent i ≤ bound (m.size i) ∧ ¬ gate i w) →
    ∃ i w, m.incurred i w ∧ e.costlyBehavior i w ∧ AsymmetricResourceConsumption (ResourceExchange.metered i ⟨(), .consumed, w⟩ (bound (m.size i)) (spent i) (e.inducible i w) (gate i w))
) :=
open CWE in fun m p e bound spent gate weak permitted exposed => by
  obtain ⟨i,w,ran,costly,over⟩ := weak.1 bound permitted
  obtain ⟨induced,cheap,ungated⟩ := exposed i w ran costly over
  exact ⟨i,w,ran,costly,(ResourceExchange.metered_iff ..).mpr ⟨induced,over,Nat.lt_of_le_of_lt cheap over,ungated⟩⟩

theorem case_407_balanced_work_boundary : (
open CWE in ∀ {I : Type} (m : AlgorithmWork I) (p : GrowthRequirement) (e : PerformanceExposure I)
    (bound : Nat → Nat) (spent : I → Nat) (gate : I → Nat → Prop), InefficientAlgorithmicComplexity m p e → ∀ i w, m.incurred i w → w ≤ spent i → ¬ AsymmetricResourceConsumption (ResourceExchange.metered i ⟨(), .consumed, w⟩ (bound (m.size i)) (spent i) (e.inducible i w) (gate i w))
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ paid => ResourceExchange.covered_excludes_amplification _ _ _ _ _ _ paid

end VulnologyTests.Proofs.AlgorithmicGrowth__ResourceAmplification
