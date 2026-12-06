import Vulnology.CWE.CWE1176InefficientCpuComputation
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.CWE1176InefficientCpuComputation__ResourceAmplification

theorem case_1176_to_405_metered_work : (
open CWE in ∀ {W A : Type} (m : CPUComputation W A) (w : W) (a : A) (limit investment : Nat) (reachable gated : Prop), InefficientCPUComputation m w a → (∀ alt, m.Improvement w a alt → limit ≤ m.cpuWork w alt) → reachable → investment ≤ limit → ¬ gated → AsymmetricResourceConsumption (ResourceExchange.metered w ⟨(), .consumed, m.cpuWork w a⟩ limit investment reachable gated)
) :=
open CWE in fun m w a limit investment reachable gated ⟨_,alt,better⟩ price induced paid openGate =>
 (ResourceExchange.metered_iff ..).mpr ⟨induced, Nat.lt_of_le_of_lt (price alt better) better.2.2,
 Nat.lt_of_le_of_lt (Nat.le_trans paid (price alt better)) better.2.2, openGate⟩

theorem case_1176_inducement_boundary : (
open CWE in ∀ {W A : Type} (m : CPUComputation W A) (w : W) (a : A) (limit investment : Nat) (reachable gated : Prop), InefficientCPUComputation m w a → m.cpuWork w a ≤ investment → ¬ AsymmetricResourceConsumption (ResourceExchange.metered w ⟨(), .consumed, m.cpuWork w a⟩ limit investment reachable gated)
) :=
open CWE in fun _ _ _ _ _ _ _ _ paid => ResourceExchange.covered_excludes_amplification _ _ _ _ _ _ paid

end VulnologyTests.Proofs.CWE1176InefficientCpuComputation__ResourceAmplification
