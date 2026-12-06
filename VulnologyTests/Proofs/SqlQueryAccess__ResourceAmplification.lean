import Vulnology.CWE.SqlQueryAccess
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.SqlQueryAccess__ResourceAmplification

theorem case_1094_to_405_metered_work : (
open CWE in ∀ (p : SQLQuery.Access → Prop) (rules : SQLQuery.RangeThresholds) (ceiling investment : Nat) (inducible gate : SQLQuery.Access → Prop), ExcessiveIndexRangeScan p rules → ceiling < rules.minimumRangeRows → investment ≤ ceiling → (∀ a, p a → a.wideRange rules → inducible a ∧ ¬ gate a) → ∃ a, p a ∧ a.wideRange rules ∧ AsymmetricResourceConsumption (ResourceExchange.metered a ⟨(), .consumed, a.visitedRows⟩ ceiling investment (inducible a) (gate a))
) :=
open CWE in fun _ _ _ _ _ _ ⟨a,allowed,wide⟩ lower cheap exposed => by
  have over := Nat.lt_of_lt_of_le lower wide.2.2
  obtain ⟨induced,withoutGate⟩ := exposed a allowed wide
  exact ⟨a, allowed, wide, (ResourceExchange.metered_iff ..).mpr ⟨induced, over, Nat.lt_of_le_of_lt cheap over, withoutGate⟩⟩

theorem case_1094_inducement_boundary : (
open CWE in ∀ (p : SQLQuery.Access → Prop) (rules : SQLQuery.RangeThresholds) (ceiling investment : Nat) (inducible gate : SQLQuery.Access → Prop), ExcessiveIndexRangeScan p rules → ∀ a, p a → a.wideRange rules → a.visitedRows ≤ investment → ¬ AsymmetricResourceConsumption (ResourceExchange.metered a ⟨(), .consumed, a.visitedRows⟩ ceiling investment (inducible a) (gate a))
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ paid => ResourceExchange.covered_excludes_amplification _ _ _ _ _ _ paid

end VulnologyTests.Proofs.SqlQueryAccess__ResourceAmplification
