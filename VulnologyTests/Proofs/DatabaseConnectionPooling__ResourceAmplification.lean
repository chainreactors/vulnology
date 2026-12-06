import Vulnology.CWE.DatabaseConnectionPooling
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.DatabaseConnectionPooling__ResourceAmplification

theorem case_1072_to_405_attributed_work : (
open CWE in ∀ {R H : Type} (xs : List (DatabaseConnection.Access R H)) (r : R)
    (opens : List (DatabaseConnection.Access R H) → DatabaseConnection.Access R H → Option (ResourceImpact R))
    (floor limit spent : Nat) (reachable gate : DatabaseConnection.Access R H → Prop), DatabaseAccessWithoutConnectionPooling xs r → limit < floor → spent ≤ limit →
    (∀ a ∈ xs, a.resource = r → a.route.withoutPool = true →
      ∃ w, opens xs a = some ⟨r, .consumed, w⟩ ∧ floor ≤ w ∧ reachable a ∧ ¬ gate a) →
    ∃ a ∈ xs, a.resource = r ∧ a.route.withoutPool = true ∧ ∃ w, AsymmetricResourceConsumption (ResourceExchange.observed opens xs a ⟨r, .consumed, w⟩ limit spent (reachable a) (gate a))
) :=
open CWE in fun xs r opens floor limit spent reachable gate ⟨a,mem,same,route⟩ over cheap attributed => by
  obtain ⟨w,recorded,cost,induced,ungated⟩ := attributed a mem same route
  exact ⟨a,mem,same,route,w,ResourceExchange.observed_amplifies recorded induced cost over cheap ungated⟩

theorem case_1072_balanced_work_boundary : (
open CWE in ∀ {R H : Type} (xs : List (DatabaseConnection.Access R H)) (r : R)
    (opens : List (DatabaseConnection.Access R H) → DatabaseConnection.Access R H → Option (ResourceImpact R))
    (limit spent : Nat) (reachable gate : DatabaseConnection.Access R H → Prop), DatabaseAccessWithoutConnectionPooling xs r → ∀ a ∈ xs, a.resource = r → ∀ w, w ≤ spent → ¬ AsymmetricResourceConsumption (ResourceExchange.observed opens xs a ⟨r, .consumed, w⟩ limit spent (reachable a) (gate a))
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ _ _ paid => ResourceExchange.covered_excludes_amplification _ _ _ _ _ _ paid

end VulnologyTests.Proofs.DatabaseConnectionPooling__ResourceAmplification
