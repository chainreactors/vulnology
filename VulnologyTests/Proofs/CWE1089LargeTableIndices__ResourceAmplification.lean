import Vulnology.CWE.CWE1089LargeTableIndices
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.CWE1089LargeTableIndices__ResourceAmplification

theorem case_1089_to_405_metered_work : (
open CWE in ∀ {I O R : Type} (table : TableIndices.Snapshot I) (policy : TableIndices.ApprovedThresholds)
    (maintenance : TableIndices.Snapshot I → O → Option (ResourceImpact R)) (o : O) (r : R)
    (work spent : Nat) (reachable gated : Prop),
  LargeDataTableWithExcessiveIndices table policy → maintenance table o = some ⟨r, .consumed, work⟩ →
  table.indices.length ≤ work → reachable → spent ≤ policy.maximumIndices → ¬ gated → AsymmetricResourceConsumption (ResourceExchange.observed maintenance table o ⟨r, .consumed, work⟩ policy.maximumIndices spent reachable gated)
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ ⟨_,_,_,_,over⟩ recorded cost induced cheap ungated => ResourceExchange.observed_amplifies recorded induced cost over cheap ungated

theorem case_1089_inducement_boundary : (
open CWE in ∀ {I O R : Type} (table : TableIndices.Snapshot I) (policy : TableIndices.ApprovedThresholds)
    (maintenance : TableIndices.Snapshot I → O → Option (ResourceImpact R)) (o : O) (r : R)
    (work spent : Nat) (reachable gated : Prop),
  LargeDataTableWithExcessiveIndices table policy → maintenance table o = none → ¬ AsymmetricResourceConsumption (ResourceExchange.observed maintenance table o ⟨r, .consumed, work⟩ policy.maximumIndices spent reachable gated)
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ missing => ResourceExchange.unobserved_excludes missing

end VulnologyTests.Proofs.CWE1089LargeTableIndices__ResourceAmplification
