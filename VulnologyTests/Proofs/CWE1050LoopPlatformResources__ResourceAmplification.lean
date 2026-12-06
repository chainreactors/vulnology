import Vulnology.CWE.CWE1050LoopPlatformResources
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.CWE1050LoopPlatformResources__ResourceAmplification

theorem case_1050_to_405_attributed_work : (
open CWE in ∀ {L E O R : Type} (p : LoopPlatform.Program L E O R)
    (charge : L × E × O → R → Option (ResourceImpact R)) (iterations : L → Nat)
    (limit spent : Nat) (reachable gate : L × E × O → Prop), ExcessivePlatformResourceConsumptionWithinLoop p → spent ≤ limit →
    (∀ l part element start stop r, p.contains l part element → p.starts element start →
      LoopPlatform.Reaches p.calls start stop → p.consumes stop r →
      ∃ w, charge (l,element,stop) r = some ⟨r, .consumed, w⟩ ∧
        limit < iterations l ∧ iterations l ≤ w ∧ reachable (l,element,stop) ∧ ¬ gate (l,element,stop)) →
    ∃ l part element start stop r w, p.contains l part element ∧ p.starts element start ∧
      LoopPlatform.Reaches p.calls start stop ∧ p.consumes stop r ∧ AsymmetricResourceConsumption (ResourceExchange.observed charge (l,element,stop) r ⟨r, .consumed, w⟩ limit spent (reachable (l,element,stop)) (gate (l,element,stop)))
) :=
open CWE in fun p charge iterations limit spent reachable gate ⟨l,part,element,start,stop,r,inside,entry,path,uses⟩ cheap measured => by
  obtain ⟨w,recorded,over,cost,induced,ungated⟩ := measured l part element start stop r inside entry path uses
  exact ⟨l,part,element,start,stop,r,w,inside,entry,path,uses,ResourceExchange.observed_amplifies recorded induced cost over cheap ungated⟩

theorem case_1050_balanced_work_boundary : (
open CWE in ∀ {L E O R : Type} (p : LoopPlatform.Program L E O R)
    (charge : L × E × O → R → Option (ResourceImpact R))
    (limit spent : Nat) (reachable gate : L × E × O → Prop), ExcessivePlatformResourceConsumptionWithinLoop p → ∀ l element stop r w, w ≤ spent → ¬ AsymmetricResourceConsumption (ResourceExchange.observed charge (l,element,stop) r ⟨r, .consumed, w⟩ limit spent (reachable (l,element,stop)) (gate (l,element,stop)))
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ _ _ paid => ResourceExchange.covered_excludes_amplification _ _ _ _ _ _ paid

end VulnologyTests.Proofs.CWE1050LoopPlatformResources__ResourceAmplification
