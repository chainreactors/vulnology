import Vulnology.CWE.StagedAmplification

namespace VulnologyTests.Proofs.StagedAmplification

theorem case_405_bounded_additional_work : (
open CWE in open StagedAmplification in ∀ {K : Type} (enabled passed : Bool) (p : K) (a : Option K) (limit spent : Nat) (reachable gated : Prop), AsymmetricResourceConsumption (exchange (stages enabled passed p a) limit spent reachable gated) ↔ enabled = true ∧ passed = true ∧ a.isSome = true ∧ reachable ∧ limit = 0 ∧ spent = 0 ∧ ¬ gated
) :=
@CWE.StagedAmplification.exchange_stages

theorem case_408_staged_clearance_order : (
open CWE in open StagedAmplification in ∀ {K : Type} (enabled passed : Bool) (p : K) (a : Option K) (qualifies : K → Prop) (legitimate expensive : Prop), EarlyAmplification (admission (stages enabled passed p a) passed qualifies legitimate expensive) ↔ enabled = true ∧ passed = true ∧ a.isSome = true ∧ legitimate ∧ expensive ∧ ¬ qualifies p
) :=
@CWE.StagedAmplification.admission_stages

end VulnologyTests.Proofs.StagedAmplification
