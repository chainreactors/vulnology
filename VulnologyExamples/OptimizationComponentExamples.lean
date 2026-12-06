import Vulnology.CWE.OptimizationComponentInteraction
import VulnologyExamples.AutomatedOptimizationExamples

namespace CWE.OptimizationInteraction.Examples

open AutomatedOptimizationExamples

abbrev program : List Nat := [7, 7]
abbrev rewritten := DataTransform.eraseFirst [7] program

def composition (recorded : Option (List Nat)) (localBudget required : Nat) :
    Composition Unit Unit Unit (List Nat) Unit where
  inScope _ := True
  connected _ _ _ := True
  optimizerConforms _ _ := rewritten = [7]
  consumerConforms _ _ := (program.filter (fun event => event == 7)).length = localBudget
  observed _ _ _ effect := recorded = some effect
  required _ _ _ := True
  preserves _ effect _ := (effect.filter (fun event => event == 7)).length ≥ required

theorem observedLoss : ImproperInteraction (composition (some rewritten) 2 2).interaction () := by
  apply optimizationBreaksIntegratedContract non_compiler_audit_rewrite trivial
  · intro mechanism effect assumption _ _ produced _ _ _
    change effect = rewritten at produced
    subst effect
    exact ⟨(), trivial, rfl, rfl, rfl, trivial⟩
  · intro mechanism consumer effect assumption _ violation preserved
    exact (Nat.not_le_of_gt violation.2) preserved

theorem noObservedEffect : ¬ ImproperInteraction (composition none 2 2).interaction () := by
  apply correct_integrations_exclude_435
  intro left right effect _ produced
  cases left <;> cases right <;> cases produced

theorem consumerAlreadyIncorrect : ¬ ImproperInteraction (composition (some rewritten) 3 2).interaction () := by
  apply no_independently_correct_pair_excludes_435
  intro left right connected pair
  cases left <;> cases right <;> first | exact connected | exact (by decide : ¬ (2 = 3)) pair.2

theorem integratedContractSatisfied : ¬ ImproperInteraction (composition (some rewritten) 2 1).interaction () := by
  apply correct_integrations_exclude_435
  intro left right effect connected produced
  cases left <;> cases right <;> try exact False.elim connected
  have same : rewritten = effect := Option.some.inj produced
  subst effect
  intro _ _
  exact (by decide : 1 ≤ (rewritten.filter (fun event => event == 7)).length)

end CWE.OptimizationInteraction.Examples
