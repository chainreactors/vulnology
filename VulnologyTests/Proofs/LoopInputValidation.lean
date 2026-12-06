import Vulnology.CWE.LoopInputValidation

namespace VulnologyTests.Proofs.LoopInputValidation

theorem case_606_incorrect_condition_check : (
open CWE in ∀ (I L : Type) (m : LoopInput I L) (i : I) (l : L), UncheckedInputForLoopCondition m i l ↔ m.controls i l ∧ (m.validation l).Applies i ∧ ((m.validation l).site.check i = none ∨ ∃ b, (m.validation l).site.check i = some b ∧ ¬ Decision.Agrees ((m.validation l).property i) b)
) :=
by
  intro I L m i l
  exact CWE.LoopInput.missing_or_wrong m i l

theorem case_606_same_quantity_property : (
open CWE in ∀ (I L Q : Type) (m : LoopInput I L) (i : I) (l : L) (q : ProjectedValidation I Q), q.site = (m.validation l).site → (q.valid (q.extract i) ↔ (m.validation l).property i) → UncheckedInputForLoopCondition m i l → ImproperQuantityValidation q i
) :=
by
  intro I L Q m i l q site property bad
  exact CWE.LoopInput.quantity_failure m i l q site property bad

theorem case_606_flag_other_quantity : (
open CWE in ∃ (m : LoopInput Bool Unit) (q : ProjectedValidation Bool Nat), UncheckedInputForLoopCondition m true () ∧ ¬ ImproperQuantityValidation q true
) :=
by exact CWE.LoopInput.flag_without_quantity_failure

end VulnologyTests.Proofs.LoopInputValidation
