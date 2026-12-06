import Vulnology.CWE.DivisionCalculation

namespace VulnologyTests.Proofs.DivisionCalculation

theorem case_369_used_zero_result_parent : (
open CWE in ∀ {N V : Type} {c : Division.Call N V} {zero : N → Prop} {correct : V → Prop} {used : V → SensitiveUse → Prop} {v use}, DivideByZero (c.operation zero) () → c.returned = some v → (zero c.operands.2 → ¬ correct v) → used v use → IncorrectCalculation (c.calculation correct used) ()
) :=
@CWE.Division.Call.wrong_result_used

theorem case_369_no_quotient_result : (
open CWE in ∀ {N V : Type} {c : Division.Call N V} {correct : V → Prop} {used : V → SensitiveUse → Prop}, c.returned = none → ¬ IncorrectCalculation (c.calculation correct used) ()
) :=
@CWE.Division.Call.no_result_excludes

end VulnologyTests.Proofs.DivisionCalculation
