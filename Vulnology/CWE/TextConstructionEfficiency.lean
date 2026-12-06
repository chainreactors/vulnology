import Vulnology.CWE.CWE1046ImmutableTextConcatenation
import Vulnology.CWE.CWE1176InefficientCpuComputation

namespace CWE.TextConstruction

/-- Select the expression actually used by this algorithm on this workload.
For a performed immutable concatenation the remaining obligation is precisely
a suitable alternative with a strictly lower comparable CPU cost. -/
theorem inefficient_concat_iff (expression : W → A → TextConstruction) (c : CPUComputation W A)
    (w : W) (a : A) (executed : c.performed w a) :
    (CreationOfImmutableTextUsingConcatenation (expression w a) ∧ InefficientCPUComputation c w a) ↔
      (CreationOfImmutableTextUsingConcatenation (expression w a) ∧ ∃ b, c.Improvement w a b) :=
  and_congr_right' (c.inefficient_iff_of_performed executed)

/-- A single available implementation can create concatenated text without
admitting any strictly cheaper implementation for the same workload. -/
theorem concat_without_improvement :
    let c : CPUComputation Unit Unit := ⟨fun _ _ => True, fun _ _ => True,
      fun _ _ => True, fun _ _ => 1⟩
    CreationOfImmutableTextUsingConcatenation ⟨.concatenate, true⟩ ∧
      ¬ InefficientCPUComputation c () () := by
  intro c
  refine ⟨by decide, ?_⟩
  rintro ⟨_, ⟨⟩, improved⟩
  exact c.no_self_improvement () () improved

end CWE.TextConstruction
