import Vulnology.Mod.StringLengthSource

namespace CWE.StringLengthSource

open UnicodeStringLength

/-- A subsequent consumer belongs to this returned value at the inspected
occurrence. This bridge leaves downstream consumption as independent evidence. -/
theorem assessed_parent_iff {report input approval environment o}
    (actual : inspect report input approval environment = .ok o) (used : Nat → SensitiveUse → Prop) :
    IncorrectCalculation (o.model used).calculation () ↔
      assess report input approval environment = .ok true ∧ ∃ purpose, used o.result purpose := by
  simp [IncorrectCalculation, StringLengthCalculation.calculation, Observation.model,
    Calculation.reindex, assess, actual, Except.map, Observation.violated]

theorem assessed_negative_iff {report input approval environment o}
    (actual : inspect report input approval environment = .ok o) :
    assess report input approval environment = .ok false ↔
      ∀ used, ¬ IncorrectMultibyteStringLength (o.model used) () := by
  simp only [assess, actual, Except.map, Except.ok.injEq]
  constructor
  · intro negative used wrong
    have positive := (o.violated_iff used).mpr wrong
    simp [negative] at positive
  · intro absent
    cases verdict : o.violated with
    | false => rfl
    | true => exact False.elim (absent (fun _ _ => False) ((o.violated_iff _).mp verdict))

end CWE.StringLengthSource
