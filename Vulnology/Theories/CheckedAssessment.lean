namespace CheckedAssessment

variable {Error : Type u} {Evidence : Type v}

/-- Lift an independently proved checker interpretation through evidence
inspection. Neither a positive nor a negative result can bypass inspection. -/
theorem positive_iff (inspection : Except Error Evidence) (check : Evidence → Bool)
    (meaning : Evidence → Prop) (correct : ∀ evidence, check evidence = true ↔ meaning evidence) :
    inspection.map check = .ok true ↔ ∃ evidence, inspection = .ok evidence ∧ meaning evidence := by
  cases inspection <;> simp [Except.map, correct]

theorem negative_iff (inspection : Except Error Evidence) (check : Evidence → Bool)
    (meaning : Evidence → Prop) (correct : ∀ evidence, check evidence = true ↔ meaning evidence) :
    inspection.map check = .ok false ↔ ∃ evidence, inspection = .ok evidence ∧ ¬ meaning evidence := by
  cases inspection <;> simp [Except.map, ← correct]

/-- Mapping a successful observation cannot introduce, erase or replace an
inspection failure. The original domain error remains available to auditing. -/
theorem error_iff (inspection : Except Error Evidence) (check : Evidence → Bool) (reason : Error) :
    inspection.map check = .error reason ↔ inspection = .error reason := by
  cases inspection <;> simp [Except.map]

end CheckedAssessment
