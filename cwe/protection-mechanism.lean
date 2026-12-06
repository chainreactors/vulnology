namespace CWE

/-- A defense obligation is scoped to a path and a directed threat.
A control can denote a complete combination of cooperating mechanisms.
The deployment identifies every admissible defense, including alternatives. -/
structure Protection (Path Threat Control : Type) where
  required : Path → Threat → Prop
  definedFor : Control → Threat → Prop
  applied : Control → Path → Prop
  sufficient : Control → Path → Threat → Prop

def Protection.Covered (m : Protection P T C) (p : P) (t : T) : Prop :=
  ∃ c, m.definedFor c t ∧ m.applied c p ∧ m.sufficient c p t

def ProtectionMechanismFailure (m : Protection P T C) (p : P) (t : T) : Prop :=
  m.required p t ∧ ¬ m.Covered p t

namespace Protection

variable {m : Protection P T C} {p : P} {t : T}

theorem failure_of_unmet_requirement {requirement : Prop} (needed : m.required p t)
    (effective : ∀ c, m.definedFor c t → m.applied c p → m.sufficient c p t → requirement)
    (unmet : ¬ requirement) : ProtectionMechanismFailure m p t := by
  refine ⟨needed, ?_⟩
  rintro ⟨control, defined, applied, sufficient⟩
  exact unmet (effective control defined applied sufficient)

theorem missing (needed : m.required p t) (absent : ∀ c, ¬ m.definedFor c t) :
    ProtectionMechanismFailure m p t :=
  ⟨needed, fun ⟨c, defined, _⟩ => absent c defined⟩

/-- Even a control which works for one intended threat can leave a different
intended threat uncovered. Every applied candidate on this path is considered. -/
theorem insufficient (needed : m.required p t) (attempt : ∃ c, m.definedFor c t ∧ m.applied c p)
    (shortfall : ∀ c, m.definedFor c t → m.applied c p → ¬ m.sufficient c p t) :
    (∃ c, m.definedFor c t ∧ m.applied c p) ∧ ProtectionMechanismFailure m p t :=
  ⟨attempt, needed, fun ⟨c, defined, used, adequate⟩ => shortfall c defined used adequate⟩

/-- The same designated mechanism is in use on another path. Any alternative
that protects the selected path must also be accounted for. -/
theorem ignored {c : C} {other : P} (needed : m.required p t) (defined : m.definedFor c t)
    (elsewhere : m.applied c other) (omitted : ¬ m.applied c p)
    (alternatives : ∀ d, d ≠ c → m.definedFor d t → m.applied d p → ¬ m.sufficient d p t) :
    m.definedFor c t ∧ other ≠ p ∧ ProtectionMechanismFailure m p t := by
  refine ⟨defined, fun same => omitted (same ▸ elsewhere), needed, ?_⟩
  rintro ⟨d, designated, used, adequate⟩
  by_cases same : d = c
  · exact omitted (same ▸ used)
  · exact alternatives d same designated used adequate

theorem effective {c : C} (defined : m.definedFor c t) (used : m.applied c p)
    (adequate : m.sufficient c p t) : ¬ ProtectionMechanismFailure m p t :=
  fun failure => failure.2 ⟨c, defined, used, adequate⟩

/-- Projection when the approved scope has exactly one defense for one threat. -/
def single (required used sufficient : P → Prop) : Protection P Unit Unit where
  required p _ := required p
  definedFor _ _ := True
  applied _ := used
  sufficient _ p _ := sufficient p

theorem single_iff (required used sufficient : P → Prop) (p : P) :
    ProtectionMechanismFailure (single required used sufficient) p () ↔
      required p ∧ ¬ (used p ∧ sufficient p) := by
  simp [ProtectionMechanismFailure, Covered, single]

end Protection
end CWE
