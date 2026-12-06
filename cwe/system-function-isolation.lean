namespace CWE

/-- A site is an implementation occurrence. Each occurrence has one actual
module, even if the same functionality has implementations in several modules. -/
structure SystemFunctionPlacement (Site Module : Type) where
  inProduct : Site → Prop
  systemDependent : Site → Prop
  owner : Site → Module
  standalone : Module → Prop

variable {S M : Type}

def InsufficientIsolationOfSystemDependentFunctions (m : SystemFunctionPlacement S M) : Prop :=
  ∃ s, m.inProduct s ∧ m.systemDependent s ∧ ¬ m.standalone (m.owner s)

theorem system_isolation_iff (m : SystemFunctionPlacement S M) :
    ¬ InsufficientIsolationOfSystemDependentFunctions m ↔
      ∀ s, m.inProduct s → m.systemDependent s → m.standalone (m.owner s) := by
  classical
  constructor
  · intro isolated s used dependent
    exact Classical.byContradiction fun shared => isolated ⟨s, used, dependent, shared⟩
  · rintro dedicated ⟨s, used, dependent, shared⟩
    exact shared (dedicated s used dependent)

end CWE
