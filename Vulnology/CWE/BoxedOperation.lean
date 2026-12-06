namespace CWE

/-- The workload fixes the relevant cost unit and execution conditions.
A representation alternative must be available, preserve the required behavior,
and change the representation responsible for the compared cost. -/
structure BoxedOperation (Op Workload : Type) where
  critical : Op → Prop
  usesBoxed : Op → Prop
  feasible : Workload → Op → Prop
  alternative : Workload → Op → Op → Prop
  cost : Workload → Op → Nat

def BoxedOperation.Saving (m : BoxedOperation O W) (w : W) (a b : O) : Prop :=
  m.feasible w a ∧ m.alternative w a b ∧ m.cost w b < m.cost w a

def IncorrectUseOfBoxingForPerformanceCriticalOperations (m : BoxedOperation O W) (a : O) : Prop :=
  m.critical a ∧ m.usesBoxed a ∧ ∃ w b, m.Saving w a b

theorem no_boxing_saving (m : BoxedOperation O W) (a : O)
    (cost : ∀ w b, m.feasible w a → m.alternative w a b → m.cost w a ≤ m.cost w b) :
    ¬ IncorrectUseOfBoxingForPerformanceCriticalOperations m a := by
  rintro ⟨_, _, w, b, feasible, alt, less⟩
  exact (Nat.not_lt_of_ge (cost w b feasible alt)) less

end CWE
