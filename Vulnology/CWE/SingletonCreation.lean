import Vulnology.Theories.TransitionSystem

namespace CWE

/-- One intended singleton lifetime. Paths are construction entry points.
The count includes each completed construction, even if its result is discarded. -/
structure SingletonCreation (Machine Event Path : Type) where
  step : Machine → Event → Machine → Prop
  pattern : Prop
  classScope : Prop
  multithreaded : Prop
  creates : Path → Prop
  guarded : Path → Prop
  completed : Machine → Nat

namespace SingletonCreation

def Omission (m : SingletonCreation S E P) : Prop := ∃ p, m.creates p ∧ ¬ m.guarded p

def Repeated (m : SingletonCreation S E P) (initial : S) : Prop :=
  ∃ trace final, TransitionSystem.Runs m.step initial trace final ∧ 1 < m.completed final

def Fault (m : SingletonCreation S E P) (initial : S) := m.Omission ∨ m.Repeated initial

end SingletonCreation

def UnsynchronizedSingletonCreation (m : SingletonCreation S E P) : Prop :=
  m.pattern ∧ m.multithreaded ∧ m.Omission

def ImproperSingletonClassCreation (m : SingletonCreation S E P) (initial : S) : Prop :=
  m.pattern ∧ m.classScope ∧ m.Fault initial

theorem SingletonCreation.protected_once {S E P : Type} (m : SingletonCreation S E P) (initial : S)
    (covered : ∀ p, m.creates p → m.guarded p)
    (once : ∀ trace final, TransitionSystem.Runs m.step initial trace final → m.completed final ≤ 1) :
    ¬ UnsynchronizedSingletonCreation m ∧ ¬ ImproperSingletonClassCreation m initial := by
  have protectedPaths : ¬ m.Omission := fun ⟨p, path, absent⟩ => absent (covered p path)
  refine ⟨fun h => protectedPaths h.2.2, fun h => h.2.2.elim protectedPaths ?_⟩
  exact fun ⟨trace, final, run, repeated⟩ => (Nat.not_lt_of_ge (once trace final run)) repeated

end CWE
