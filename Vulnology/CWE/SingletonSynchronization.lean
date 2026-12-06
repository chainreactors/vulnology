import Vulnology.CWE.SingletonCreation
import Vulnology.CWE.SynchronizationModel

namespace CWE.SingletonCreation

variable {S E P R A : Type} {m : SingletonCreation S E P} {initial : S}
  {p : SynchronizationProtocol S E R A} {r : R}

def PathWithoutAttempt (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A)
    (initial : S) (r : R) := ∀ path, m.creates path → ¬ m.guarded path → ∃ trace final actor,
    TransitionSystem.Runs p.step initial trace final ∧ p.used final r actor ∧ ¬ p.attempted final r actor

def Conflict (p : SynchronizationProtocol S E R A) (s : S) (r : R) :=
  ∃ a b, p.overlaps s r a b ∧ a ≠ b

def PathConflict (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A)
    (initial : S) (r : R) := ∀ path, m.creates path → ¬ m.guarded path → ∃ trace final,
    TransitionSystem.Runs p.step initial trace final ∧ Conflict p final r

def RepeatConflict (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A)
    (initial : S) (r : R) := ∀ trace final, TransitionSystem.Runs m.step initial trace final →
    1 < m.completed final → ∃ state, TransitionSystem.Runs p.step initial trace state ∧ Conflict p state r

/-- The omitted creation guard must correspond to an actual uncoordinated
use of the same shared resource on a feasible execution. -/
theorem missing_parent (omission : m.Omission)
    (scope : p.inScope r) (shared : p.shared r) (required : p.requiresCoordination r)
    (usePath : PathWithoutAttempt m p initial r) :
    MissingSynchronization p initial := by
  obtain ⟨path, creates, absent⟩ := omission
  obtain ⟨trace, final, actor, run, used, missing⟩ := usePath path creates absent
  exact ⟨trace, final, run, r, actor, scope, shared, required, used, missing⟩

/-- Overlapping creation accesses must violate an independent exclusivity
requirement. Duplicate constructions alone can occur serially. -/
theorem exclusive_parent (scope : p.inScope r) (shared : p.shared r) (required : p.requiresExclusive r)
    (collision : ∃ trace final, TransitionSystem.Runs p.step initial trace final ∧ Conflict p final r) :
    ImproperSynchronization p initial := by
  obtain ⟨trace, final, run, a, b, simultaneous, distinct⟩ := collision
  exact ⟨trace, final, run, fun safe => distinct (safe r scope shared required a b simultaneous)⟩

theorem Omission.conflict (omitted : m.Omission) (link : PathConflict m p initial r) :
    ∃ trace final, TransitionSystem.Runs p.step initial trace final ∧ Conflict p final r := by
  obtain ⟨path, creates, absent⟩ := omitted
  exact link path creates absent

theorem Fault.conflict (fault : m.Fault initial) (path : PathConflict m p initial r)
    (repeated : RepeatConflict m p initial r) :
    ∃ trace final, TransitionSystem.Runs p.step initial trace final ∧ Conflict p final r := by
  rcases fault with omitted | ⟨trace, final, run, twice⟩
  · exact omitted.conflict path
  · exact (repeated trace final run twice).elim fun state evidence => ⟨trace, state, evidence⟩

theorem Fault.omission (fault : m.Fault initial) (guardsSuffice : ¬ m.Omission → ¬ m.Repeated initial) :
    m.Omission := by
  apply Classical.byContradiction
  intro absent
  exact fault.elim absent (guardsSuffice absent)

end CWE.SingletonCreation
