import Vulnology.CWE.LockProgressModel
import Vulnology.CWE.SynchronizationModel
import Vulnology.CWE.CWE675SingleOperation

namespace CWE

def LockCallAccounting.discipline (p : LockCallAccounting S E R A) : LockingDiscipline S E R A where
  step := p.step
  inScope := p.inScope
  involved state r a := 0 < p.acquireCalls state r a ∨ 0 < p.releaseCalls state r a
  controlled state r a :=
    p.acquireCalls state r a ≤ p.intendedAcquires r a ∧ p.releaseCalls state r a ≤ p.intendedReleases r a
  unexpected state r a := p.unexpectedAcquire state r a ∨ p.unexpectedRelease state r a

def LockCallAccounting.recordedCalls (limit : R → A → Nat) (rows : R → A → List T) : OperationContext R A T where
  onceOnly r a := limit r a = 1
  performs r a t := t ∈ rows r a

theorem LockCallAccounting.repeated_calls {limit : R → A → Nat} {rows : R → A → List T} {r : R} {a : A}
    (once : limit r a = 1) (distinct : (rows r a).Nodup) (excess : 1 < (rows r a).length) :
    ∃ t, MultipleOperationsInSingleOperationContext (recordedCalls limit rows) r a t := by
  cases found : rows r a with
  | nil => simp [found] at excess
  | cons first tail =>
    cases tail with
    | nil => simp [found] at excess
    | cons second rest =>
      rw [found, List.nodup_cons] at distinct
      have different : second ≠ first := fun same => distinct.1 (by simp [same])
      refine ⟨first, once, ?_, second, different, ?_⟩ <;> simp [recordedCalls, found]

end CWE
