import Vulnology.CWE.LockAccountingDiscipline

namespace VulnologyTests.Proofs.LockAccountingDiscipline

theorem case_764_to_667_budgeted_discipline : (
open CWE in ∀ {S E R A : Type} (p : LockCallAccounting S E R A) (start : S), MultipleLocks p start → ImproperLocking p.discipline start
) :=
open CWE in fun p start ⟨events, final, r, actor, run, inScope, _, over, unexpected⟩ => by
  refine ⟨events, final, run, r, actor, inScope, ?_, ?_, Or.inl unexpected⟩
  · exact Or.inl (Nat.lt_of_le_of_lt (Nat.zero_le _) over)
  · exact fun limits => (Nat.not_le_of_lt over) limits.1

theorem case_764_to_675_two_identified_calls : (
open CWE in ∀ {S E R A T : Type} (p : LockCallAccounting S E R A) (start : S)
    (log : S → R → A → List T),
  (∀ r actor, p.critical r → p.intendedAcquires r actor = 1) →
  (∀ st r actor, (log st r actor).Nodup ∧ (log st r actor).length = p.acquireCalls st r actor) →
  MultipleLocks p start → ∃ events final r actor occurrence, TransitionSystem.Runs p.step start events final ∧
    MultipleOperationsInSingleOperationContext (LockCallAccounting.recordedCalls p.intendedAcquires (log final)) r actor occurrence
) :=
open CWE in fun p start log once recorded ⟨events, final, r, actor, run, _, critical, excess, _⟩ => by
  obtain ⟨distinct, measured⟩ := recorded final r actor
  rw [once r actor critical, ← measured] at excess
  obtain ⟨occurrence, repeated⟩ := LockCallAccounting.repeated_calls (limit := p.intendedAcquires) (rows := log final)
    (once r actor critical) distinct excess
  exact ⟨events, final, r, actor, occurrence, run, repeated⟩

theorem case_765_to_667_budgeted_discipline : (
open CWE in ∀ {S E R A : Type} (p : LockCallAccounting S E R A) (start : S), MultipleUnlocks p start → ImproperLocking p.discipline start
) :=
open CWE in fun p start ⟨events, final, r, actor, run, inScope, _, over, unexpected⟩ => by
  refine ⟨events, final, run, r, actor, inScope, ?_, ?_, Or.inr unexpected⟩
  · exact Or.inr (Nat.lt_of_le_of_lt (Nat.zero_le _) over)
  · exact fun limits => (Nat.not_le_of_lt over) limits.2

theorem case_765_to_675_two_identified_calls : (
open CWE in ∀ {S E R A T : Type} (p : LockCallAccounting S E R A) (start : S)
    (log : S → R → A → List T),
  (∀ r actor, p.critical r → p.intendedReleases r actor = 1) →
  (∀ st r actor, (log st r actor).Nodup ∧ (log st r actor).length = p.releaseCalls st r actor) →
  MultipleUnlocks p start → ∃ events final r actor occurrence, TransitionSystem.Runs p.step start events final ∧
    MultipleOperationsInSingleOperationContext (LockCallAccounting.recordedCalls p.intendedReleases (log final)) r actor occurrence
) :=
open CWE in fun p start log once recorded ⟨events, final, r, actor, run, _, critical, excess, _⟩ => by
  obtain ⟨distinct, measured⟩ := recorded final r actor
  rw [once r actor critical, ← measured] at excess
  obtain ⟨occurrence, repeated⟩ := LockCallAccounting.repeated_calls (limit := p.intendedReleases) (rows := log final)
    (once r actor critical) distinct excess
  exact ⟨events, final, r, actor, occurrence, run, repeated⟩

end VulnologyTests.Proofs.LockAccountingDiscipline
