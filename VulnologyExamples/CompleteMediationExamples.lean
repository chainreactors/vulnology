import Vulnology.CWE.CWE638CompleteMediation

namespace CWE.MediationExamples

/-- Two attempts by the same subject on the same resource. A returned denial
can end the second attempt before it accesses the resource. -/
structure Check where
  actor : Nat
  resource : Nat
  timely : Bool
  deriving DecidableEq

def history (used : Bool) (second : Option Check) : Mediation Bool Bool Nat Nat where
  actor _ := 7
  resource _ := 40
  requiresCheck _ := True
  accessed i := i = false ∨ used = true
  owner := id
  timely i := (if i then second else some ⟨7, 40, true⟩).any Check.timely = true
  performed i actor resource := (if i then second else some ⟨7, 40, true⟩).any
    (fun c => c.actor == actor && c.resource == resource) = true

theorem second_missed : (history true none).missed true := by
  refine ⟨trivial, Or.inr rfl, ?_⟩
  rintro ⟨c, belongs, timely, _⟩
  change c = true at belongs
  subst c
  exact Bool.noConfusion timely

theorem missed_second_access : NotUsingCompleteMediation (history true none) :=
  ⟨true, second_missed⟩

theorem all_accesses_checked : ¬ NotUsingCompleteMediation (history true (some ⟨7, 40, true⟩)) := by
  apply (completeMediation_iff _).mpr
  intro a _ _
  exact ⟨a, rfl, by cases a <;> rfl, by cases a <;> rfl⟩

theorem declined_before_use : ¬ NotUsingCompleteMediation (history false none) := by
  apply (completeMediation_iff _).mpr
  intro a _ used
  obtain rfl : a = false := by simpa [history] using used
  exact ⟨false, rfl, rfl, rfl⟩

theorem late_or_unrelated (c : Check) (unrelated : c.timely = false ∨ c.actor ≠ 7 ∨ c.resource ≠ 40) :
    NotUsingCompleteMediation (history true (some c)) := by
  refine ⟨true, trivial, Or.inr rfl, ?_⟩
  rintro ⟨i, belongs, prior, matching⟩
  change i = true at belongs
  subst i
  simp [history] at prior matching
  rcases unrelated with late | actor | resource
  · simp [prior] at late
  · exact actor matching.1
  · exact resource matching.2

end CWE.MediationExamples
