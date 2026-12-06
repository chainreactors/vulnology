import Vulnology.CWE.SecureDesignPrinciples
import Vulnology.CWE.CWE638CompleteMediation

namespace CWE.SecureDesign.CompleteMediation

open Conventions

/-- The supplied check classifies individual access occurrences. Its agreement
with the mediation history is an explicit premise on every reviewed access. -/
abbrev principle (missed : Access → Bool) :=
  reportedRule "complete-mediation" .general (fun accesses : List Access => accesses.filter missed)

theorem review_iff (m : Mediation Access Check Actor Resource) (missed : Access → Bool)
    (accesses : List Access) (accurate : ∀ a ∈ accesses, missed a = true ↔ m.missed a) :
    underPrinciple (principle missed) accesses ↔ ∃ a ∈ accesses, m.missed a := by
  rw [reported_iff]
  constructor
  · intro nonempty
    obtain ⟨a, occurs⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨present, failed⟩ := List.mem_filter.mp occurs
    exact ⟨a, present, (accurate a present).mp failed⟩
  · rintro ⟨a, present, failed⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨present, (accurate a present).mpr failed⟩)

theorem complete_review_iff (m : Mediation Access Check Actor Resource) (missed : Access → Bool)
    (accesses : List Access) (accurate : ∀ a ∈ accesses, missed a = true ↔ m.missed a)
    (includes_misses : ∀ a, m.missed a → a ∈ accesses) :
    NotUsingCompleteMediation m ↔ underPrinciple (principle missed) accesses := by
  rw [review_iff m missed accesses accurate]
  exact ⟨fun ⟨a, h⟩ => ⟨a, includes_misses a h, h⟩, fun ⟨a, _, h⟩ => ⟨a, h⟩⟩

theorem missed_outside_review {m : Mediation Access Check Actor Resource}
    {missed : Access → Bool} {accesses : List Access}
    (accurate : ∀ a ∈ accesses, missed a = true ↔ m.missed a)
    (clean : ∀ a ∈ accesses, ¬ m.missed a) (elsewhere : NotUsingCompleteMediation m) :
    NotUsingCompleteMediation m ∧ ¬ underPrinciple (principle missed) accesses :=
  ⟨elsewhere, fun h => by
    obtain ⟨a, present, failed⟩ := (review_iff m missed accesses accurate).mp h
    exact clean a present failed⟩

end CWE.SecureDesign.CompleteMediation
