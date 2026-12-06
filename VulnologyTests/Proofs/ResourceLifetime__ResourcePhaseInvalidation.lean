import Vulnology.Mod.ResourceLifetime
import Vulnology.CWE.ResourcePhaseInvalidation

namespace VulnologyTests.Proofs.ResourceLifetime__ResourcePhaseInvalidation

theorem case_415_retry_after_a_release_call_that_did_not_complete : (
open CWE CWE.ResourceExamples in
  let records : List Record := [.allocate 0 7, .free 0 7 false false, .free 0 7 true true]
  DoubleFree (memory records) 0 ⟨2, by decide⟩ ∧ ¬ OperationInWrongPhase (history records).operationPhase 0 ⟨2, by decide⟩
) :=
open CWE CWE.ResourceExamples in by
  refine ⟨⟨trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, 7, 7, rfl, by decide, ⟨false, false, rfl⟩, by decide, ⟨true, true, rfl⟩⟩, ?_⟩
  intro bad
  obtain ⟨_, _, prior, before, invalid⟩ := (operationAfterRelease_iff_wrongInvalidationPhase ..).mpr bad
  have lt : prior.val < 2 := before
  have possibilities : prior = ⟨0, by decide⟩ ∨ prior = ⟨1, by decide⟩ := by
    rcases (show prior.val = 0 ∨ prior.val = 1 by omega) with zero | one
    · exact Or.inl (Fin.ext zero)
    · exact Or.inr (Fin.ext one)
  rcases possibilities with rfl | rfl <;> rcases invalid with impossible | impossible | impossible <;> cases impossible

end VulnologyTests.Proofs.ResourceLifetime__ResourcePhaseInvalidation
