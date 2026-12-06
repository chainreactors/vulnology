import Vulnology.CWE.CloneResult

namespace VulnologyTests.Proofs.CloneResult

theorem case_580_origin_check : (
open CWE in ∀ {S : Type} [DecidableEq S] (m : CloneBody S), m.violated = true ↔ CloneMethodWithoutSuperClone m
) :=
@CWE.CloneBody.correct

theorem case_580_discarded_result : (
open CWE in CloneMethodWithoutSuperClone (⟨true, [⟨2, [1]⟩]⟩ : CloneBody Nat) ∧ ¬ CloneMethodWithoutSuperClone (⟨true, [⟨1, [1]⟩]⟩ : CloneBody Nat)
) :=
CWE.CloneBody.discarded_result

end VulnologyTests.Proofs.CloneResult
