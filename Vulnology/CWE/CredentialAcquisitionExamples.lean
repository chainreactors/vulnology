import Vulnology.CWE.CredentialAcquisitionModel
import Vulnology.CWE.CredentialAcquisitionProtocol

namespace CWE.CredentialAcquisitionExamples

open CredentialAcquisitionProtocol

abbrev context : CredentialAcquisitionProtocol.Context := ⟨7, true, false, 2, [2], [6, 7], [0, 7]⟩
abbrev calculated : Plan := ⟨.calculate, 0⟩
abbrev derived : Plan := ⟨.derive, 0⟩
abbrev reused : Plan := ⟨.reuse, 1⟩
abbrev guessed : Plan := ⟨.guess, 1⟩

theorem used (request : CredentialAcquisitionProtocol.Context) (active : request.used = true) :
    model.use.Used request request.credential := ⟨trivial, trivial, rfl, active, rfl⟩

theorem obtainable (plan : Plan) (feasible : plan.index + 1 ≤ context.budget)
    (result : run context plan = .obtained 7) : UseOfWeakCredentials model context := by
  refine ⟨7, used context rfl, Bool.noConfusion, plan, feasible, ?_⟩
  change (match run context plan with | .obtained credential => some credential | .error _ => none) = some 7
  rw [result]

theorem calculation : UseOfWeakCredentials model context := obtainable calculated (by decide) rfl
theorem derivation : UseOfWeakCredentials model context := obtainable derived (by decide) rfl
theorem reuse : UseOfWeakCredentials model context := obtainable reused (by decide) rfl
theorem guessing : UseOfWeakCredentials model context := obtainable guessed (by decide) rfl

theorem insufficient_budget :
    ¬ UseOfWeakCredentials model { context with budget := 0 } := by
  rintro ⟨credential, _, _, plan, feasible, _⟩
  change plan.index + 1 ≤ 0 at feasible
  exact Nat.not_succ_le_zero _ feasible

theorem authorized_holder_not_attacker :
    ¬ UseOfWeakCredentials model { context with attackerAuthorized := true } := by
  rintro ⟨_, _, unauthorized, _⟩
  exact unauthorized rfl

theorem unused_not_weakUse : ¬ UseOfWeakCredentials model { context with used := false } := by
  rintro ⟨_, ⟨_, _, _, impossible, _⟩, _⟩
  exact Bool.noConfusion impossible

theorem different_credential_not_obtained :
    ¬ UseOfWeakCredentials model { context with credential := 100 } := by
  rintro ⟨credential, used, _, plan, feasible, produced⟩
  have same : credential = 100 := Option.some.inj used.2.2.1 |>.symm
  subst credential
  have bound : plan.index < 2 := feasible
  have indices : plan.index = 0 ∨ plan.index = 1 := by omega
  rcases plan with ⟨method, index⟩
  rcases indices with zero | one <;> cases method <;> simp_all [model, run, candidate, context]

theorem absent_input_error : run { context with known := [] } derived = .error .unavailableInput := rfl
theorem exhausted_error : run { context with budget := 0 } guessed = .error .budgetExceeded := rfl
theorem errors_preserve_history (history) :
    (execute { context with known := [] } derived history).2 =
      history ++ [⟨.derive, 0, 2, .error .unavailableInput⟩] := rfl

end CWE.CredentialAcquisitionExamples
