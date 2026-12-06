import Vulnology.CWE.AuthenticationAlgorithmModel
import Vulnology.CWE.AuthenticationSteps

/-! CWE-304, Base. A used authentication technique skips a required step and
thereby weakens the technique. Actual bypass is not a premise. Lifting to 303
requires that the mandated established reference restores this SAME step. -/
namespace CWE

variable {Context : Type u} {Input : Type v} {Output : Type w}
  {Step : Type x} {Assurance : Type y}

abbrev MissingCriticalAuthenticationStep
    (m : AuthenticationSteps Context Input Output Step Assurance) (context : Context) : Prop :=
  m.algorithm.inScope context ∧ m.techniqueUsed context ∧ ∃ input step,
    m.algorithm.inputAllowed context input ∧ m.requiredStep context step ∧
      ¬ m.performed context input step ∧ m.Weakened context input step

theorem allRequiredSteps_excludes_missingCriticalAuthenticationStep
    {m : AuthenticationSteps Context Input Output Step Assurance} {context}
    (complete : ∀ input step, m.algorithm.inputAllowed context input →
      m.requiredStep context step → m.performed context input step) :
    ¬ MissingCriticalAuthenticationStep m context := by
  rintro ⟨_, _, input, step, allowed, required, absent, _⟩
  exact absent (complete input step allowed required)

theorem missingCriticalStep_with_reference_implies_incorrectAuthenticationAlgorithm
    {m : AuthenticationSteps Context Input Output Step Assurance} {context}
    (missing : MissingCriticalAuthenticationStep m context)
    (required : m.algorithm.required context)
    (reference : ∀ input step, m.algorithm.inputAllowed context input →
      m.requiredStep context step → ¬ m.performed context input step →
      m.restored context input step = m.algorithm.reference context input) :
    IncorrectAuthenticationAlgorithm m.algorithm context := by
  rcases missing with ⟨scope, _, input, step, allowed, critical, absent, _, assurance, stronger, lacks⟩
  refine ⟨scope, required, input, allowed, ?_⟩
  intro equal
  rw [reference input step allowed critical absent, ← equal] at stronger
  exact lacks stronger

end CWE
