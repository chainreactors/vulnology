import Vulnology.CWE.AuthenticationAlgorithm

/-! CWE-303, Base. An actual implementation of a required established
authentication algorithm disagrees with that algorithm on an admissible input.
An incorrect rejection can qualify without implying authentication bypass. -/
namespace CWE

variable {Context : Type u} {Input : Type v} {Output : Type w}

abbrev IncorrectAuthenticationAlgorithm
    (m : AuthenticationAlgorithm Context Input Output) (context : Context) : Prop :=
  m.inScope context ∧ m.required context ∧ ∃ input,
    m.inputAllowed context input ∧ m.implementation context input ≠ m.reference context input

theorem algorithmRefinement_excludes_incorrectAuthenticationAlgorithm
    {m : AuthenticationAlgorithm Context Input Output} {context}
    (refinement : ∀ input, m.inputAllowed context input →
      m.implementation context input = m.reference context input) :
    ¬ IncorrectAuthenticationAlgorithm m context := by
  rintro ⟨_, _, input, allowed, wrong⟩
  exact wrong (refinement input allowed)

end CWE
