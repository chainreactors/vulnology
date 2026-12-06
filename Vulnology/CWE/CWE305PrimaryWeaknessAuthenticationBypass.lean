import Vulnology.CWE.AuthenticationAlgorithmModel
import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.CWE.AuthenticationOutcome
import Vulnology.CWE.AuthenticationPrimaryBypass

/-! CWE-305, Base. A sound algorithm is surrounded by a mechanism whose
unauthenticated admission is caused by a separate primary weakness. Repair
must remove that weakness, preserve the frame and eliminate admission under
identical context/input. Mere co-occurrence or output inequality is insufficient. -/
namespace CWE

variable {Context : Type u} {Input : Type v} {Identity : Type w} {Evidence : Type x}
  {Actor : Type y} {State : Type z} {Cause : Type a} {Output : Type b}

abbrev AuthenticationBypassByPrimaryWeakness
    (m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output)
    (context : Context) : Prop :=
  m.algorithm.inScope context ∧ m.algorithm.required context ∧
    m.SoundAlgorithm context ∧ m.FaithfulCalls context ∧ ∃ input cause,
      m.algorithm.inputAllowed context input ∧
      m.execution.authentication.SiteApplies (context, input) ∧ m.execution.feasible (context, input) ∧
      m.execution.canPresent (context, input) (m.execution.actor (context, input))
        (m.execution.authentication.evidence (context, input)) ∧
      ¬ m.execution.authentication.Proven (context, input) ∧
      m.primary cause (m.state context input) ∧ ¬ m.primary cause (m.RepairedState context input cause) ∧
      m.preserves cause (m.state context input) (m.RepairedState context input cause) ∧
      m.admits (m.run context input (m.state context input)) ∧
      ¬ m.admits (m.run context input (m.RepairedState context input cause))

theorem enforcedAuthentication_excludes_primaryWeaknessBypass
    {m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output} {context}
    (enforced : ∀ input, m.algorithm.inputAllowed context input →
      m.admits (m.run context input (m.state context input)) → m.execution.authentication.Proven (context, input)) :
    ¬ AuthenticationBypassByPrimaryWeakness m context := by
  rintro ⟨_, _, _, _, input, _, allowed, _, _, _, unsupported, _, _, _, admitted, _⟩
  exact unsupported (enforced input allowed admitted)

theorem noSeparatePrimaryWeakness_excludes_authenticationBypass
    {m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output} {context}
    (absent : ∀ input cause, ¬ m.primary cause (m.state context input)) :
    ¬ AuthenticationBypassByPrimaryWeakness m context := by
  rintro ⟨_, _, _, _, input, cause, _, _, _, _, _, primary, _⟩
  exact absent input cause primary

theorem unchangedMechanismAfterPrimaryRepair_excludes_authenticationBypass
    {m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output} {context}
    (unchanged : ∀ input cause, m.run context input (m.RepairedState context input cause) =
      m.run context input (m.state context input)) :
    ¬ AuthenticationBypassByPrimaryWeakness m context := by
  rintro ⟨_, _, _, _, input, cause, _, _, _, _, _, _, _, _, admitted, repaired⟩
  exact repaired ((unchanged input cause).symm ▸ admitted)

theorem unsupportedFaithfulSameInputCall_cannot_accept
    {m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output}
    {context input state} (sound : m.SoundAlgorithm context) (faithful : m.FaithfulCalls context)
    (allowed : m.algorithm.inputAllowed context input)
    (sameInput : m.evaluated (m.run context input state) = some input)
    (unsupported : ¬ m.execution.authentication.Proven (context, input)) :
    (m.outcome (m.run context input state)).check ≠ some true := by
  have called := faithful input state allowed
  rw [sameInput] at called
  intro accepted
  exact unsupported (Decision.sound_accepted_implies_property (sound input allowed) (called.2.symm.trans accepted))

end CWE
