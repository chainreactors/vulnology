import Vulnology.CWE.AuthenticationStepModel
import Vulnology.CWE.AuthenticationStepProtocol
import VulnologyExamples.AuthenticationExamples

namespace CWE.AuthenticationStepExamples

open AuthenticationProtocol AuthenticationStepProtocol

abbrev algorithm (run : Request → Evaluation) : AuthenticationAlgorithm Unit Request (Option Bool) where
  inScope := fun _ => True
  required := fun _ => True
  inputAllowed := fun _ _ => True
  reference := fun _ => AuthenticationProtocol.repaired
  implementation := fun _ request => (run request).1

abbrev technique (run : Request → Evaluation) : AuthenticationSteps Unit Request (Option Bool) Step Unit where
  algorithm := algorithm run
  techniqueUsed := fun _ => True
  requiredStep := fun _ _ => True
  performed := fun _ request step => step ∈ (run request).2
  restored := fun _ request step => (evaluate request (step :: (run request).2)).1
  establishes := fun _ request result _ => Decision.Sound (valid request) result

def omitChallenge (request : Request) : Evaluation :=
  evaluate request [.issuer, .subject, .verification]

def rejectAll (request : Request) : Evaluation :=
  let checked := AuthenticationStepProtocol.repaired request
  (some false, checked.2)

theorem repaired_excludes_algorithm_failure :
    ¬ IncorrectAuthenticationAlgorithm (algorithm AuthenticationStepProtocol.repaired) () :=
  algorithmRefinement_excludes_incorrectAuthenticationAlgorithm
    (fun request _ => repaired_refines_reference request)

theorem repaired_excludes_missing_step :
    ¬ MissingCriticalAuthenticationStep (technique AuthenticationStepProtocol.repaired) () := by
  apply allRequiredSteps_excludes_missingCriticalAuthenticationStep
  intro request step _ _
  cases step <;> simp [technique, repaired_records_steps, allSteps]

theorem omitted_challenge_weakens :
    (technique omitChallenge).Weakened () AuthenticationExamples.stale .challenge := by
  have unsupported : ¬ valid AuthenticationExamples.stale := by decide
  have unsound : ¬ Decision.Sound (valid AuthenticationExamples.stale) (some true) :=
    fun sound => unsupported (Decision.sound_accepted_implies_property sound rfl)
  constructor
  · intro _ sound
    exact False.elim (unsound sound)
  · exact ⟨(), Decision.rejected_is_sound _, unsound⟩

theorem omitted_challenge_is_304 : MissingCriticalAuthenticationStep (technique omitChallenge) () := by
  exact ⟨trivial, trivial, AuthenticationExamples.stale, .challenge, trivial, trivial,
    by decide, omitted_challenge_weakens⟩

theorem omitted_challenge_is_303 : IncorrectAuthenticationAlgorithm (algorithm omitChallenge) () := by
  exact ⟨trivial, trivial, AuthenticationExamples.stale, trivial, by decide⟩

theorem same_challenge_step_restores :
    (technique omitChallenge).restored () AuthenticationExamples.stale .challenge =
      (technique omitChallenge).algorithm.reference () AuthenticationExamples.stale := rfl

theorem restored_challenge_refines_reference (request) :
    (technique omitChallenge).restored () request .challenge = AuthenticationProtocol.repaired request := by
  cases claimed : request.claim <;> cases presented : request.credential <;>
    simp [technique, omitChallenge, evaluate, passes, AuthenticationProtocol.repaired,
      valid, supports, claimed, presented, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem omission_lifts_with_mandated_reference :
    IncorrectAuthenticationAlgorithm (algorithm omitChallenge) () := by
  apply missingCriticalStep_with_reference_implies_incorrectAuthenticationAlgorithm
    omitted_challenge_is_304 trivial
  intro request step _ _ absent
  have same : step = .challenge := by
    cases step <;> simp_all [technique, omitChallenge, evaluate]
  rw [same]
  exact restored_challenge_refines_reference request

theorem incorrect_rejection_is_303 : IncorrectAuthenticationAlgorithm (algorithm rejectAll) () := by
  exact ⟨trivial, trivial, AuthenticationExamples.authentic, trivial, by decide⟩

theorem incorrect_rejection_is_sound (request) :
    Decision.Sound (valid request) ((rejectAll request).1) := Decision.rejected_is_sound _

theorem incorrect_rejection_has_no_missing_step :
    ¬ MissingCriticalAuthenticationStep (technique rejectAll) () := by
  apply allRequiredSteps_excludes_missingCriticalAuthenticationStep
  intro request step _ _
  cases step <;> simp [technique, rejectAll, repaired_records_steps, allSteps]

theorem no_strengthening_no_304 (run : Request → Evaluation) :
    ¬ MissingCriticalAuthenticationStep
      { technique run with establishes := fun _ _ _ (_ : Unit) => True } () := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, impossible⟩
  exact impossible trivial

theorem restored_same_result_no_304 (run : Request → Evaluation) :
    ¬ MissingCriticalAuthenticationStep
      { technique run with restored := fun _ request _ => (run request).1 } () := by
  rintro ⟨_, _, _, _, _, _, _, _, _, establishes, lacks⟩
  exact lacks establishes

theorem unused_technique_no_304 (run : Request → Evaluation) :
    ¬ MissingCriticalAuthenticationStep { technique run with techniqueUsed := fun _ => False } () :=
  fun h => h.2.1

theorem optional_reference_no_303 (run : Request → Evaluation) :
    ¬ IncorrectAuthenticationAlgorithm { algorithm run with required := fun _ => False } () := fun h => h.2.1

theorem unbound_input_no_303 (run : Request → Evaluation) :
    ¬ IncorrectAuthenticationAlgorithm { algorithm run with inputAllowed := fun _ _ => False } () := by
  rintro ⟨_, _, _, impossible, _⟩
  exact impossible

theorem optional_reference_still_304 :
    MissingCriticalAuthenticationStep
      { technique omitChallenge with algorithm := { algorithm omitChallenge with required := fun _ => False } } () :=
  omitted_challenge_is_304

end CWE.AuthenticationStepExamples
