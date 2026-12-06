import VulnologyExamples.AuthenticationStepExamples

namespace VulnologyTests.Proofs.AuthenticationStepExamples

theorem authentication_step_repaired_reference : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ request, (AuthenticationStepProtocol.repaired request).1 = AuthenticationProtocol.repaired request
) :=
CWE.AuthenticationStepProtocol.repaired_refines_reference

theorem authentication_step_repaired_trace : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ request, (AuthenticationStepProtocol.repaired request).2 = allSteps
) :=
CWE.AuthenticationStepProtocol.repaired_records_steps

theorem authentication_step_repaired_algorithm : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ¬ IncorrectAuthenticationAlgorithm (algorithm AuthenticationStepProtocol.repaired) ()
) :=
CWE.AuthenticationStepExamples.repaired_excludes_algorithm_failure

theorem authentication_step_repaired_steps : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ¬ MissingCriticalAuthenticationStep (technique AuthenticationStepProtocol.repaired) ()
) :=
CWE.AuthenticationStepExamples.repaired_excludes_missing_step

theorem authentication_step_omission_weakens : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in (technique AuthenticationStepExamples.omitChallenge).Weakened () AuthenticationExamples.stale .challenge
) :=
CWE.AuthenticationStepExamples.omitted_challenge_weakens

theorem authentication_step_omission_304 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in MissingCriticalAuthenticationStep (technique AuthenticationStepExamples.omitChallenge) ()
) :=
CWE.AuthenticationStepExamples.omitted_challenge_is_304

theorem authentication_step_omission_303 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in IncorrectAuthenticationAlgorithm (algorithm AuthenticationStepExamples.omitChallenge) ()
) :=
CWE.AuthenticationStepExamples.omitted_challenge_is_303

theorem authentication_step_restoration_same_input : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in (technique AuthenticationStepExamples.omitChallenge).restored () AuthenticationExamples.stale .challenge = (technique AuthenticationStepExamples.omitChallenge).algorithm.reference () AuthenticationExamples.stale
) :=
CWE.AuthenticationStepExamples.same_challenge_step_restores

theorem authentication_step_incorrect_rejection : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in IncorrectAuthenticationAlgorithm (algorithm AuthenticationStepExamples.rejectAll) ()
) :=
CWE.AuthenticationStepExamples.incorrect_rejection_is_303

theorem authentication_step_rejection_sound : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ request, Decision.Sound (valid request) ((AuthenticationStepExamples.rejectAll request).1)
) :=
CWE.AuthenticationStepExamples.incorrect_rejection_is_sound

theorem authentication_step_rejection_no_omission : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ¬ MissingCriticalAuthenticationStep (technique AuthenticationStepExamples.rejectAll) ()
) :=
CWE.AuthenticationStepExamples.incorrect_rejection_has_no_missing_step

theorem authentication_step_no_assurance_loss : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ run, ¬ MissingCriticalAuthenticationStep { technique run with establishes := fun _ _ _ (_ : Unit) => True } ()
) :=
CWE.AuthenticationStepExamples.no_strengthening_no_304

theorem authentication_step_same_result : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ run, ¬ MissingCriticalAuthenticationStep { technique run with restored := fun _ request _ => (run request).1 } ()
) :=
CWE.AuthenticationStepExamples.restored_same_result_no_304

theorem authentication_step_unused_technique : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ run, ¬ MissingCriticalAuthenticationStep { technique run with techniqueUsed := fun _ => False } ()
) :=
CWE.AuthenticationStepExamples.unused_technique_no_304

theorem authentication_step_optional_reference : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ run, ¬ IncorrectAuthenticationAlgorithm { algorithm run with required := fun _ => False } ()
) :=
CWE.AuthenticationStepExamples.optional_reference_no_303

theorem authentication_step_inadmissible_input : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ run, ¬ IncorrectAuthenticationAlgorithm { algorithm run with inputAllowed := fun _ _ => False } ()
) :=
CWE.AuthenticationStepExamples.unbound_input_no_303

theorem authentication_step_no_taxonomic_lifting : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in MissingCriticalAuthenticationStep { technique AuthenticationStepExamples.omitChallenge with algorithm := { algorithm AuthenticationStepExamples.omitChallenge with required := fun _ => False } } ()
) :=
CWE.AuthenticationStepExamples.optional_reference_still_304

theorem authentication_step_restoration_all_inputs : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ∀ request, (technique AuthenticationStepExamples.omitChallenge).restored () request .challenge = AuthenticationProtocol.repaired request
) :=
CWE.AuthenticationStepExamples.restored_challenge_refines_reference

theorem authentication_step_explicit_lifting : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in IncorrectAuthenticationAlgorithm (algorithm AuthenticationStepExamples.omitChallenge) ()
) :=
CWE.AuthenticationStepExamples.omission_lifts_with_mandated_reference

end VulnologyTests.Proofs.AuthenticationStepExamples
