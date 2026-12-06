import Vulnology.CWE.ReturnExceptional

namespace VulnologyTests.Proofs.ReturnExceptional

theorem return_exceptional_missing : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ∃ value, ImproperExceptionalConditionCheck ((fromCheck unchecked).exceptionalChecks (fun _ _ => True)) (some 0, value)
) :=
CWE.ReturnExceptionalExamples.unchecked_promotes_with_condition_binding

theorem return_exceptional_missed : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ∃ value, ImproperExceptionalConditionCheck ((fromCheck wrong).exceptionalChecks (fun _ _ => True)) (some (-1), value)
) :=
CWE.ReturnExceptionalExamples.missed_error_promotes_with_condition_binding

theorem return_exceptional_repaired : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ∀ site, ¬ ImproperExceptionalConditionCheck ((fromCheck repaired).exceptionalChecks (fun _ _ => True)) site
) :=
CWE.ReturnExceptionalExamples.repaired_excludes_exceptional_check_failure

theorem return_exceptional_taxonomy_not_proof : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ∀ site, ¬ ImproperExceptionalConditionCheck ((fromCheck unchecked).exceptionalChecks (fun _ _ => False)) site
) :=
CWE.ReturnExceptionalExamples.taxonomy_does_not_supply_unusual_condition

theorem return_exceptional_async_missing : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ImproperExceptionalConditionCheck (asynchronous none) true
) :=
CWE.ReturnExceptionalExamples.asynchronous_missing

theorem return_exceptional_async_incorrect : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ImproperExceptionalConditionCheck (asynchronous (some false)) true
) :=
CWE.ReturnExceptionalExamples.asynchronous_incorrect

theorem return_exceptional_false_alarm : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ImproperExceptionalConditionCheck (asynchronous (some true)) false
) :=
CWE.ReturnExceptionalExamples.false_alarm_is_incorrect_condition_check

theorem return_exceptional_unreached : (
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ¬ ImproperExceptionalConditionCheck { asynchronous none with reached := fun _ => False } true
) :=
CWE.ReturnExceptionalExamples.unreached_site_has_no_observed_defect

theorem case_252_unusual_return_to_754 : (
open CWE in ∀ {Call Value : Type} {m : ReturnValueCheck Call Value} {unusual : Call → Value → Prop} {call : Call}, UncheckedReturnValue m call → (∀ value, m.returned call = some value → unusual call value) → ∃ value, ImproperExceptionalConditionCheck (m.exceptionalChecks unusual) (call, value)
) :=
@CWE.uncheckedReturn_implies_exceptionalCheckFailure

theorem case_252_ordinary_return_without_754 : (
open CWE CWE.ReturnExamples in UncheckedReturnValue (fromCheck unchecked) (some 0) ∧ ∀ site, ¬ ImproperExceptionalConditionCheck ((fromCheck unchecked).exceptionalChecks (fun _ _ => False)) site
) :=
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ⟨unchecked_success, fun site => taxonomy_does_not_supply_unusual_condition site⟩

theorem case_253_unusual_return_to_754 : (
open CWE in ∀ {Call Value : Type} {m : ReturnValueCheck Call Value} {unusual : Call → Value → Prop} {call : Call}, IncorrectReturnValueCheck m call → (∀ value, m.returned call = some value → unusual call value) → ∃ value, ImproperExceptionalConditionCheck (m.exceptionalChecks unusual) (call, value)
) :=
@CWE.incorrectReturnCheck_implies_exceptionalCheckFailure

theorem case_253_ordinary_return_without_754 : (
open CWE CWE.ReturnExamples in IncorrectReturnValueCheck (fromCheck wrong) (some (-1)) ∧ ∀ site, ¬ ImproperExceptionalConditionCheck ((fromCheck wrong).exceptionalChecks (fun _ _ => False)) site
) :=
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ⟨comparison_misses_failure, fun _ => correctChecks_exclude_exceptionalCheckFailure (fun _ ordinary _ => False.elim ordinary)⟩

theorem case_394_to_754_unanticipated_result_is_a_required_exceptional_condition : (
open CWE in ∀ {C V : Type} (m : UnexpectedReturn C V) (unusual : C → V → Prop) call,
  UnexpectedReturnValue m call →
  (∀ v, m.returns.returned call = some v → m.legitimate call v → ¬ m.expected call v →
    unusual call v ∧ m.returns.exceptional call v) →
  ∃ v, ImproperExceptionalConditionCheck (m.returns.exceptionalChecks unusual) (call, v)
) :=
open CWE in fun _ _ _ bad classify => unexpectedReturn_implies_exceptionalCheckFailure bad classify

theorem case_394_and_754_retry_status_missed_by_the_caller : (
open CWE CWE.ReturnExamples in
  UnexpectedReturnValue (unexpected wrong) (some 1) ∧ ∃ v, ImproperExceptionalConditionCheck
    ((fromCheck wrong).exceptionalChecks (fun _ status => status = 1)) (some 1, v)
) :=
open CWE CWE.ReturnExamples in by
  refine ⟨unexpected_retry, unexpectedReturn_implies_exceptionalCheckFailure unexpected_retry ?_⟩
  intro v returned _ _
  have same : (1 : Int) = v := Option.some.inj returned
  subst v
  exact ⟨rfl, by decide⟩

theorem case_394_unanticipated_retry_outside_the_unusual_condition_policy : (
open CWE CWE.ReturnExamples in
  UnexpectedReturnValue (unexpected unchecked) (some 1) ∧ ∀ site,
    ¬ ImproperExceptionalConditionCheck ((fromCheck unchecked).exceptionalChecks (fun _ _ => False)) site
) :=
open CWE CWE.ReturnExamples CWE.ReturnExceptionalExamples in ⟨unchecked_retry, taxonomy_does_not_supply_unusual_condition⟩

theorem case_394_detected_nonfailure_outside_the_exception_condition : (
open CWE CWE.ReturnExamples in
  let m := { unexpected wrong with returns := { fromCheck wrong with exceptional := fun _ status => status < -1 } }
  UnexpectedReturnValue m (some 1) ∧ ∀ v, ¬ ImproperExceptionalConditionCheck
    (m.returns.exceptionalChecks (fun _ status => status = 1)) (some 1, v)
) :=
open CWE CWE.ReturnExamples in by
  refine ⟨unexpected_retry, fun v => correctChecks_exclude_exceptionalCheckFailure ?_⟩
  intro _ _ _
  exact Decision.correct_decide (v < -1)

end VulnologyTests.Proofs.ReturnExceptional
