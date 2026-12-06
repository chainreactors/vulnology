import Vulnology.CWE.CredentialExpirationCheck
import Vulnology.CWE.CredentialExpirationRuntime
import Vulnology.CWE.Decision

namespace CWE.CredentialExpirationInterpretation

open CredentialExpirationInput CredentialExpirationRuntime

def Examines (known : Known) (assessment : Assessment) : Prop :=
  assessment.key = known.key ∧ assessment.context = known.context ∧
    Decision.Agrees known.context.Expired assessment.expired

def Checked (known : Known) (observation : Observation) : Prop :=
  ∃ assessment ∈ observation.assessments, Examines known assessment

/-- Construct only from an actual completed result. Unavailable host evidence
is a typed failure outside this interpretation, never an absent check. The
complete source contract binds admission, actual assessments and effects. -/
def model (known : Known) (observation : Observation) : CredentialExpirationChecking Unit Key where
  inScope := fun _ => True
  received := fun _ => True
  credential := fun _ => some known.key
  checks := fun _ credential => credential = known.key ∧ Checked known observation

theorem missing_iff (known observation) :
    ImproperCheckForCredentialExpiration (model known observation) () ↔ ¬ Checked known observation := by
  simp [ImproperCheckForCredentialExpiration, model]

theorem inspected_checks (known ignoreResult) : Checked known (inspected known ignoreResult) :=
  ⟨inspect known, List.mem_singleton_self _, rfl, rfl, decide_eq_true_iff⟩

theorem inspected_excludes_1469 (known ignoreResult) :
    ¬ ImproperCheckForCredentialExpiration (model known (inspected known ignoreResult)) () :=
  fun defect => (missing_iff known _).mp defect (inspected_checks known ignoreResult)

theorem checked_execution_excludes_1469 (environment counter request known observation)
    (completed : (evaluate .checked environment counter request).2 = .completed known observation) :
    ¬ ImproperCheckForCredentialExpiration (model known observation) () := by
  cases admitted : admit environment request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    have same : actual = known ∧ inspected actual false = observation := by
      simpa [evaluate, admitted, publish] using completed
    rcases same with ⟨rfl, rfl⟩
    exact inspected_excludes_1469 actual false

theorem inspected_expired_preserves_effect (environment counter request known)
    (admitted : admit environment request = .ok known) (expired : known.context.Expired) :
    (evaluate .checked environment counter request).1 = counter := by
  simp [evaluate, admitted, publish, inspected, inspect, expired]

theorem inspected_valid_has_effect (environment counter request known)
    (admitted : admit environment request = .ok known) (valid : ¬ known.context.Expired) :
    (evaluate .checked environment counter request).1.protectedValue = counter.protectedValue + 1 := by
  simp [evaluate, admitted, publish, inspected, inspect, valid]

theorem admission_error_preserves_evidence (program environment counter request failure history)
    (failed : admit environment request = .error failure) :
    execute program environment counter request history =
      ((counter, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

end CWE.CredentialExpirationInterpretation
