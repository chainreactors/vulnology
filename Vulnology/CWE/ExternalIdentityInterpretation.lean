import Vulnology.CWE.ExternalIdentityModel
import Vulnology.CWE.ExternalIdentityRuntime

namespace CWE.ExternalIdentityInterpretation

open ExternalIdentityInput ExternalIdentityRuntime

/-- The accepted complete inspection establishes these concrete bindings.
An application still supplies the soundness link from this protocol to actual
channel control; these comparisons alone cannot prove unforgeability. -/
def BoundResponse (known : Known) : Prop := ∃ reply, known.response = some reply ∧
  known.challenge.account = known.association.account.2.1 ∧ known.challenge.user = known.association.user ∧
  known.challenge.identifier = known.association.identifier ∧
  known.challenge.deliveredTo = some known.association.identifier ∧ reply.challenge = known.challengeKey ∧
  reply.user = known.association.user ∧ reply.nonce = known.challenge.nonce ∧
  known.challenge.issuedAt ≤ known.now ∧ known.now < known.challenge.expiresAt ∧ known.alreadyUsed = false

theorem verified_implies_bound_response (known actual) (verified : Verified known actual) : BoundResponse known := by
  have accepted := verified_implies_complete_acceptance known actual verified
  cases response : known.response with
  | none => simp [verify, inspect, fullChecks, response] at accepted
  | some reply =>
    refine ⟨reply, response, ?_⟩
    simpa [verify, inspect, fullChecks, response] using accepted

theorem verified_control_under_protocol_soundness (known actual) (controls : Association → Prop)
    (sound : BoundResponse known → controls known.association) (verified : Verified known actual) :
    controls known.association := sound (verified_implies_bound_response known actual verified)

def model (known : Known) (observation : Observation) : ExternalIdentityVerification Unit Key Nat Identifier where
  inScope _ := True
  supportsAccount _ account := account = known.association.account
  associated _ account user identifier := observation.actual = some known.association ∧
    account = known.association.account ∧ user = known.association.user ∧ identifier = known.association.identifier
  properlyVerifiesControl _ account user identifier :=
    account = known.association.account ∧ user = known.association.user ∧ identifier = known.association.identifier ∧
      Verified known observation.verification

theorem actual_association_defect_iff (known actual report failure) :
    ImproperExternalIdentityVerification (model known ⟨some known.association, actual, report, failure⟩) () ↔
      ¬ Verified known actual := by
  constructor
  · rintro ⟨_, account, user, identifier, _, ⟨_, rfl, rfl, rfl⟩, absent⟩ verified
    exact absent ⟨rfl, rfl, rfl, verified⟩
  · intro absent
    refine ⟨True.intro, known.association.account, known.association.user, known.association.identifier,
      rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    exact fun verified => absent verified.2.2.2

theorem no_association_excludes_1470 (known actual report failure) :
    ¬ ImproperExternalIdentityVerification (model known ⟨none, actual, report, failure⟩) () := by
  rintro ⟨_, _, _, _, _, ⟨impossible, _⟩, _⟩
  cases impossible

theorem covering_verification_excludes_1470 (machine known checks failAfter final observation)
    (covers : ∀ required ∈ fullChecks known, required ∈ checks)
    (completed : (perform machine known checks failAfter).2 = .completed final observation) :
    ¬ ImproperExternalIdentityVerification (model final observation) () := by
  by_cases accepted : (inspect checks).accepted = true
  · simp [perform, accepted, associate] at completed
    rcases completed with ⟨rfl, rfl⟩
    rw [actual_association_defect_iff]
    exact fun absent => absent ⟨accepted, covers, accepted⟩
  · simp [perform, accepted] at completed
    rcases completed with ⟨rfl, rfl⟩
    exact no_association_excludes_1470 _ _ _ _

theorem complete_verification_excludes_1470 (machine known failAfter final observation)
    (completed : (perform machine known (fullChecks known) failAfter).2 = .completed final observation) :
    ¬ ImproperExternalIdentityVerification (model final observation) () :=
  covering_verification_excludes_1470 _ _ _ _ _ _ (fun _ present => present) completed

theorem checked_execution_excludes_1470 (environment response machine request known observation)
    (completed : (evaluate .checked environment response machine request).2 = .completed known observation) :
    ¬ ImproperExternalIdentityVerification (model known observation) () := by
  cases admitted : admit environment response machine.consumed request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    simp only [evaluate, admitted] at completed
    exact complete_verification_excludes_1470 _ _ _ _ _ completed

theorem checked_valid_association_available (environment response machine request known)
    (admitted : admit environment response machine.consumed request = .ok known)
    (valid : (verify known).accepted = true) :
    (evaluate .checked environment response machine request).1.associations =
      machine.associations ++ [known.association] ∧
    (evaluate .checked environment response machine request).1.consumed =
      machine.consumed ++ [known.challengeKey] := by
  have accepted : (inspect (fullChecks known)).accepted = true := valid
  simp [evaluate, admitted, perform, accepted, associate]

theorem admission_error_preserves_evidence (program environment response machine request failure history)
    (failed : admit environment response machine.consumed request = .error failure) :
    execute program environment response machine request history =
      ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

theorem all_results_preserve_history (program environment response machine request history) :
    (execute program environment response machine request history).2 = history ++
      [⟨request.occurrence, summarize (evaluate program environment response machine request)⟩] := rfl

end CWE.ExternalIdentityInterpretation
