import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.CWE.AuthenticationEntryProtocol
import VulnologyExamples.AuthenticationExamples

namespace CWE.AuthenticationExecutionExamples

open AuthenticationProtocol AuthenticationEntryProtocol

abbrev authentication (run : Attempt → AuthenticationOutcome Nat) : Authentication Attempt Nat (Option Credential) where
  inScope := fun _ => True
  reached := fun _ => True
  required := fun attempt => attempt.request.identityRequired = true ∨ attempt.request.costly = true
  claimed := fun attempt => attempt.request.claim
  evidence := fun attempt => attempt.request.credential
  supports := fun attempt => AuthenticationProtocol.supports attempt.request
  check := fun attempt => (run attempt).check

abbrev execution (run : Attempt → AuthenticationOutcome Nat) : AuthenticationExecution Attempt Nat (Option Credential) Nat where
  authentication := authentication run
  actor := Attempt.actor
  legitimate := fun _ actor identity => actor = identity
  feasible := fun attempt => attempt.feasible = true
  canPresent := fun attempt actor evidence => actor = attempt.actor ∧
    (evidence = none ∨ ∃ proof, evidence = some proof ∧ proof ∈ attempt.held)
  establishes := fun attempt identity => (run attempt).established = some identity

theorem repaired_sufficient (attempt) : (authentication AuthenticationEntryProtocol.repaired).CheckSufficient attempt :=
  Decision.correct_implies_sound (Decision.correct_decide (valid attempt.request))

theorem repaired_enforces (attempt identity)
    (established : (execution AuthenticationEntryProtocol.repaired).establishes attempt identity) :
    (authentication AuthenticationEntryProtocol.repaired).check attempt = some true :=
  AuthenticationOutcome.gated_enforces _ _ identity established

theorem repaired_excludes_spoofing_with_evidence_soundness (attempt)
    (sound : ∀ identity, supports attempt.request attempt.request.credential identity → attempt.actor = identity) :
    ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) attempt :=
  sufficientEnforcedAuthentication_with_evidenceSoundness_excludes_spoofing
    (repaired_sufficient attempt) (repaired_enforces attempt) sound

theorem repaired_rejects_unsupported (attempt) (unsupported : ¬ valid attempt.request) :
    (AuthenticationEntryProtocol.repaired attempt).established = none := by
  simp [AuthenticationEntryProtocol.repaired, enter, AuthenticationOutcome.gated,
    AuthenticationProtocol.repaired, unsupported]

theorem repaired_excludes_unsupported_spoofing (attempt) (unsupported : ¬ valid attempt.request) :
    ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) attempt := by
  rintro ⟨_, _, _, _, _, _, established⟩
  change (AuthenticationEntryProtocol.repaired attempt).established = some _ at established
  rw [repaired_rejects_unsupported attempt unsupported] at established
  cases established

abbrev forged : Attempt :=
  ⟨AuthenticationExamples.invalidProof, 9, [⟨11, 7, 13, false⟩], true⟩

abbrev missing : Attempt := ⟨AuthenticationExamples.noEvidence, 9, [], true⟩

abbrev stolenCurrent : Attempt :=
  ⟨AuthenticationExamples.authentic, 9, [⟨11, 7, 13, true⟩], true⟩

theorem subject_only_permits_spoofing :
    AuthenticationSpoofing (execution AuthenticationEntryProtocol.subjectOnly) forged := by
  exact ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl, by decide,
    ⟨rfl, Or.inr ⟨⟨11, 7, 13, false⟩, rfl, by simp⟩⟩, rfl⟩

theorem weak_check_is_actually_weak :
    WeakAuthentication (authentication AuthenticationEntryProtocol.subjectOnly) forged := by
  apply weakAuthentication_iff_unsupported_acceptance.mpr
  exact ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, rfl,
    by change ¬ valid forged.request; decide⟩

theorem ignored_rejection_permits_spoofing : AuthenticationSpoofing (execution ignoredDecision) missing :=
  ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl, by decide, ⟨rfl, Or.inl rfl⟩, rfl⟩

theorem ignored_rejection_check_is_sound : (authentication ignoredDecision).CheckSufficient missing :=
  Decision.rejected_is_sound _

theorem missing_check_permits_spoofing : AuthenticationSpoofing (execution missingDecision) missing :=
  ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl, by decide, ⟨rfl, Or.inl rfl⟩, rfl⟩

theorem repaired_rejects_forged : (AuthenticationEntryProtocol.repaired forged).established = none := rfl

theorem reject_all_excludes_spoofing (attempt) :
    ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.rejectAll) attempt := by
  rintro ⟨_, _, _, _, _, _, impossible⟩
  cases impossible

theorem unattainable_evidence_not_spoofing (run attempt) :
    ¬ AuthenticationSpoofing { execution run with canPresent := fun _ _ _ => False } attempt := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  exact impossible

theorem unreachable_not_spoofing (run attempt) :
    ¬ AuthenticationSpoofing { execution run with feasible := fun _ => False } attempt := fun h => h.2.1

theorem delegated_identity_not_spoofing (run attempt) :
    ¬ AuthenticationSpoofing { execution run with legitimate := fun _ _ _ => True } attempt := by
  rintro ⟨_, _, _, _, impossible, _⟩
  exact impossible trivial

theorem no_claim_not_spoofing (run : Attempt → AuthenticationOutcome Nat) (attempt : Attempt) :
    ¬ AuthenticationSpoofing (execution run) { attempt with request := { attempt.request with claim := none } } := by
  rintro ⟨_, _, _, impossible, _⟩
  cases impossible

theorem stolen_current_proof_still_spoofs :
    AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) stolenCurrent :=
  ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl, by decide,
    ⟨rfl, Or.inr ⟨⟨11, 7, 13, true⟩, rfl, by simp⟩⟩, rfl⟩

theorem stolen_current_check_still_sufficient :
    (authentication AuthenticationEntryProtocol.repaired).CheckSufficient stolenCurrent := repaired_sufficient _

theorem stolen_current_violates_possession_soundness :
    ¬ (∀ identity, supports stolenCurrent.request stolenCurrent.request.credential identity → stolenCurrent.actor = identity) := by
  intro impossible
  have unequal : (9 : Nat) ≠ 7 := by decide
  exact unequal (impossible 7 ⟨⟨11, 7, 13, true⟩, rfl, rfl, rfl, rfl, rfl⟩)

end CWE.AuthenticationExecutionExamples
