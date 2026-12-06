import Vulnology.CWE.ContinuingRevocationModel
import Vulnology.CWE.ContinuingRevocationProtocol

namespace CWE.ContinuingRevocationExamples

open ContinuingRevocationProtocol

inductive Occurrence where
  | initial | revoked | action
  deriving DecidableEq

abbrev snapshot (request : ContinuedRequest) : Occurrence → CertificateProtocol.Request
  | .initial => request.initialSnapshot
  | .revoked => request.revocationSnapshot
  | .action => request.currentSnapshot

abbrev model (run : Operation) (request : ContinuedRequest) : ContinuingRevocation Occurrence CertificateProtocol.Certificate Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  revocation := {
    site := {
      inScope := fun _ => True
      received := fun occurrence => occurrence ≠ .action ∨ request.requested = true
      mustValidate := fun occurrence => occurrence = .initial ∨ (occurrence = .action ∧ request.privileged = true)
      check := fun occurrence => match occurrence with
        | .initial => (run request).initialCheck
        | .revoked => none
        | .action => effectiveLaterCheck request (run request) }
    certificate := fun occurrence => (snapshot request occurrence).leaf
    status := fun occurrence => CertificateProtocol.status (snapshot request occurrence)
    unknownAllowed := fun occurrence => (snapshot request occurrence).allowUnknown = true }
  moment := fun occurrence => (snapshot request occurrence).now
  initial := fun occurrence => occurrence = .initial
  continues := fun earlier later => earlier = .initial ∧ later = .action ∧ request.initialSession = request.currentSession
  privileged := fun occurrence => occurrence = .action ∧ request.privileged = true
  executed := fun occurrence => occurrence = .action ∧
    (run request).protectedAfter ≠ request.protectedBefore

theorem repaired_effective (request : ContinuedRequest) :
    effectiveLaterCheck request (repaired request) =
      some (decide (CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf)) := by
  simp [effectiveLaterCheck, repaired, fromCurrentView, finish]

theorem repaired_current_correct (request : ContinuedRequest) :
    (model repaired request).revocation.validation.validation.Correct .action := by
  change Decision.Correct (CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf)
    (effectiveLaterCheck request (repaired request))
  rw [repaired_effective]
  exact Decision.correct_decide _

theorem current_view_effect_requires_permission (request : ContinuedRequest) (verdict : Bool)
    (changed : (fromCurrentView request verdict).protectedAfter ≠ request.protectedBefore) :
    (fromCurrentView request verdict).admitted = true := by
  cases gate : permit request
      (some (decide (CertificateProtocol.revocationValid request.initialSnapshot request.initialSnapshot.leaf))) (some verdict) with
  | false => simp [fromCurrentView, finish, gate] at changed
  | true => simp [fromCurrentView, finish, gate]

theorem repaired_enforces (request : ContinuedRequest) :
    (model repaired request).executed .action → (model repaired request).revocation.site.check .action = some true := by
  rintro ⟨_, changed⟩
  have performed := current_view_effect_requires_permission request
    (decide (CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf)) changed
  change effectiveLaterCheck request (repaired request) = some true
  rw [repaired_effective]
  simp [repaired, fromCurrentView, finish, permit] at performed
  simp [performed.2]

theorem repaired_excludes_missing (request : ContinuedRequest) :
    ¬ MissingPostInitialRevocationCheck (model repaired request) .initial .action :=
  performedPostInitialCheck_excludes_missingRevocationCheck ⟨_, repaired_effective request⟩

theorem repaired_excludes_execution (request : ContinuedRequest) :
    ¬ PostInitialRevocationExecution (model repaired request) .initial .revoked .action :=
  currentRevocationCheck_with_enforcement_excludes_postRevocationExecution
    (repaired_current_correct request) (repaired_enforces request)

abbrev leaf : CertificateProtocol.Certificate := ⟨7, 20, 21, 30, 31, true, false, true, 40, 0, 100⟩

abbrev initialSnapshot : CertificateProtocol.Request :=
  ⟨leaf, [], [], [], 40, 1, [], true, false⟩

abbrev revokedSnapshot : CertificateProtocol.Request :=
  { initialSnapshot with now := 2, revoked := [(30, 7)] }

abbrev currentSnapshot : CertificateProtocol.Request := { revokedSnapshot with now := 3 }

abbrev scenario : ContinuedRequest := ⟨initialSnapshot, revokedSnapshot, currentSnapshot, 5, 5, true, true, 0⟩

theorem later_applies (run : Operation)
    (checked : ∃ decision, (run scenario).initialCheck = some decision) :
    (model run scenario).LaterApplies .initial .action := by
  exact ⟨⟨rfl, trivial, Or.inl (by decide), checked⟩,
    ⟨trivial, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, rfl⟩, rfl, by change (1 : Nat) < 3; decide, rfl, rfl⟩

theorem execution_witness (run : Operation) (initial : (run scenario).initialCheck = some true)
    (effect : (run scenario).protectedAfter = scenario.protectedBefore + 1) :
    PostInitialRevocationExecution (model run scenario) .initial .revoked .action where
  applies := later_applies run ⟨true, initial⟩
  initialAccepted := initial
  initiallyGood := rfl
  sameRevokedCertificate := rfl
  laterRevoked := by change (1 : Nat) < 2; decide
  effectiveByAction := Or.inl (by change (2 : Nat) < 3; decide)
  revokedStatus := rfl
  stillRevoked := rfl
  executed := ⟨rfl, by rw [effect]; exact Nat.ne_of_gt (Nat.lt_succ_self _)⟩

theorem cached_missing : MissingPostInitialRevocationCheck (model cached scenario) .initial .action :=
  ⟨later_applies cached ⟨true, rfl⟩, rfl⟩

theorem cached_execution : MissingRevocationCheckAfterRevocationExecution (model cached scenario) .initial .revoked .action :=
  ⟨cached_missing, execution_witness cached rfl rfl⟩

theorem old_snapshot_is_missing :
    MissingRevocationCheckAfterRevocationExecution (model oldSnapshot scenario) .initial .revoked .action :=
  ⟨⟨later_applies oldSnapshot ⟨true, rfl⟩, rfl⟩, execution_witness oldSnapshot rfl rfl⟩

theorem wrong_certificate_is_missing :
    MissingRevocationCheckAfterRevocationExecution (model wrongCertificate scenario) .initial .revoked .action :=
  ⟨⟨later_applies wrongCertificate ⟨true, rfl⟩, rfl⟩, execution_witness wrongCertificate rfl rfl⟩

theorem same_serial_wrong_issuer_is_missing :
    MissingRevocationCheckAfterRevocationExecution (model otherIssuer scenario) .initial .revoked .action :=
  ⟨⟨later_applies otherIssuer ⟨true, rfl⟩, rfl⟩, execution_witness otherIssuer rfl rfl⟩

theorem recheck_rejects_revoked : (repaired scenario).admitted = false := rfl

theorem ignored_recheck_is_still_execution :
    PostInitialRevocationExecution (model ignoredRejection scenario) .initial .revoked .action :=
  execution_witness ignoredRejection rfl rfl

theorem ignored_recheck_not_missing :
    ¬ MissingPostInitialRevocationCheck (model ignoredRejection scenario) .initial .action :=
  performedPostInitialCheck_excludes_missingRevocationCheck ⟨false, rfl⟩

theorem blocked_defect_without_execution :
    MissingPostInitialRevocationCheck (model blocked scenario) .initial .action ∧
    ¬ PostInitialRevocationExecution (model blocked scenario) .initial .revoked .action :=
  ⟨cached_missing, fun attack => attack.executed.2 rfl⟩

theorem different_certificate_excludes (run request)
    (different : (model run request).revocation.certificate .initial ≠ (model run request).revocation.certificate .action) :
    ¬ MissingPostInitialRevocationCheck (model run request) .initial .action :=
  fun missing => different missing.1.2.2.2.1

theorem unrelated_session_excludes (run request)
    (different : request.initialSession ≠ request.currentSession) :
    ¬ MissingPostInitialRevocationCheck (model run request) .initial .action :=
  fun missing => different missing.1.2.2.1.2.2

theorem no_initial_check_excludes (run request) (missing : (run request).initialCheck = none) :
    ¬ MissingPostInitialRevocationCheck (model run request) .initial .action := by
  rintro ⟨⟨⟨_, _, _, decision, present⟩, _⟩, _⟩
  change (run request).initialCheck = some decision at present
  rw [missing] at present
  cases present

theorem action_not_privileged_excludes (run request) (ordinary : request.privileged = false) :
    ¬ MissingPostInitialRevocationCheck (model run request) .initial .action := by
  intro missing
  have privileged : request.privileged = true := missing.1.2.2.2.2.2.2
  rw [ordinary] at privileged
  cases privileged

theorem not_executed_excludes (run request)
    (notExecuted : (run request).protectedAfter = request.protectedBefore) :
    ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action :=
  fun attack => attack.executed.2 notExecuted

theorem certificate_not_revoked_excludes (run request)
    (notRevoked : CertificateProtocol.status request.currentSnapshot request.currentSnapshot.leaf ≠ .revoked) :
    ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action :=
  fun attack => notRevoked attack.stillRevoked

theorem revocation_after_action_excludes (run request)
    (later : request.currentSnapshot.now < request.revocationSnapshot.now) :
    ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action := by
  intro attack
  rcases attack.effectiveByAction with earlier | same
  · exact Nat.lt_irrefl _ (Nat.lt_trans later earlier)
  · exact Nat.ne_of_lt later same.symm

theorem already_revoked_initially_excludes (run request)
    (revoked : CertificateProtocol.status request.initialSnapshot request.initialSnapshot.leaf = .revoked) :
    ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action := by
  intro attack
  have good := attack.initiallyGood
  change CertificateProtocol.status request.initialSnapshot request.initialSnapshot.leaf = .good at good
  rw [revoked] at good
  cases good

theorem current_view_verdict_is_checked (request : ContinuedRequest) (verdict : Bool) :
    ¬ MissingPostInitialRevocationCheck (model (fun request => fromCurrentView request verdict) request) .initial .action := by
  apply performedPostInitialCheck_excludes_missingRevocationCheck
  refine ⟨verdict, ?_⟩
  change effectiveLaterCheck request (fromCurrentView request verdict) = some verdict
  simp [effectiveLaterCheck, fromCurrentView, finish]

theorem correct_refreshed_view_excludes_execution (request : ContinuedRequest) (verdict : Bool)
    (agrees : Decision.Agrees (CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf) verdict) :
    ¬ PostInitialRevocationExecution (model (fun request => fromCurrentView request verdict) request) .initial .revoked .action := by
  apply currentRevocationCheck_with_enforcement_excludes_postRevocationExecution
  · change Decision.Correct (CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf)
      (effectiveLaterCheck request (fromCurrentView request verdict))
    exact ⟨verdict, by simp [effectiveLaterCheck, fromCurrentView, finish], agrees⟩
  · rintro ⟨_, changed⟩
    have performed := current_view_effect_requires_permission request verdict changed
    change effectiveLaterCheck request (fromCurrentView request verdict) = some true
    simp [effectiveLaterCheck, fromCurrentView, finish]
    simp [fromCurrentView, finish, permit] at performed
    exact performed.2

theorem revoked_certificate_must_match (run request)
    (different : request.revocationSnapshot.leaf ≠ request.currentSnapshot.leaf) :
    ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action :=
  fun attack => different attack.sameRevokedCertificate

theorem revocation_not_later_excludes (run request)
    (notLater : request.revocationSnapshot.now ≤ request.initialSnapshot.now) :
    ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action :=
  fun attack => Nat.not_lt_of_ge notLater attack.laterRevoked

theorem effective_at_action_time_still_execution :
    PostInitialRevocationExecution
      (model cached { scenario with revocationSnapshot := currentSnapshot }) .initial .revoked .action where
  applies := later_applies cached ⟨true, rfl⟩
  initialAccepted := rfl
  initiallyGood := rfl
  sameRevokedCertificate := rfl
  laterRevoked := by change (1 : Nat) < 3; decide
  effectiveByAction := Or.inr rfl
  revokedStatus := rfl
  stillRevoked := rfl
  executed := ⟨rfl, by decide⟩

theorem allowing_unknown_does_not_allow_known_revocation :
    (repaired { scenario with currentSnapshot := { currentSnapshot with allowUnknown := true } }).admitted = false := rfl

theorem incomplete_unknown_strictly_denied :
    (repaired { scenario with currentSnapshot := { currentSnapshot with revoked := [], revocationComplete := false } }).admitted = false := rfl

theorem current_not_revoked_allows_valid_operation :
    (repaired { scenario with currentSnapshot := { currentSnapshot with revoked := [] } }).admitted = true := rfl

theorem relabelled_old_verdict_still_executes :
    PostInitialRevocationExecution (model relabelledCache scenario) .initial .revoked .action :=
  execution_witness relabelledCache rfl rfl

theorem relabelled_check_is_incorrect :
    ¬ (model relabelledCache scenario).revocation.validation.validation.Correct .action := by
  change ¬ Decision.Correct (CertificateProtocol.revocationValid currentSnapshot leaf) (some true)
  intro correct
  have invalid : ¬ CertificateProtocol.revocationValid currentSnapshot leaf := by decide
  exact invalid (Decision.accepted_implies_property correct rfl)

theorem permission_without_effect_not_execution :
    ¬ PostInitialRevocationExecution
      (model (fun request => { cached request with protectedAfter := request.protectedBefore }) scenario)
      .initial .revoked .action := by
  exact fun attack => attack.executed.2 rfl

theorem denied_preserves_protected_state (request : ContinuedRequest)
    (denied : (repaired request).admitted = false) :
    (repaired request).protectedAfter = request.protectedBefore := by
  change (if (repaired request).admitted then request.protectedBefore + 1 else request.protectedBefore) = request.protectedBefore
  rw [denied]
  rfl

theorem effect_despite_denial_report_is_execution :
    PostInitialRevocationExecution
      (model (fun request => { cached request with admitted := false }) scenario) .initial .revoked .action :=
  execution_witness _ rfl rfl

end CWE.ContinuingRevocationExamples
