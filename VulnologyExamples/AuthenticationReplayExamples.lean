import Vulnology.CWE.AuthenticationReplayModel
import VulnologyExamples.AuthenticationExecutionExamples

namespace CWE.AuthenticationReplayExamples

open AuthenticationProtocol AuthenticationEntryProtocol

structure Packet where
  claim : Option Nat
  credential : Option Credential
  padding : Nat
  deriving DecidableEq

abbrev original : Attempt :=
  ⟨{ AuthenticationExamples.stale with challenge := 12 }, 7, [⟨11, 7, 12, true⟩], true⟩

abbrev replay : Attempt :=
  ⟨AuthenticationExamples.stale, 9, [⟨11, 7, 12, true⟩], true⟩

/-- Packet payload excludes the server's independently selected current challenge.
The fixture assigns explicit ordered moments; it does not infer time from a nonce. -/
abbrev context (run : Attempt → AuthenticationOutcome Nat) :
    AuthenticationReplay Attempt Nat (Option Credential) Nat Packet Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  execution := AuthenticationExecutionExamples.execution run
  message := fun attempt => ⟨attempt.request.claim, attempt.request.credential, 0⟩
  material := Packet.credential
  target := fun attempt => attempt.request.issuer
  moment := fun attempt => if attempt = original then 0 else 1
  captured := fun attempt actor => attempt = original ∧ actor = 9
  minorChange := fun first second => first.claim = second.claim ∧ first.credential = second.credential
  replayAuthorized := fun _ _ => False

theorem original_is_authenticated : (context AuthenticationEntryProtocol.omitChallenge).AuthenticatedOriginal original := by
  refine ⟨trivial, trivial, rfl, 7, rfl, ?_, rfl, rfl⟩
  exact ⟨⟨11, 7, 12, true⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem stale_replay_establishes_identity :
    AuthenticationSpoofing (context AuthenticationEntryProtocol.omitChallenge).execution replay := by
  exact ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl, by decide,
    ⟨rfl, Or.inr ⟨⟨11, 7, 12, true⟩, rfl, by simp⟩⟩, rfl⟩

theorem capture_replay_witness : CaptureReplay (context AuthenticationEntryProtocol.omitChallenge) original replay where
  originalAuthenticated := original_is_authenticated
  establishment := by
    rcases stale_replay_establishes_identity with ⟨applies, feasible, identity, claimed, _, presentable, established⟩
    exact ⟨applies, feasible, identity, claimed, presentable, established⟩
  unauthorizedReuse := id
  captured := ⟨rfl, rfl⟩
  originalMaterial := rfl
  replayMaterial := rfl
  sameTarget := rfl
  later := by
    change (if original = original then 0 else 1) < (if replay = original then 0 else 1)
    decide
  replayed := Or.inl rfl
  sameIdentity := rfl

theorem minor_change_replay_witness :
    CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with
      message := fun attempt => ⟨attempt.request.claim, attempt.request.credential, if attempt = original then 0 else 1⟩ }
      original replay where
  originalAuthenticated := original_is_authenticated
  establishment := capture_replay_witness.establishment
  unauthorizedReuse := id
  captured := ⟨rfl, rfl⟩
  originalMaterial := rfl
  replayMaterial := rfl
  sameTarget := rfl
  later := by
    change (if original = original then 0 else 1) < (if replay = original then 0 else 1)
    decide
  replayed := Or.inr ⟨rfl, rfl⟩
  sameIdentity := rfl

theorem repaired_excludes_unsupported_for_policy (approvedReuse : Attempt → Attempt → Prop) (prior attempt)
    (unsupported : ¬ valid attempt.request) :
    ¬ CaptureReplay { context AuthenticationEntryProtocol.repaired with replayAuthorized := approvedReuse } prior attempt := by
  apply enforcedSufficientAuthentication_excludes_unsupportedReplay
    (AuthenticationExecutionExamples.repaired_sufficient attempt)
    (AuthenticationExecutionExamples.repaired_enforces attempt)
  exact unsupported

theorem repaired_excludes_unsupported (prior attempt)
    (unsupported : ¬ valid attempt.request) :
    ¬ CaptureReplay (context AuthenticationEntryProtocol.repaired) prior attempt :=
  repaired_excludes_unsupported_for_policy (fun _ _ => False) prior attempt unsupported

theorem repaired_excludes_stale_capture_replay :
    ¬ CaptureReplay (context AuthenticationEntryProtocol.repaired) original replay :=
  repaired_excludes_unsupported original replay (by decide)

theorem repaired_accepts_fresh_original : (AuthenticationEntryProtocol.repaired original).established = some 7 := rfl

theorem no_capture_not_replay :
    ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with captured := fun _ _ => False } original replay :=
  noCapture_excludes_replay id

theorem wrong_server_not_replay :
    ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with
      target := fun attempt => if attempt = original then 11 else 99 } original replay :=
  differentTarget_excludes_replay (by decide)

theorem unordered_not_replay :
    ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with moment := fun _ => 0 } original replay :=
  fun attack => Nat.lt_irrefl 0 attack.later

theorem same_occurrence_not_replay (run attempt) : ¬ CaptureReplay (context run) attempt attempt :=
  fun attack => (context run).irreflexive _ attack.later

theorem original_not_authenticated_not_replay (run prior attempt)
    (unauthenticated : ¬ (context run).AuthenticatedOriginal prior) :
    ¬ CaptureReplay (context run) prior attempt := fun attack => unauthenticated attack.originalAuthenticated

theorem arbitrary_substitution_not_replay :
    ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with
      message := fun attempt => if attempt = original then ⟨some 7, original.request.credential, 0⟩
        else ⟨some 99, replay.request.credential, 0⟩ } original replay := by
  intro attack
  rcases attack.replayed with same | changed
  · have equal := congrArg Packet.claim same
    simp [context] at equal
  · have impossible : (some 7 : Option Nat) ≠ some 99 := by decide
    exact impossible (by simpa [context] using changed.1)

abbrev reusedChallenge : Attempt := { replay with request := { replay.request with challenge := 12 } }

theorem nonce_reuse_capture_replay : CaptureReplay (context AuthenticationEntryProtocol.repaired) original reusedChallenge where
  originalAuthenticated := by
    refine ⟨trivial, trivial, rfl, 7, rfl, ?_, rfl, rfl⟩
    exact ⟨⟨11, 7, 12, true⟩, rfl, rfl, rfl, rfl, rfl⟩
  establishment := by
    exact ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl,
      ⟨rfl, Or.inr ⟨⟨11, 7, 12, true⟩, rfl, by simp⟩⟩, rfl⟩
  unauthorizedReuse := id
  captured := ⟨rfl, rfl⟩
  originalMaterial := rfl
  replayMaterial := rfl
  sameTarget := rfl
  later := by
    change (if original = original then 0 else 1) < (if reusedChallenge = original then 0 else 1)
    decide
  replayed := Or.inl rfl
  sameIdentity := rfl

abbrev ownerReplay : Attempt := { replay with actor := 7 }

abbrev ownerContext := { context AuthenticationEntryProtocol.omitChallenge with
  captured := fun attempt actor => attempt = original ∧ actor = 7 }

theorem owner_identity_is_legitimate :
    ownerContext.execution.legitimate ownerReplay (ownerContext.execution.actor ownerReplay) 7 := rfl

theorem owner_material_is_unsupported : ¬ valid ownerReplay.request := by decide

theorem owner_stale_capture_replay : CaptureReplay ownerContext original ownerReplay where
  originalAuthenticated := original_is_authenticated
  establishment := ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl,
    ⟨rfl, Or.inr ⟨⟨11, 7, 12, true⟩, rfl, by simp⟩⟩, rfl⟩
  unauthorizedReuse := id
  captured := ⟨rfl, rfl⟩
  originalMaterial := rfl
  replayMaterial := rfl
  sameTarget := rfl
  later := by
    change (if original = original then 0 else 1) < (if ownerReplay = original then 0 else 1)
    decide
  replayed := Or.inl rfl
  sameIdentity := rfl

theorem owner_replay_is_not_spoofing : ¬ AuthenticationSpoofing ownerContext.execution ownerReplay := by
  rintro ⟨_, _, identity, claimed, illegitimate, _, _⟩
  have equal : identity = 7 := Option.some.inj claimed.symm
  subst identity
  exact illegitimate rfl

abbrev originalBearer : Bool := false
abbrev ownerBearer : Bool := true

/-- Both actual occurrences carry exactly the same authenticated request.
Occurrence identity and time remain separate from request/context values. -/
abbrev bearerAttempt (_ : Bool) : Attempt := original

abbrev authorizedContext : AuthenticationReplay Bool Nat (Option Credential) Nat Packet Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  execution := (AuthenticationExecutionExamples.execution AuthenticationEntryProtocol.repaired).onOccurrences bearerAttempt
  message := fun occurrence => ⟨(bearerAttempt occurrence).request.claim, (bearerAttempt occurrence).request.credential, 0⟩
  material := Packet.credential
  target := fun occurrence => (bearerAttempt occurrence).request.issuer
  moment := fun occurrence => if occurrence then 1 else 0
  captured := fun occurrence actor => occurrence = originalBearer ∧ actor = 7
  minorChange := fun first second => first.claim = second.claim ∧ first.credential = second.credential
  replayAuthorized := fun prior occurrence => prior = originalBearer ∧ occurrence = ownerBearer

theorem bearer_occurrences_are_distinct : originalBearer ≠ ownerBearer := by decide

theorem bearer_requests_are_identical : bearerAttempt originalBearer = bearerAttempt ownerBearer := rfl

theorem owner_bearer_without_reuse_permission :
    CaptureReplay { authorizedContext with replayAuthorized := fun _ _ => False } originalBearer ownerBearer where
  originalAuthenticated := by
    refine ⟨trivial, trivial, rfl, 7, rfl, ?_, rfl, rfl⟩
    exact ⟨⟨11, 7, 12, true⟩, rfl, rfl, rfl, rfl, rfl⟩
  establishment := ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl,
    ⟨rfl, Or.inr ⟨⟨11, 7, 12, true⟩, rfl, by simp⟩⟩, rfl⟩
  unauthorizedReuse := id
  captured := ⟨rfl, rfl⟩
  originalMaterial := rfl
  replayMaterial := rfl
  sameTarget := rfl
  later := by change (0 : Nat) < 1; decide
  replayed := Or.inl rfl
  sameIdentity := rfl

theorem authorized_owner_bearer_reuse :
    (AuthenticationEntryProtocol.repaired (bearerAttempt ownerBearer)).established = some 7 ∧
      ¬ CaptureReplay authorizedContext originalBearer ownerBearer :=
  ⟨rfl, authorizedReuse_excludes_captureReplay ⟨rfl, rfl⟩⟩

theorem repaired_excludes_owner_stale_replay :
    ¬ CaptureReplay { ownerContext with execution := AuthenticationExecutionExamples.execution AuthenticationEntryProtocol.repaired }
      original ownerReplay := by
  apply enforcedSufficientAuthentication_excludes_unsupportedReplay
    (AuthenticationExecutionExamples.repaired_sufficient ownerReplay)
    (AuthenticationExecutionExamples.repaired_enforces ownerReplay)
  exact owner_material_is_unsupported

end CWE.AuthenticationReplayExamples
