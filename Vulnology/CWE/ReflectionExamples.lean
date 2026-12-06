import Vulnology.CWE.ReflectionModel
import Vulnology.CWE.ReflectionProtocol

namespace CWE.ReflectionExamples

open ReflectionProtocol

abbrev protectedProof (separated : Bool) (direction : ReflectionDirection) (key challenge : Nat) : Proof :=
  if separated then match direction with | .server => serverProof key challenge | .peer => peerProof key challenge
  else sharedProof key challenge

abbrev execution (separated : Bool) (setup : Setup) (transcript : Transcript) :
    AuthenticationExecution ExchangeEvent Nat (Option Proof) Nat where
  authentication := {
    inScope := fun event => event ∈ transcript.events
    reached := fun event => event ∈ transcript.events
    required := fun event => event.role = .peerProof
    claimed := ExchangeEvent.claimed
    evidence := ExchangeEvent.response
    supports := fun event evidence identity =>
      evidence = some (protectedProof separated .peer event.key event.challenge) ∧ event.claimed = some identity
    check := fun event => if event.role = .peerProof then transcript.outcome.check else none }
  actor := ExchangeEvent.actor
  legitimate := fun _ actor identity => actor = identity
  feasible := fun _ => setup.feasible = true
  canPresent := fun event actor evidence => actor = event.actor ∧ setup.replyVisible = true ∧
    ∃ reply ∈ transcript.events, reply.role = .serverProof ∧ reply.actor = actor ∧ reply.response = evidence
  establishes := fun event identity => event ∈ transcript.events ∧ event.role = .peerProof ∧
    transcript.outcome.established = some identity

abbrev model (separated : Bool) (setup : Setup) (transcript : Transcript) :
    AuthenticationReflection ExchangeEvent Nat Nat Nat Nat Nat Proof Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  execution := execution separated setup transcript
  issued := fun event => event ∈ transcript.events
  role := ExchangeEvent.role
  connection := ExchangeEvent.connection
  target := ExchangeEvent.target
  key := ExchangeEvent.key
  challenge := ExchangeEvent.challenge
  response := ExchangeEvent.response
  source := fun event => sourceEvent transcript.events event.source
  pending := fun event => sourceEvent transcript.events event.pending
  moment := ExchangeEvent.moment
  canQuery := fun event actor => event ∈ transcript.events ∧ event.role = .peerChallenge ∧
    event.actor = actor ∧ setup.oracleEnabled = true
  observed := fun event actor proof => event ∈ transcript.events ∧ event.role = .serverProof ∧
    event.actor = actor ∧ event.response = some proof ∧ setup.replyVisible = true
  knowsKey := fun actor key => actor = setup.actor ∧ key = setup.originalKey ∧ setup.knowsKey = true
  trusted := fun target identity key => target = setup.target ∧ identity = setup.identity ∧ key = setup.originalKey
  keyed := fun direction key challenge proof => proof = protectedProof separated direction key challenge

abbrev sample : Setup := ⟨10, 20, 5, 5, 7, 7, 9, 11, 11, 13, .reflect, true, true, true, false⟩

abbrev weakModel := model false sample (shared sample)
abbrev fixedModel := model true sample (repaired sample)
abbrev ignoredModel := model true sample (ignored sample)
abbrev wrongRoleModel := model true sample (wrongRole sample)

theorem shared_spoofing : AuthenticationSpoofing weakModel.execution (submission sharedProof sample) := by
  refine ⟨⟨by decide, by decide, rfl⟩, rfl, 7, rfl, by decide, ?_, ?_⟩
  · exact ⟨rfl, rfl, reply sharedProof sample, by decide, rfl, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl⟩

theorem shared_reflection :
    AuthenticationReflectionAttack weakModel (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) where
  spoofing := shared_spoofing
  actual := ⟨by decide, by decide, by decide, by decide⟩
  roles := ⟨rfl, rfl, rfl, rfl⟩
  originalConnection := rfl
  oracleConnection := rfl
  differentConnections := by decide
  sameTarget := ⟨rfl, rfl, rfl⟩
  sameKey := ⟨rfl, rfl, rfl⟩
  sameIdentity := rfl
  sameChallenge := ⟨rfl, rfl, rfl⟩
  querySource := rfl
  replySource := rfl
  acceptedSource := rfl
  pendingChallenge := rfl
  ordered := by
    change (0 : Nat) < 1 ∧ (1 : Nat) < 2 ∧ (2 : Nat) < 3
    decide
  queryCapability := ⟨by decide, rfl, rfl, rfl⟩
  sameActor := rfl
  withoutKey := by rintro ⟨_, _, impossible⟩; cases impossible
  trustedClaim := ⟨7, rfl, rfl, rfl, rfl⟩
  targetResponse := ⟨sharedProof 11 13, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

theorem server_proof_ne_peer (serverKey serverChallenge peerKey peerChallenge : Nat) :
    serverProof serverKey serverChallenge ≠ peerProof peerKey peerChallenge := by
  intro impossible
  cases impossible

theorem protected_roles_are_separated (key challenge proof) :
    proof = protectedProof true .server key challenge → ¬ proof = protectedProof true .peer key challenge := by
  intro server peer
  exact server_proof_ne_peer key challenge key challenge (server.symm.trans peer)

theorem peer_interpretation (setup transcript event proof identity)
    (supported : (execution true setup transcript).authentication.supports event (some proof) identity) :
    (model true setup transcript).keyed .peer event.key event.challenge proof :=
  Option.some.inj supported.1

theorem peer_check_enforces (identity key challenge proof established)
    (accepted : (checkPeer identity key challenge proof).established = some established) :
    (checkPeer identity key challenge proof).check = some true :=
  AuthenticationOutcome.gated_enforces _ _ established accepted

theorem legitimate_peer_accepted (identity key challenge) :
    (checkPeer identity key challenge (peerProof key challenge)).established = some identity := by
  simp [checkPeer, AuthenticationOutcome.gated]

theorem reflected_server_rejected (identity serverKey serverChallenge peerKey peerChallenge) :
    (checkPeer identity peerKey peerChallenge (serverProof serverKey serverChallenge)).established = none := by
  simp [checkPeer, AuthenticationOutcome.gated, server_proof_ne_peer]

theorem repaired_rejects_reflection_all_setups (setup) : (repaired setup).outcome.established = none := by
  unfold repaired withEndpoints
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact reflected_server_rejected _ _ _ _ _

theorem repaired_excludes_all_selected_events (setup original query reply accepted) :
    ¬ AuthenticationReflectionAttack (model true setup (repaired setup)) original query reply accepted := by
  intro attack
  rcases attack.spoofing with ⟨_, _, _, _, _, _, _, _, impossible⟩
  rw [repaired_rejects_reflection_all_setups setup] at impossible
  cases impossible

theorem sample_fixed_check_is_sound : fixedModel.execution.authentication.CheckSufficient (submission serverProof sample) :=
  Decision.rejected_is_sound _

theorem role_separation_excludes_sample :
    ¬ AuthenticationReflectionAttack fixedModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample) := by
  apply separatedProofRoles_exclude_authenticationReflection
  · exact protected_roles_are_separated
  · exact sample_fixed_check_is_sound
  · intro identity established
    rcases established with ⟨_, _, impossible⟩
    change (repaired sample).outcome.established = some identity at impossible
    rw [repaired_rejects_reflection_all_setups sample] at impossible
    cases impossible
  · exact peer_interpretation sample (repaired sample) (submission serverProof sample)

theorem ignored_sound_rejection_still_spoofs :
    AuthenticationSpoofing ignoredModel.execution (submission serverProof sample) := by
  refine ⟨⟨by decide, by decide, rfl⟩, rfl, 7, rfl, by decide, ?_, ?_⟩
  · exact ⟨rfl, rfl, reply serverProof sample, by decide, rfl, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl⟩

theorem ignored_reflection :
    AuthenticationReflectionAttack ignoredModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample) where
  spoofing := ignored_sound_rejection_still_spoofs
  actual := ⟨by decide, by decide, by decide, by decide⟩
  roles := ⟨rfl, rfl, rfl, rfl⟩
  originalConnection := rfl
  oracleConnection := rfl
  differentConnections := by decide
  sameTarget := ⟨rfl, rfl, rfl⟩
  sameKey := ⟨rfl, rfl, rfl⟩
  sameIdentity := rfl
  sameChallenge := ⟨rfl, rfl, rfl⟩
  querySource := rfl
  replySource := rfl
  acceptedSource := rfl
  pendingChallenge := rfl
  ordered := by
    change (0 : Nat) < 1 ∧ (1 : Nat) < 2 ∧ (2 : Nat) < 3
    decide
  queryCapability := ⟨by decide, rfl, rfl, rfl⟩
  sameActor := rfl
  withoutKey := by rintro ⟨_, _, impossible⟩; cases impossible
  trustedClaim := ⟨7, rfl, rfl, rfl, rfl⟩
  targetResponse := ⟨serverProof 11 13, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

theorem ignored_check_is_sound : ignoredModel.execution.authentication.CheckSufficient (submission serverProof sample) :=
  Decision.rejected_is_sound _

theorem wrong_role_spoofing :
    AuthenticationSpoofing wrongRoleModel.execution (submission serverProof sample) := by
  refine ⟨⟨by decide, by decide, rfl⟩, rfl, 7, rfl, by decide, ?_, ?_⟩
  · exact ⟨rfl, rfl, reply serverProof sample, by decide, rfl, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl⟩

theorem wrong_role_reflection :
    AuthenticationReflectionAttack wrongRoleModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample) where
  spoofing := wrong_role_spoofing
  actual := ⟨by decide, by decide, by decide, by decide⟩
  roles := ⟨rfl, rfl, rfl, rfl⟩
  originalConnection := rfl
  oracleConnection := rfl
  differentConnections := by decide
  sameTarget := ⟨rfl, rfl, rfl⟩
  sameKey := ⟨rfl, rfl, rfl⟩
  sameIdentity := rfl
  sameChallenge := ⟨rfl, rfl, rfl⟩
  querySource := rfl
  replySource := rfl
  acceptedSource := rfl
  pendingChallenge := rfl
  ordered := by
    change (0 : Nat) < 1 ∧ (1 : Nat) < 2 ∧ (2 : Nat) < 3
    decide
  queryCapability := ⟨by decide, rfl, rfl, rfl⟩
  sameActor := rfl
  withoutKey := by rintro ⟨_, _, impossible⟩; cases impossible
  trustedClaim := ⟨7, rfl, rfl, rfl, rfl⟩
  targetResponse := ⟨serverProof 11 13, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

theorem wrong_role_check_is_not_sound :
    ¬ wrongRoleModel.execution.authentication.CheckSufficient (submission serverProof sample) := by
  intro sufficient
  rcases Decision.sound_accepted_implies_property sufficient rfl with ⟨_, _, unsupported⟩
  have impossible := unsupported.1
  cases impossible

theorem unrelated_nonce_equality_still_authenticates :
    let setup := { sample with choice := .unrelated sample.challenge }
    (shared setup).outcome.established = some setup.identity := rfl

theorem unrelated_nonce_equality_not_reflection :
    let setup := { sample with choice := .unrelated sample.challenge }
    ¬ AuthenticationReflectionAttack (model false setup (shared setup))
      (first setup) (query setup) (reply sharedProof setup) (submission sharedProof setup) := by
  apply disconnectedQuery_excludes_authenticationReflection
  decide

theorem unobserved_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with observed := fun _ _ _ => False }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) := by
  intro attack
  rcases attack.targetResponse with ⟨_, _, _, _, _, impossible⟩
  exact impossible

theorem unordered_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with moment := fun _ => 0 }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => Nat.lt_irrefl _ attack.ordered.1

theorem absent_acceptance_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with issued := fun event => event.role ≠ .peerProof }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => attack.actual.2.2.2 rfl

theorem single_connection_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with connection := fun _ => 10 }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => attack.differentConnections rfl

theorem absent_pending_challenge_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with pending := fun _ => none }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) := by
  intro attack
  cases attack.pendingChallenge

theorem missing_source_is_not_invented :
    sourceEvent (shared sample).events (some 99) = none := rfl

theorem wrong_key_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with key := fun event => if event.role = .serverProof then 99 else event.key }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => (by decide : (99 : Nat) ≠ 11) attack.sameKey.2.2

theorem wrong_original_key_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with key := fun event => if event.role = .serverChallenge then 99 else event.key }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => (by decide : (99 : Nat) ≠ 11) attack.sameKey.1

theorem wrong_query_key_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with key := fun event => if event.role = .peerChallenge then 99 else event.key }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => (by decide : (99 : Nat) ≠ 11) attack.sameKey.2.1

theorem wrong_original_identity_not_reflection :
    ¬ AuthenticationReflectionAttack
      { weakModel with execution := { weakModel.execution with authentication :=
        { weakModel.execution.authentication with claimed := fun event =>
          if event.role = .serverChallenge then some 99 else event.claimed } } }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => (by decide : some (99 : Nat) ≠ some 7) attack.sameIdentity

abbrev otherIdentitySetup := { sample with oracleIdentity := 99 }
abbrev otherIdentityModel := model false otherIdentitySetup (shared otherIdentitySetup)

theorem shared_key_across_identities_spoofing :
    AuthenticationSpoofing otherIdentityModel.execution (submission sharedProof otherIdentitySetup) := by
  refine ⟨⟨by decide, by decide, rfl⟩, rfl, 7, rfl, by decide, ?_, ?_⟩
  · exact ⟨rfl, rfl, reply sharedProof otherIdentitySetup, by decide, rfl, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl⟩

theorem shared_key_across_identities_reflection :
    AuthenticationReflectionAttack otherIdentityModel
      (first otherIdentitySetup) (query otherIdentitySetup) (reply sharedProof otherIdentitySetup)
      (submission sharedProof otherIdentitySetup) where
  spoofing := shared_key_across_identities_spoofing
  actual := ⟨by decide, by decide, by decide, by decide⟩
  roles := ⟨rfl, rfl, rfl, rfl⟩
  originalConnection := rfl
  oracleConnection := rfl
  differentConnections := by decide
  sameTarget := ⟨rfl, rfl, rfl⟩
  sameKey := ⟨rfl, rfl, rfl⟩
  sameIdentity := rfl
  sameChallenge := ⟨rfl, rfl, rfl⟩
  querySource := rfl
  replySource := rfl
  acceptedSource := rfl
  pendingChallenge := rfl
  ordered := by
    change (0 : Nat) < 1 ∧ (1 : Nat) < 2 ∧ (2 : Nat) < 3
    decide
  queryCapability := ⟨by decide, rfl, rfl, rfl⟩
  sameActor := rfl
  withoutKey := by rintro ⟨_, _, impossible⟩; cases impossible
  trustedClaim := ⟨7, rfl, rfl, rfl, rfl⟩
  targetResponse := ⟨sharedProof 11 13, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

theorem shared_wrong_nonce_rejected :
    (shared { sample with choice := .unrelated 99 }).outcome.established = none := rfl

theorem shared_wrong_key_rejected :
    (shared { sample with oracleKey := 99 }).outcome.established = none := rfl

theorem wrong_target_not_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with target := fun event => if event.role = .serverProof then 99 else event.target }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => (by decide : (99 : Nat) ≠ 5) attack.sameTarget.2.2

theorem holding_key_not_keyless_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with knowsKey := fun _ _ => True }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) :=
  fun attack => attack.withoutKey trivial

theorem delegated_identity_not_spoofing_reflection :
    ¬ AuthenticationReflectionAttack { weakModel with execution := { weakModel.execution with legitimate := fun _ _ _ => True } }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample) := by
  rintro ⟨⟨_, _, _, _, impossible, _, _⟩, _⟩
  exact impossible trivial

theorem unreachable_error_is_recorded :
    (repaired { sample with feasible := false }).errors = [⟨.unreachable, 20, 5, none⟩] := rfl

theorem same_connection_error_is_recorded :
    (repaired { sample with oracleConnection := 10 }).errors = [⟨.sameConnection, 10, 5, some 0⟩] := rfl

theorem unavailable_oracle_error_is_recorded :
    (repaired { sample with oracleEnabled := false }).errors = [⟨.oracleUnavailable, 20, 5, some 1⟩] := rfl

theorem unavailable_response_error_is_recorded :
    (repaired { sample with replyVisible := false }).errors = [⟨.responseUnavailable, 20, 5, some 2⟩] := rfl

theorem unavailable_response_has_no_acceptance :
    (repaired { sample with replyVisible := false }).outcome = ⟨none, none⟩ := rfl

end CWE.ReflectionExamples
