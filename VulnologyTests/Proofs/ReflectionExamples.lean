import VulnologyExamples.ReflectionExamples

namespace VulnologyTests.Proofs.ReflectionExamples

theorem reflection_shared_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
AuthenticationReflectionAttack weakModel (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.shared_reflection

theorem reflection_wrong_role_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
AuthenticationReflectionAttack wrongRoleModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample)
) :=
CWE.ReflectionExamples.wrong_role_reflection

theorem reflection_ignored_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
AuthenticationReflectionAttack ignoredModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample)
) :=
CWE.ReflectionExamples.ignored_reflection

theorem reflection_ignored_check_is_sound : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
ignoredModel.execution.authentication.CheckSufficient (submission serverProof sample)
) :=
CWE.ReflectionExamples.ignored_check_is_sound

theorem reflection_wrong_role_check_is_not_sound : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ wrongRoleModel.execution.authentication.CheckSufficient (submission serverProof sample)
) :=
CWE.ReflectionExamples.wrong_role_check_is_not_sound

theorem reflection_role_separation_excludes_sample : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack fixedModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample)
) :=
CWE.ReflectionExamples.role_separation_excludes_sample

theorem reflection_unrelated_nonce_equality_still_authenticates : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
let setup := { sample with choice := .unrelated sample.challenge };
    (shared setup).outcome.established = some setup.identity
) :=
CWE.ReflectionExamples.unrelated_nonce_equality_still_authenticates

theorem reflection_unrelated_nonce_equality_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
let setup := { sample with choice := .unrelated sample.challenge };
    ¬ AuthenticationReflectionAttack (model false setup (shared setup))
      (first setup) (query setup) (reply sharedProof setup) (submission sharedProof setup)
) :=
CWE.ReflectionExamples.unrelated_nonce_equality_not_reflection

theorem reflection_unobserved_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with observed := fun _ _ _ => False }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.unobserved_not_reflection

theorem reflection_unordered_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with moment := fun _ => 0 }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.unordered_not_reflection

theorem reflection_absent_acceptance_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with issued := fun event => event.role ≠ .peerProof }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.absent_acceptance_not_reflection

theorem reflection_single_connection_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with connection := fun _ => 10 }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.single_connection_not_reflection

theorem reflection_absent_pending_challenge_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with pending := fun _ => none }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.absent_pending_challenge_not_reflection

theorem reflection_missing_source_is_not_invented : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
sourceEvent (shared sample).events (some 99) = none
) :=
CWE.ReflectionExamples.missing_source_is_not_invented

theorem reflection_wrong_key_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with key := fun event => if event.role = .serverProof then 99 else event.key }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.wrong_key_not_reflection

theorem reflection_wrong_original_key_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with key := fun event => if event.role = .serverChallenge then 99 else event.key }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.wrong_original_key_not_reflection

theorem reflection_wrong_query_key_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with key := fun event => if event.role = .peerChallenge then 99 else event.key }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.wrong_query_key_not_reflection

theorem reflection_wrong_original_identity_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack
      { weakModel with execution := { weakModel.execution with authentication :=
        { weakModel.execution.authentication with claimed := fun event =>
          if event.role = .serverChallenge then some 99 else event.claimed } } }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.wrong_original_identity_not_reflection

theorem reflection_shared_key_across_identities_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
AuthenticationReflectionAttack otherIdentityModel
      (first otherIdentitySetup) (query otherIdentitySetup) (reply sharedProof otherIdentitySetup)
      (submission sharedProof otherIdentitySetup)
) :=
CWE.ReflectionExamples.shared_key_across_identities_reflection

theorem reflection_wrong_target_not_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with target := fun event => if event.role = .serverProof then 99 else event.target }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.wrong_target_not_reflection

theorem reflection_holding_key_not_keyless_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with knowsKey := fun _ _ => True }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.holding_key_not_keyless_reflection

theorem reflection_delegated_identity_not_spoofing_reflection : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack { weakModel with execution := { weakModel.execution with legitimate := fun _ _ _ => True } }
      (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.delegated_identity_not_spoofing_reflection

theorem reflection_shared_wrong_nonce_rejected : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(shared { sample with choice := .unrelated 99 }).outcome.established = none
) :=
CWE.ReflectionExamples.shared_wrong_nonce_rejected

theorem reflection_shared_wrong_key_rejected : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(shared { sample with oracleKey := 99 }).outcome.established = none
) :=
CWE.ReflectionExamples.shared_wrong_key_rejected

theorem reflection_unreachable_error_is_recorded : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(repaired { sample with feasible := false }).errors = [⟨.unreachable, 20, 5, none⟩]
) :=
CWE.ReflectionExamples.unreachable_error_is_recorded

theorem reflection_same_connection_error_is_recorded : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(repaired { sample with oracleConnection := 10 }).errors = [⟨.sameConnection, 10, 5, some 0⟩]
) :=
CWE.ReflectionExamples.same_connection_error_is_recorded

theorem reflection_unavailable_oracle_error_is_recorded : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(repaired { sample with oracleEnabled := false }).errors = [⟨.oracleUnavailable, 20, 5, some 1⟩]
) :=
CWE.ReflectionExamples.unavailable_oracle_error_is_recorded

theorem reflection_unavailable_response_error_is_recorded : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(repaired { sample with replyVisible := false }).errors = [⟨.responseUnavailable, 20, 5, some 2⟩]
) :=
CWE.ReflectionExamples.unavailable_response_error_is_recorded

theorem reflection_unavailable_response_has_no_acceptance : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
(repaired { sample with replyVisible := false }).outcome = ⟨none, none⟩
) :=
CWE.ReflectionExamples.unavailable_response_has_no_acceptance

theorem reflection_all_setups_repaired : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
∀ setup original query reply accepted, ¬ AuthenticationReflectionAttack (model true setup (repaired setup)) original query reply accepted
) :=
CWE.ReflectionExamples.repaired_excludes_all_selected_events

theorem reflection_legitimate_peer_accepted : (
open CWE CWE.ReflectionProtocol in
∀ identity key challenge, (checkPeer identity key challenge (peerProof key challenge)).established = some identity
) :=
CWE.ReflectionExamples.legitimate_peer_accepted

end VulnologyTests.Proofs.ReflectionExamples
