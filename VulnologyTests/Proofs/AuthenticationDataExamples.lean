import VulnologyExamples.AuthenticationDataExamples

namespace VulnologyTests.Proofs.AuthenticationDataExamples

theorem authentication_data_same_except : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ run context field, (input run).SameExcept context field (alternative field)
) :=
CWE.AuthenticationDataExamples.same_except

theorem authentication_data_controlled : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ run context field, (input run).AttackerControls context field
) :=
CWE.AuthenticationDataExamples.attacker_controls

theorem authentication_data_address_dependency : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in (input byAddress).Depends request .address
) :=
CWE.AuthenticationDataExamples.address_dependency

theorem authentication_data_referer_dependency : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in (input byReferer).Depends request .referer
) :=
CWE.AuthenticationDataExamples.referer_dependency

theorem authentication_data_identity_dependency : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in (input byIdentity).Depends request .identity
) :=
CWE.AuthenticationDataExamples.identity_dependency

theorem authentication_data_ip : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in IPAddressAuthentication (ip byAddress) request
) :=
CWE.AuthenticationDataExamples.ip_reliance

theorem authentication_data_referer : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in RefererFieldAuthentication (referer byReferer) request
) :=
CWE.AuthenticationDataExamples.referer_reliance

theorem authentication_data_message_integrity : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in RefererFieldAuthentication { referer byReferer with authenticates := fun _ => False, checksMessageIntegrity := fun _ => True } request
) :=
CWE.AuthenticationDataExamples.integrity_reliance

theorem authentication_data_assumed_immutable : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in AssumedImmutableAuthenticationData (immutable byIdentity) request
) :=
CWE.AuthenticationDataExamples.assumed_immutable_reliance

theorem authentication_data_independent_repaired : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ context field, ¬ (input repaired).Depends context field
) :=
CWE.AuthenticationDataExamples.independent_repaired

theorem authentication_data_repaired_ip : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ context, ¬ IPAddressAuthentication (ip repaired) context
) :=
CWE.AuthenticationDataExamples.repaired_excludes_ip

theorem authentication_data_repaired_referer : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ context, ¬ RefererFieldAuthentication (referer repaired) context
) :=
CWE.AuthenticationDataExamples.repaired_excludes_referer

theorem authentication_data_repaired_immutable : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ context, ¬ AssumedImmutableAuthenticationData (immutable repaired) context
) :=
CWE.AuthenticationDataExamples.repaired_excludes_immutable

theorem authentication_data_verified_accepts : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ values, repaired { request with verified := true } values = some true
) :=
CWE.AuthenticationDataExamples.verified_accepts_any_input

theorem authentication_data_unverified_rejects : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ∀ values, repaired request values = some false
) :=
CWE.AuthenticationDataExamples.unverified_rejects_any_input

theorem authentication_data_referer_no_control : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ RefererFieldAuthentication { referer byReferer with input := { input byReferer with canSupply := fun _ _ => False } } request
) :=
CWE.AuthenticationDataExamples.referer_without_capability_not_classified

theorem authentication_data_control_without_dependency : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in (input repaired).AttackerControls request .identity ∧ ¬ AssumedImmutableAuthenticationData (immutable repaired) request
) :=
CWE.AuthenticationDataExamples.control_without_dependency_not_classified

theorem authentication_data_no_immutability_assumption : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ AssumedImmutableAuthenticationData { immutable byIdentity with assumedImmutable := fun _ _ => False } request
) :=
CWE.AuthenticationDataExamples.no_immutability_assumption_not_classified

theorem authentication_data_genuinely_immutable : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ AssumedImmutableAuthenticationData { immutable byIdentity with input := { input byIdentity with canSupply := fun _ alternative => alternative .identity = 0 } } request
) :=
CWE.AuthenticationDataExamples.genuinely_fixed_not_classified

theorem authentication_data_logging_only : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ IPAddressAuthentication { ip byAddress with authenticates := fun _ => False } request
) :=
CWE.AuthenticationDataExamples.logging_only_not_authentication

theorem authentication_data_unreachable : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ IPAddressAuthentication { ip byAddress with input := { input byAddress with reached := fun _ => False } } request
) :=
CWE.AuthenticationDataExamples.unreachable_not_classified

theorem authentication_data_ip_without_control : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in IPAddressAuthentication { ip byAddress with input := { input byAddress with canSupply := fun _ _ => False } } request
) :=
CWE.AuthenticationDataExamples.ip_without_control_still_reliance

theorem authentication_data_other_field_independent : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ (input byAddress).Depends request .referer
) :=
CWE.AuthenticationDataExamples.changing_referer_does_not_change_address_decision

theorem authentication_data_wrong_field : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ IPAddressAuthentication { ip byAddress with isIPAddress := fun field => field = .referer } request
) :=
CWE.AuthenticationDataExamples.wrong_field_classification_not_ip

theorem authentication_data_address_unverified_acceptance : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in byAddress request (alternative .address) = some true ∧ repaired request (alternative .address) = some false
) :=
CWE.AuthenticationDataExamples.address_can_accept_without_verification

theorem authentication_data_referer_unverified_acceptance : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in byReferer request (alternative .referer) = some true ∧ repaired request (alternative .referer) = some false
) :=
CWE.AuthenticationDataExamples.referer_can_accept_without_verification

theorem authentication_data_identity_unverified_acceptance : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in byIdentity request (alternative .identity) = some true ∧ repaired request (alternative .identity) = some false
) :=
CWE.AuthenticationDataExamples.mutable_identity_can_accept_without_verification

end VulnologyTests.Proofs.AuthenticationDataExamples
