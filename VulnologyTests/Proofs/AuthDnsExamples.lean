import VulnologyExamples.AuthDnsExamples

namespace VulnologyTests.Proofs.AuthDnsExamples

theorem auth_dns_repaired : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ∀ request, ¬ ImproperReverseDNSAssociation (model repaired) request
) :=
CWE.AuthDNSExamples.repaired_excludes

theorem auth_dns_admission_bound : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ∀ request, (repaired request).admitted = true → ∃ name, (repaired request).name = some name ∧ associated request name ∧ name ∈ request.permittedNames
) :=
CWE.AuthDNSExamples.repaired_admission

theorem auth_dns_claim_not_proof : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ∀ request claim, repaired { request with claimedName := claim } = repaired request
) :=
CWE.AuthDNSExamples.claim_does_not_override_lookup

theorem auth_dns_missing_check : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ImproperReverseDNSAssociation (model reverseOnly) good
) :=
CWE.AuthDNSExamples.missing_association_check

theorem auth_dns_name_equality_insufficient : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (nameOnly unrelatedAddress).admitted = true ∧ ¬ (model nameOnly).Associated unrelatedAddress
) :=
CWE.AuthDNSExamples.matching_names_not_association

theorem auth_dns_name_only : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ImproperReverseDNSAssociation (model nameOnly) unrelatedAddress
) :=
CWE.AuthDNSExamples.name_only_is_improper

theorem auth_dns_wrong_request : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ImproperReverseDNSAssociation (model addressOnly) unrelatedRequest
) :=
CWE.AuthDNSExamples.other_request_is_improper

theorem auth_dns_stale : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ImproperReverseDNSAssociation (model addressOnly) stale
) :=
CWE.AuthDNSExamples.stale_snapshot_is_improper

theorem auth_dns_untrusted : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ImproperReverseDNSAssociation (model addressOnly) untrusted
) :=
CWE.AuthDNSExamples.untrusted_resolver_is_improper

theorem auth_dns_ignored_check : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ImproperReverseDNSAssociation (model ignoredCheck) unrelatedAddress
) :=
CWE.AuthDNSExamples.ignored_sound_rejection_is_improper

theorem auth_dns_ignored_check_sound : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (model ignoredCheck).validation.Correct unrelatedAddress
) :=
CWE.AuthDNSExamples.ignored_rejection_check_still_correct

theorem auth_dns_valid : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired good).admitted = true
) :=
CWE.AuthDNSExamples.valid_lookup_allowed

theorem auth_dns_all_addresses : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired { good with forward := some ⟨3, 11, 7, [99, 42], 9, 5, true⟩ }).admitted = true
) :=
CWE.AuthDNSExamples.forward_address_membership_not_first

theorem auth_dns_wrong_address_rejected : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired unrelatedAddress).admitted = false
) :=
CWE.AuthDNSExamples.unrelated_address_rejected

theorem auth_dns_wrong_request_rejected : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired unrelatedRequest).admitted = false
) :=
CWE.AuthDNSExamples.unrelated_request_rejected

theorem auth_dns_wrong_query_rejected : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired wrongQuery).admitted = false
) :=
CWE.AuthDNSExamples.wrong_query_rejected

theorem auth_dns_stale_rejected : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired stale).admitted = false
) :=
CWE.AuthDNSExamples.stale_snapshot_rejected

theorem auth_dns_untrusted_rejected : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired untrusted).admitted = false
) :=
CWE.AuthDNSExamples.untrusted_resolver_rejected

theorem auth_dns_unobserved_rejected : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired unobserved).admitted = false
) :=
CWE.AuthDNSExamples.unobserved_answer_rejected

theorem auth_dns_missing_forward : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired { good with forward := none }).admitted = false
) :=
CWE.AuthDNSExamples.absent_forward_rejected

theorem auth_dns_empty_forward : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired { good with forward := some ⟨3, 11, 7, [], 9, 5, true⟩ }).admitted = false
) :=
CWE.AuthDNSExamples.empty_forward_rejected

theorem auth_dns_missing_reverse : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired { good with reverse := none }).admitted = false
) :=
CWE.AuthDNSExamples.absent_reverse_rejected

theorem auth_dns_wrong_reverse_address : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired { good with reverse := some ⟨3, 10, 99, 7, 9, 5, true⟩ }).admitted = false
) :=
CWE.AuthDNSExamples.changed_reverse_address_rejected

theorem auth_dns_wrong_forward_name : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (repaired { good with forward := some ⟨3, 11, 99, [42], 9, 5, true⟩ }).admitted = false
) :=
CWE.AuthDNSExamples.changed_forward_name_rejected

theorem auth_dns_name_policy_separate : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in (model repaired).Associated { good with permittedNames := [] } ∧ (repaired { good with permittedNames := [] }).admitted = false
) :=
CWE.AuthDNSExamples.unpermitted_name_still_associated

theorem auth_dns_logging_only : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ∀ run request, ¬ ImproperReverseDNSAssociation { model run with usedForSecurity := fun _ _ => False } request
) :=
CWE.AuthDNSExamples.no_security_use_not_classified

theorem auth_dns_no_observed_reverse : (
open CWE CWE.AuthDNSProtocol CWE.AuthDNSExamples in ∀ run request, ¬ ImproperReverseDNSAssociation { model run with reverseObserved := fun _ _ _ => False } request
) :=
CWE.AuthDNSExamples.unobserved_reverse_not_classified

end VulnologyTests.Proofs.AuthDnsExamples
