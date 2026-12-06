import VulnologyExamples.CertificateExamples

namespace VulnologyTests.Proofs.CertificateExamples

theorem certificate_repaired_general_correct : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, (general repaired).validation.Correct request
) :=
CWE.CertificateExamples.repaired_general_correct

theorem certificate_repaired_295 : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ¬ ImproperCertificateValidation (general repaired) request
) :=
CWE.CertificateExamples.repaired_excludes_295

theorem certificate_repaired_chain_correct : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, (chain repaired).validation.validation.Correct request
) :=
CWE.CertificateExamples.repaired_chain_correct

theorem certificate_repaired_296 : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ¬ ImproperCertificateTrustChain (chain repaired) request
) :=
CWE.CertificateExamples.repaired_excludes_296

theorem certificate_repaired_host_correct : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, (host repaired).validation.validation.Correct request
) :=
CWE.CertificateExamples.repaired_host_correct

theorem certificate_repaired_297 : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ¬ ImproperCertificateHostValidation (host repaired) request
) :=
CWE.CertificateExamples.repaired_excludes_297

theorem certificate_repaired_expiration_correct : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, (expiration repaired).validation.validation.Correct request
) :=
CWE.CertificateExamples.repaired_expiration_correct

theorem certificate_repaired_298 : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ¬ ImproperCertificateExpiration (expiration repaired) request
) :=
CWE.CertificateExamples.repaired_excludes_298

theorem certificate_repaired_revocation_correct : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, (revocation repaired).validation.validation.Correct request
) :=
CWE.CertificateExamples.repaired_revocation_correct

theorem certificate_repaired_299 : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ¬ ImproperCertificateRevocation (revocation repaired) request
) :=
CWE.CertificateExamples.repaired_excludes_299

theorem certificate_authentic : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired authentic).certificate = some true
) :=
CWE.CertificateExamples.authentic_accepted

theorem certificate_missing_chain : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ImproperCertificateTrustChain (chain (fun _ => ⟨none, none, none, none, none⟩)) request
) :=
CWE.CertificateExamples.missing_chain

theorem certificate_missing_general : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ request, ImproperCertificateValidation (general (fun _ => ⟨none, none, none, none, none⟩)) request
) :=
CWE.CertificateExamples.missing_general_check

theorem certificate_incorrect_rejection : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateValidation (general rejectCertificate) authentic
) :=
CWE.CertificateExamples.incorrect_rejection_is_295

theorem certificate_skipped_host : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateHostValidation (host skipHost) mismatched
) :=
CWE.CertificateExamples.skipped_host_is_297

theorem certificate_skipped_host_general : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateValidation (general skipHost) mismatched
) :=
CWE.CertificateExamples.skipped_host_is_295

theorem certificate_skipped_expiry : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration skipExpiration) expired
) :=
CWE.CertificateExamples.skipped_expiry_is_298

theorem certificate_skipped_revocation : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateRevocation (revocation skipRevocation) revoked
) :=
CWE.CertificateExamples.skipped_revocation_is_299

theorem certificate_skipped_chain : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateTrustChain (chain skipChain) brokenUpperLink
) :=
CWE.CertificateExamples.skipped_chain_is_296

theorem certificate_first_link_only : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateTrustChain (chain firstLinkOnly) brokenUpperLink
) :=
CWE.CertificateExamples.first_link_is_not_complete

theorem certificate_strict_expiry : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration strictExpiration) { authentic with now := 30 }
) :=
CWE.CertificateExamples.strict_expiry_is_incorrect

theorem certificate_wrong_revocation_subject : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateRevocation (revocation wrongRevocationSubject) revoked
) :=
CWE.CertificateExamples.another_certificate_revocation_is_incorrect

theorem certificate_host_chain_separation : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired mismatched).chain = some true
) :=
CWE.CertificateExamples.mismatched_host_has_valid_chain

theorem certificate_host_rejected : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired mismatched).certificate = some false
) :=
CWE.CertificateExamples.mismatched_host_rejected

theorem certificate_expired_rejected : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired expired).certificate = some false
) :=
CWE.CertificateExamples.expired_rejected

theorem certificate_revoked_rejected : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired revoked).certificate = some false
) :=
CWE.CertificateExamples.revoked_rejected

theorem certificate_self_signed_intermediate : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired selfSignedIntermediate).chain = some false
) :=
CWE.CertificateExamples.intermediate_self_signature_rejected

theorem certificate_every_intermediate : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired brokenUpperLink).chain = some false
) :=
CWE.CertificateExamples.every_intermediate_checked

theorem certificate_non_ca_issuer : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired invalidCA).chain = some false
) :=
CWE.CertificateExamples.non_ca_issuer_rejected

theorem certificate_invalid_extensions : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired invalidExtensions).chain = some false
) :=
CWE.CertificateExamples.invalid_extensions_rejected

theorem certificate_compromised_anchor : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired compromised).chain = some false
) :=
CWE.CertificateExamples.compromised_anchor_rejected

theorem certificate_wrong_party_anchor : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired wrongRootParty).chain = some false
) :=
CWE.CertificateExamples.wrong_party_anchor_rejected

theorem certificate_terminal_self_signature : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in trust.selfSigned authentic root ∧ trust.rootTrusted authentic root
) :=
CWE.CertificateExamples.terminal_self_signature_allowed

theorem certificate_pinned_leaf : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { authentic with issuers := [], trustAnchors := [(101, 7)] }).certificate = some true
) :=
CWE.CertificateExamples.explicitly_pinned_leaf_allowed

theorem certificate_expiry_inclusive : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { authentic with now := 30 }).expiration = some true
) :=
CWE.CertificateExamples.expiry_boundary_inclusive

theorem certificate_not_before_separate : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { authentic with now := 9 }).expiration = some true ∧ (repaired { authentic with now := 9 }).certificate = some false
) :=
CWE.CertificateExamples.not_yet_valid_is_separate

theorem certificate_revocation_issuer_binding : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { authentic with revoked := [(999, 1)] }).revocation = some true
) :=
CWE.CertificateExamples.revocation_bound_to_issuer

theorem certificate_unknown_strict : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { authentic with revocationComplete := false }).revocation = some false
) :=
CWE.CertificateExamples.unknown_denied_by_strict_policy

theorem certificate_unknown_policy : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { authentic with revocationComplete := false, allowUnknown := true }).revocation = some true
) :=
CWE.CertificateExamples.unknown_allowed_only_by_policy

theorem certificate_known_revoked : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired { revoked with revocationComplete := false, allowUnknown := true }).revocation = some false
) :=
CWE.CertificateExamples.known_revocation_never_becomes_unknown

theorem certificate_noncommunicating : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ run request, ¬ ImproperCertificateHostValidation { host run with communicating := fun _ => False } request
) :=
CWE.CertificateExamples.noncommunicating_host_not_297

theorem certificate_out_of_scope : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ run request, ¬ ImproperCertificateValidation { general run with site := { site run Results.certificate with inScope := fun _ => False } } request
) :=
CWE.CertificateExamples.outside_scope_no_295

theorem certificate_unreceived : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ run request, ¬ ImproperCertificateValidation { general run with site := { site run Results.certificate with received := fun _ => False } } request
) :=
CWE.CertificateExamples.unreceived_no_295

theorem certificate_optional_check : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ∀ run request, ¬ ImproperCertificateValidation { general run with site := { site run Results.certificate with mustValidate := fun _ => False } } request
) :=
CWE.CertificateExamples.optional_check_no_295

theorem certificate_expired_intermediate : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired expiredIntermediate).chain = some false
) :=
CWE.CertificateExamples.expired_intermediate_rejected

theorem certificate_revoked_intermediate : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in (repaired revokedIntermediate).chain = some false
) :=
CWE.CertificateExamples.revoked_intermediate_rejected

theorem certificate_missing_host : (
open CWE CWE.CertificateExamples in ∀ request, ImproperCertificateHostValidation (host (fun _ => ⟨none, none, none, none, none⟩)) request
) :=
CWE.CertificateExamples.missing_host_check

theorem certificate_missing_expiration : (
open CWE CWE.CertificateExamples in ∀ request, ImproperCertificateExpiration (expiration (fun _ => ⟨none, none, none, none, none⟩)) request
) :=
CWE.CertificateExamples.missing_expiration_check

theorem certificate_missing_revocation : (
open CWE CWE.CertificateExamples in ∀ request, ImproperCertificateRevocation (revocation (fun _ => ⟨none, none, none, none, none⟩)) request
) :=
CWE.CertificateExamples.missing_revocation_check

end VulnologyTests.Proofs.CertificateExamples
