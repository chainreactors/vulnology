import Vulnology.CWE.CertificateExpirationUse
import VulnologyExamples.CertificateExamples

namespace VulnologyTests.Proofs.CertificateExpirationUse__CertificateExamples

theorem case_298_and_672_expired_leaf_used_on_next_tick : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration skipExpiration) expired ∧ OperationAfterRelease ((expiration skipExpiration).useHistory expired 32 (some ⟨expired, expired.leaf, 32⟩)) expired.leaf 32
) :=
open CWE CWE.CertificateProtocol CWE.CertificateExamples in by
  refine ⟨skipped_expiry_is_298, ?_⟩
  exact CertificateExpiration.acceptedExpiredCertificateUsedLater skipped_expiry_is_298 rfl (by decide) rfl

theorem case_298_expired_leaf_without_use_receipt : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration skipExpiration) expired ∧ ¬ OperationAfterRelease ((expiration skipExpiration).useHistory expired 32 none) expired.leaf 32
) :=
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ⟨skipped_expiry_is_298, CertificateExpiration.noRecordedUse (by decide)⟩

theorem case_298_use_receipt_for_another_certificate : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration skipExpiration) expired ∧ ¬ OperationAfterRelease ((expiration skipExpiration).useHistory expired 32 (some ⟨expired, intermediate, 32⟩)) expired.leaf 32
) :=
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ⟨skipped_expiry_is_298, CertificateExpiration.noRecordedUse (by decide)⟩

theorem case_298_use_receipt_at_another_time : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration skipExpiration) expired ∧ ¬ OperationAfterRelease ((expiration skipExpiration).useHistory expired 32 (some ⟨expired, expired.leaf, 34⟩)) expired.leaf 32
) :=
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ⟨skipped_expiry_is_298, CertificateExpiration.noRecordedUse (by decide)⟩

theorem case_298_false_rejection_on_inclusive_expiry_boundary : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration strictExpiration) ({ authentic with now := 30 } : Request) ∧ ¬ OperationAfterRelease ((expiration strictExpiration).useHistory ({ authentic with now := 30 } : Request) 30 (some ⟨{ authentic with now := 30 }, leaf, 30⟩)) ({ authentic with now := 30 } : Request).leaf 30
) :=
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ⟨strict_expiry_is_incorrect, CertificateExpiration.useWithinValidity (by decide)⟩

theorem case_298_another_validation_occurrence_used_the_same_leaf : (
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ImproperCertificateExpiration (expiration skipExpiration) expired ∧ ¬ OperationAfterRelease ((expiration skipExpiration).useHistory expired 32 (some ⟨authentic, expired.leaf, 32⟩)) expired.leaf 32
) :=
open CWE CWE.CertificateProtocol CWE.CertificateExamples in ⟨skipped_expiry_is_298, CertificateExpiration.noRecordedUse (by decide)⟩

end VulnologyTests.Proofs.CertificateExpirationUse__CertificateExamples
