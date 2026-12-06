import VulnologyExamples.MessageIntegrityExamples
import Vulnology.CWE.DataAuthenticity

namespace VulnologyTests.Proofs.MessageIntegrityExamples__DataAuthenticity

theorem case_353_separate_part_checks_can_carry_a_genuine_receipt : (
open CWE CWE.IntegrityExamples in
  let protocol := TransmissionIntegrity.forMessage (fun _ : Bool => True) (fun _ : Bool => True) (· = ·)
  let auth : DataAuthenticity (Unit × Unit × Unit) :=
    ⟨receiver True none, fun _ => True, fun _ => True, fun _ => False⟩
  MissingIntegrityCheckSupport protocol () ∧ auth.accepts ((),(),()) ∧ ¬ InsufficientVerificationOfDataAuthenticity auth ((),(),())
) :=
open CWE in by
  refine ⟨(TransmissionIntegrity.missing_message_check_iff _ _ _).mpr ?_, trivial, DataAuthenticity.valid_receipt trivial⟩
  intro check _
  exact ⟨!check, trivial, by cases check <;> decide⟩

theorem case_354_false_rejection_of_a_valid_integrity_value : (
open CWE CWE.IntegrityExamples in
  let auth : DataAuthenticity (Unit × Unit × Unit) :=
    ⟨receiver True (some false), fun _ => True, fun r => (receiver True (some false)).site.check r = some true, fun _ => False⟩
  ImproperIntegrityCheckValueValidation auth.verification () ∧ ¬ InsufficientVerificationOfDataAuthenticity auth ((),(),())
) :=
open CWE CWE.IntegrityExamples in ⟨comparison_errors.2.1, DataAuthenticity.rejected_receipt (by decide)⟩

end VulnologyTests.Proofs.MessageIntegrityExamples__DataAuthenticity
