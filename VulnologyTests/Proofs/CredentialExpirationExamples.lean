import VulnologyExamples.CredentialExpirationExamples

namespace VulnologyTests.Proofs.CredentialExpirationExamples

theorem case_1469_admitted_all_credential_kinds : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ (kind : Kind), admit (environment kind) request = .ok (known kind)
) :=
CWE.CredentialExpirationExamples.admitted_all_credential_kinds

theorem case_1469_skipped_full_result : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ (kind : Kind), evaluate .skip (environment kind) counter request = (⟨4⟩, .completed (known kind) skipped)
) :=
CWE.CredentialExpirationExamples.skipped_full_result

theorem case_1469_skipped_is_1469 : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ (kind : Kind), ImproperCheckForCredentialExpiration (model (known kind) skipped) ()
) :=
CWE.CredentialExpirationExamples.skipped_is_1469

theorem case_1469_unexpired_still_requires_inspection : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ImproperCheckForCredentialExpiration
      (model { known .token with context := .bounded 10 .exclusive 9 } skipped) () ∧
      ¬ (ExpirationContext.bounded 10 .exclusive 9).Expired
) :=
CWE.CredentialExpirationExamples.unexpired_still_requires_inspection

theorem case_1469_reported_check_is_not_actual : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate .reportOnly (environment .token) counter request = (⟨4⟩, .completed (known .token) reported) ∧
    reported.reportedExpired = some false ∧
    ImproperCheckForCredentialExpiration (model (known .token) reported) ()
) :=
CWE.CredentialExpirationExamples.reported_check_is_not_actual

theorem case_1469_other_credential_full_result : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate (.otherCredential (8, 1)) (environment .token) counter request =
      (⟨4⟩, .completed (known .token) (inspected other false))
) :=
CWE.CredentialExpirationExamples.other_credential_full_result

theorem case_1469_other_credential_does_not_check_request : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ImproperCheckForCredentialExpiration (model (known .token) (inspected other false)) ()
) :=
CWE.CredentialExpirationExamples.other_credential_does_not_check_request

theorem case_1469_frozen_clock_full_result : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate (.frozenClock 0) (environment .token) counter request =
      (⟨4⟩, .completed (known .token) (inspected { known .token with context := .bounded 10 .exclusive 0 } false))
) :=
CWE.CredentialExpirationExamples.frozen_clock_full_result

theorem case_1469_frozen_clock_is_not_current_inspection : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ImproperCheckForCredentialExpiration
      (model (known .token) (inspected { known .token with context := .bounded 10 .exclusive 0 } false)) ()
) :=
CWE.CredentialExpirationExamples.frozen_clock_is_not_current_inspection

theorem case_1469_coincident_clock_checks_same_context : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate (.frozenClock 11) (environment .token) counter request =
      evaluate .checked (environment .token) counter request
) :=
CWE.CredentialExpirationExamples.coincident_clock_checks_same_context

theorem case_1469_same_credential_checks_same_context : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate (.otherCredential (7, 2)) (environment .token) counter request =
      evaluate .checked (environment .token) counter request
) :=
CWE.CredentialExpirationExamples.same_credential_checks_same_context

theorem case_1469_checked_full_result : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ (kind : Kind), evaluate .checked (environment kind) counter request =
      (counter, .completed (known kind) (inspected (known kind) false))
) :=
CWE.CredentialExpirationExamples.checked_full_result

theorem case_1469_checked_is_not_1469 : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ (kind : Kind), ¬ ImproperCheckForCredentialExpiration (model (known kind) (inspected (known kind) false)) ()
) :=
CWE.CredentialExpirationExamples.checked_is_not_1469

theorem case_1469_ignored_check_has_effect_but_is_not_missing : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate .ignoreResult (environment .token) counter request =
      (⟨4⟩, .completed (known .token) (inspected (known .token) true)) ∧
    (known .token).context.Expired ∧
    ¬ ImproperCheckForCredentialExpiration (model (known .token) (inspected (known .token) true)) ()
) :=
CWE.CredentialExpirationExamples.ignored_check_has_effect_but_is_not_missing

theorem case_1469_denying_without_inspection_is_not_repair : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate .denyAll (environment .token) counter request = (counter, .completed (known .token) denied) ∧
    ImproperCheckForCredentialExpiration (model (known .token) denied) ()
) :=
CWE.CredentialExpirationExamples.denying_without_inspection_is_not_repair

theorem case_1469_valid_credential_remains_usable : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in (evaluate .checked { environment .token with now := some 9 } counter request).1.protectedValue = 4
) :=
CWE.CredentialExpirationExamples.valid_credential_remains_usable

theorem case_1469_inclusive_deadline_is_still_valid : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ¬ (ExpirationContext.bounded 10 .inclusive 10).Expired
) :=
CWE.CredentialExpirationExamples.inclusive_deadline_is_still_valid

theorem case_1469_exclusive_deadline_is_expired : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in (ExpirationContext.bounded 10 .exclusive 10).Expired
) :=
CWE.CredentialExpirationExamples.exclusive_deadline_is_expired

theorem case_1469_zero_deadline_is_not_unknown : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in (ExpirationContext.bounded 0 .exclusive 0).Expired ∧
      ¬ (ExpirationContext.bounded 0 .inclusive 0).Expired
) :=
CWE.CredentialExpirationExamples.zero_deadline_is_not_unknown

theorem case_1469_known_nonexpiration_needs_no_default_clock : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in evaluate .checked perpetualEnvironment counter request =
      (⟨4⟩, .completed perpetualKnown (inspected perpetualKnown false)) ∧
    ¬ ImproperCheckForCredentialExpiration (model perpetualKnown (inspected perpetualKnown false)) ()
) :=
CWE.CredentialExpirationExamples.known_nonexpiration_needs_no_default_clock

theorem case_1469_unknown_clock_is_retained : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked { environment .token with now := none } counter request history =
      ((counter, .unavailable .unknownClock request), history ++ [⟨55, .unavailable .unknownClock⟩])
) :=
CWE.CredentialExpirationExamples.unknown_clock_is_retained

theorem case_1469_unknown_registry_is_retained : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked { environment .token with registry := none } counter request history =
      ((counter, .unavailable .unknownRegistry request), history ++ [⟨55, .unavailable .unknownRegistry⟩])
) :=
CWE.CredentialExpirationExamples.unknown_registry_is_retained

theorem case_1469_unknown_expiration_is_not_never : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked ⟨some [(key, ⟨.token, none⟩)], some 11⟩ counter request history =
      ((counter, .unavailable .unknownExpiration request), history ++ [⟨55, .unavailable .unknownExpiration⟩])
) :=
CWE.CredentialExpirationExamples.unknown_expiration_is_not_never

theorem case_1469_ambiguous_record_is_rejected : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked ⟨some [(key, record .token), (key, otherRecord)], some 11⟩ counter request history =
      ((counter, .unavailable .ambiguousCredentialRecord request), history ++ [⟨55, .unavailable .ambiguousCredentialRecord⟩])
) :=
CWE.CredentialExpirationExamples.ambiguous_record_is_rejected

theorem case_1469_other_incarnation_is_not_substituted : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked ⟨some [((10, 7, 1), record .token)], some 11⟩ counter request history =
      ((counter, .unavailable .missingCredentialRecord request), history ++ [⟨55, .unavailable .missingCredentialRecord⟩])
) :=
CWE.CredentialExpirationExamples.other_incarnation_is_not_substituted

theorem case_1469_other_snapshot_is_not_substituted : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked ⟨some [((9, 7, 2), record .token)], some 11⟩ counter request history =
      ((counter, .unavailable .missingCredentialRecord request), history ++ [⟨55, .unavailable .missingCredentialRecord⟩])
) :=
CWE.CredentialExpirationExamples.other_snapshot_is_not_substituted

theorem case_1469_missing_credential_is_explicit : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute .checked (environment .token) counter { request with credential := none } history =
      ((counter, .unavailable .missingCredential { request with credential := none }),
        history ++ [⟨55, .unavailable .missingCredential⟩])
) :=
CWE.CredentialExpirationExamples.missing_credential_is_explicit

theorem case_1469_other_lookup_error_is_logged : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ∀ history, execute (.otherCredential (99, 1)) (environment .token) counter request history =
      ((counter, .completed (known .token) ⟨[], none, .error .missingCredentialRecord⟩),
        history ++ [⟨55, .completed (.error .missingCredentialRecord)⟩])
) :=
CWE.CredentialExpirationExamples.other_lookup_error_is_logged

theorem case_1469_no_received_request_is_not_1469 : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ¬ ImproperCheckForCredentialExpiration
      { model (known .token) skipped with received := fun _ => False } ()
) :=
CWE.CredentialExpirationExamples.no_received_request_is_not_1469

theorem case_1469_absent_credential_is_not_1469 : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ¬ ImproperCheckForCredentialExpiration
      { model (known .token) skipped with credential := fun _ => none } ()
) :=
CWE.CredentialExpirationExamples.absent_credential_is_not_1469

theorem case_1469_inclusive_certificate_boundary_accepted : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in (evaluate .checked ⟨some [(key, ⟨.certificate, some (.at 10 .inclusive)⟩)], some 10⟩ counter request).1.protectedValue = 4
) :=
CWE.CredentialExpirationExamples.inclusive_certificate_boundary_accepted

theorem case_1469_exclusive_token_boundary_rejected : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in (evaluate .checked { environment .token with now := some 10 } counter request).1 = counter
) :=
CWE.CredentialExpirationExamples.exclusive_token_boundary_rejected

end VulnologyTests.Proofs.CredentialExpirationExamples
