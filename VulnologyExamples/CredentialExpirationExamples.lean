import Vulnology.CWE.CredentialExpirationInterpretation

namespace CWE.CredentialExpirationExamples

open CredentialExpirationInput CredentialExpirationRuntime CredentialExpirationInterpretation

abbrev key : Key := (10, 7, 2)
abbrev otherKey : Key := (10, 8, 1)
abbrev request : Request := ⟨55, 10, some (7, 2)⟩
abbrev counter : Counter := ⟨3⟩
abbrev record (kind : Kind) : Record := ⟨kind, some (.at 10 .exclusive)⟩
abbrev otherRecord : Record := ⟨.token, some (.at 100 .exclusive)⟩
abbrev environment (kind : Kind) : Environment :=
  ⟨some [(key, record kind), (otherKey, otherRecord)], some 11⟩
abbrev known (kind : Kind) : Known := ⟨key, record kind, .bounded 10 .exclusive 11⟩
abbrev other : Known := ⟨otherKey, otherRecord, .bounded 100 .exclusive 11⟩
abbrev skipped : Observation := ⟨[], none, .ok true⟩
abbrev reported : Observation := ⟨[], some false, .ok true⟩
abbrev denied : Observation := ⟨[], none, .ok false⟩

theorem admitted_all_credential_kinds (kind : Kind) :
    admit (environment kind) request = .ok (known kind) := rfl

theorem skipped_full_result (kind : Kind) :
    evaluate .skip (environment kind) counter request = (⟨4⟩, .completed (known kind) skipped) := rfl

theorem empty_assessments_are_missing (known : Known) (report : Option Bool) (decision : Except Failure Bool) :
    ImproperCheckForCredentialExpiration (model known ⟨[], report, decision⟩) () := by
  rw [missing_iff]
  simp [Checked]

theorem skipped_is_1469 (kind : Kind) :
    ImproperCheckForCredentialExpiration (model (known kind) skipped) () :=
  empty_assessments_are_missing _ _ _

theorem unexpired_still_requires_inspection :
    ImproperCheckForCredentialExpiration
      (model { known .token with context := .bounded 10 .exclusive 9 } skipped) () ∧
      ¬ (ExpirationContext.bounded 10 .exclusive 9).Expired :=
  ⟨empty_assessments_are_missing _ _ _, by decide⟩

theorem reported_check_is_not_actual :
    evaluate .reportOnly (environment .token) counter request = (⟨4⟩, .completed (known .token) reported) ∧
    reported.reportedExpired = some false ∧
    ImproperCheckForCredentialExpiration (model (known .token) reported) () :=
  ⟨rfl, rfl, empty_assessments_are_missing _ _ _⟩

theorem other_credential_full_result :
    evaluate (.otherCredential (8, 1)) (environment .token) counter request =
      (⟨4⟩, .completed (known .token) (inspected other false)) := rfl

theorem other_credential_does_not_check_request :
    ImproperCheckForCredentialExpiration (model (known .token) (inspected other false)) () := by
  rw [missing_iff]
  simp [Checked, Examines, inspected, inspect, known, other, key, otherKey]

theorem frozen_clock_full_result :
    evaluate (.frozenClock 0) (environment .token) counter request =
      (⟨4⟩, .completed (known .token) (inspected { known .token with context := .bounded 10 .exclusive 0 } false)) := rfl

theorem frozen_clock_is_not_current_inspection :
    ImproperCheckForCredentialExpiration
      (model (known .token) (inspected { known .token with context := .bounded 10 .exclusive 0 } false)) () := by
  rw [missing_iff]
  simp [Checked, Examines, inspected, inspect, known]

theorem coincident_clock_checks_same_context :
    evaluate (.frozenClock 11) (environment .token) counter request =
      evaluate .checked (environment .token) counter request := rfl

theorem same_credential_checks_same_context :
    evaluate (.otherCredential (7, 2)) (environment .token) counter request =
      evaluate .checked (environment .token) counter request := rfl

theorem checked_full_result (kind : Kind) :
    evaluate .checked (environment kind) counter request =
      (counter, .completed (known kind) (inspected (known kind) false)) := rfl

theorem checked_is_not_1469 (kind : Kind) :
    ¬ ImproperCheckForCredentialExpiration (model (known kind) (inspected (known kind) false)) () :=
  inspected_excludes_1469 _ _

theorem ignored_check_has_effect_but_is_not_missing :
    evaluate .ignoreResult (environment .token) counter request =
      (⟨4⟩, .completed (known .token) (inspected (known .token) true)) ∧
    (known .token).context.Expired ∧
    ¬ ImproperCheckForCredentialExpiration (model (known .token) (inspected (known .token) true)) () :=
  ⟨rfl, by decide, inspected_excludes_1469 _ _⟩

theorem denying_without_inspection_is_not_repair :
    evaluate .denyAll (environment .token) counter request = (counter, .completed (known .token) denied) ∧
    ImproperCheckForCredentialExpiration (model (known .token) denied) () :=
  ⟨rfl, empty_assessments_are_missing _ _ _⟩

theorem valid_credential_remains_usable :
    (evaluate .checked { environment .token with now := some 9 } counter request).1.protectedValue = 4 := rfl

theorem inclusive_deadline_is_still_valid :
    ¬ (ExpirationContext.bounded 10 .inclusive 10).Expired := by decide

theorem exclusive_deadline_is_expired :
    (ExpirationContext.bounded 10 .exclusive 10).Expired := by decide

theorem inclusive_certificate_boundary_accepted :
    (evaluate .checked ⟨some [(key, ⟨.certificate, some (.at 10 .inclusive)⟩)], some 10⟩
      counter request).1.protectedValue = 4 := rfl

theorem exclusive_token_boundary_rejected :
    (evaluate .checked { environment .token with now := some 10 } counter request).1 = counter := rfl

theorem zero_deadline_is_not_unknown :
    (ExpirationContext.bounded 0 .exclusive 0).Expired ∧
      ¬ (ExpirationContext.bounded 0 .inclusive 0).Expired := by decide

abbrev nonexpiring : Record := ⟨.key, some .never⟩
abbrev perpetualEnvironment : Environment := ⟨some [(key, nonexpiring)], none⟩
abbrev perpetualKnown : Known := ⟨key, nonexpiring, .never⟩

theorem known_nonexpiration_needs_no_default_clock :
    evaluate .checked perpetualEnvironment counter request =
      (⟨4⟩, .completed perpetualKnown (inspected perpetualKnown false)) ∧
    ¬ ImproperCheckForCredentialExpiration (model perpetualKnown (inspected perpetualKnown false)) () :=
  ⟨rfl, inspected_excludes_1469 _ _⟩

theorem unknown_clock_is_retained (history) :
    execute .checked { environment .token with now := none } counter request history =
      ((counter, .unavailable .unknownClock request), history ++ [⟨55, .unavailable .unknownClock⟩]) := rfl

theorem unknown_registry_is_retained (history) :
    execute .checked { environment .token with registry := none } counter request history =
      ((counter, .unavailable .unknownRegistry request), history ++ [⟨55, .unavailable .unknownRegistry⟩]) := rfl

theorem unknown_expiration_is_not_never (history) :
    execute .checked ⟨some [(key, ⟨.token, none⟩)], some 11⟩ counter request history =
      ((counter, .unavailable .unknownExpiration request), history ++ [⟨55, .unavailable .unknownExpiration⟩]) := rfl

theorem ambiguous_record_is_rejected (history) :
    execute .checked ⟨some [(key, record .token), (key, otherRecord)], some 11⟩ counter request history =
      ((counter, .unavailable .ambiguousCredentialRecord request), history ++ [⟨55, .unavailable .ambiguousCredentialRecord⟩]) := rfl

theorem other_incarnation_is_not_substituted (history) :
    execute .checked ⟨some [((10, 7, 1), record .token)], some 11⟩ counter request history =
      ((counter, .unavailable .missingCredentialRecord request), history ++ [⟨55, .unavailable .missingCredentialRecord⟩]) := rfl

theorem other_snapshot_is_not_substituted (history) :
    execute .checked ⟨some [((9, 7, 2), record .token)], some 11⟩ counter request history =
      ((counter, .unavailable .missingCredentialRecord request), history ++ [⟨55, .unavailable .missingCredentialRecord⟩]) := rfl

theorem missing_credential_is_explicit (history) :
    execute .checked (environment .token) counter { request with credential := none } history =
      ((counter, .unavailable .missingCredential { request with credential := none }),
        history ++ [⟨55, .unavailable .missingCredential⟩]) := rfl

theorem other_lookup_error_is_logged (history) :
    execute (.otherCredential (99, 1)) (environment .token) counter request history =
      ((counter, .completed (known .token) ⟨[], none, .error .missingCredentialRecord⟩),
        history ++ [⟨55, .completed (.error .missingCredentialRecord)⟩]) := rfl

theorem no_received_request_is_not_1469 :
    ¬ ImproperCheckForCredentialExpiration
      { model (known .token) skipped with received := fun _ => False } () :=
  unreceivedRequest_excludes_1469 (fun impossible => impossible)

theorem absent_credential_is_not_1469 :
    ¬ ImproperCheckForCredentialExpiration
      { model (known .token) skipped with credential := fun _ => none } () :=
  noReceivedCredential_excludes_1469 rfl

end CWE.CredentialExpirationExamples
