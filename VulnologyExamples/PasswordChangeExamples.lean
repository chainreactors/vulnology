import Vulnology.CWE.PasswordChangeProtocol

namespace CWE.PasswordChangeExamples

open PasswordOperationProtocol PasswordChangeProtocol

abbrev sampleContext : SettingContext := ⟨7, 99, 2, 3, some 100, true, false⟩
abbrev session : AuthenticationProtocol.Credential := ⟨2, 7, 3, true⟩
abbrev absent : Evidence := ⟨none, none⟩
abbrev original : Evidence := ⟨some 100, none⟩
abbrev alternateEvidence : Evidence := ⟨none, some session⟩
abbrev request : PasswordChangeProtocol.Request := ⟨sampleContext, absent, some 200, true⟩

theorem unchecked_changes_without_authentication : UnverifiedPasswordChange (model unchecked) request := by
  refine ⟨⟨trivial, trivial, rfl⟩, ⟨rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, supported⟩
  exact (by decide : ¬ verified sampleContext absent) supported

theorem ignored_rejection_changes_without_authentication : UnverifiedPasswordChange (model ignored) request := by
  refine ⟨⟨trivial, trivial, rfl⟩, ⟨rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, supported⟩
  exact (by decide : ¬ verified sampleContext absent) supported

theorem original_password_allows_change :
    (repaired { request with evidence := original }).Changed := ⟨rfl, by decide⟩

theorem alternate_authentication_without_old_password_allows_change :
    alternateEvidence.original = none ∧ (repaired { request with evidence := alternateEvidence }).Changed :=
  ⟨rfl, rfl, by decide⟩

theorem no_authentication_rejected : (repaired request).verdict = .error .authenticationRejected := rfl

theorem wrong_old_password_rejected :
    (repaired { request with evidence := ⟨some 999, none⟩ }).verdict = .error .authenticationRejected := rfl

theorem alternate_wrong_identity_rejected :
    (repaired { request with evidence := ⟨none, some { session with subject := 8 }⟩ }).verdict = .error .authenticationRejected := rfl

theorem alternate_wrong_context_rejected :
    (repaired { request with evidence := ⟨none, some { session with challenge := 8 }⟩ }).verdict = .error .authenticationRejected := rfl

theorem missing_current_is_error :
    (repaired { request with context := { sampleContext with current := none } }).verdict = .error .missingCurrent := rfl

theorem missing_replacement_is_error :
    (repaired { request with replacement := none }).verdict = .error .missingReplacement := rfl

theorem forgotten_flow_is_separate :
    (repaired { request with routine := false }).verdict = .error .wrongFlow := rfl

theorem rejection_preserves_audit_history (history) :
    (execute repaired request history).2 = history ++ [⟨7, 99, some false, none, .error .authenticationRejected⟩] := rfl

end CWE.PasswordChangeExamples
