import VulnologyExamples.PasswordChangeExamples

namespace VulnologyTests.Proofs.PasswordChangeExamples

theorem password_change_unchecked_changes_without_authentication : (
CWE.UnverifiedPasswordChange
  (CWE.PasswordChangeProtocol.model CWE.PasswordChangeProtocol.unchecked) CWE.PasswordChangeExamples.request
) :=
CWE.PasswordChangeExamples.unchecked_changes_without_authentication

theorem password_change_ignored_rejection_changes_without_authentication : (
CWE.UnverifiedPasswordChange
  (CWE.PasswordChangeProtocol.model CWE.PasswordChangeProtocol.ignored) CWE.PasswordChangeExamples.request
) :=
CWE.PasswordChangeExamples.ignored_rejection_changes_without_authentication

theorem password_change_original_password_allows_change : (
(CWE.PasswordChangeProtocol.repaired
    (let __src := CWE.PasswordChangeExamples.request;
    { context := __src.context, evidence := CWE.PasswordChangeExamples.original, replacement := __src.replacement,
      routine := __src.routine })).Changed
) :=
CWE.PasswordChangeExamples.original_password_allows_change

theorem password_change_alternate_authentication_without_old_password_allows_change : (
CWE.PasswordChangeExamples.alternateEvidence.original =
    Option.none ∧
  (CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      { context := __src.context, evidence := CWE.PasswordChangeExamples.alternateEvidence,
        replacement := __src.replacement, routine := __src.routine })).Changed
) :=
CWE.PasswordChangeExamples.alternate_authentication_without_old_password_allows_change

theorem password_change_no_authentication_rejected : (
(CWE.PasswordChangeProtocol.repaired
      CWE.PasswordChangeExamples.request).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.authenticationRejected
) :=
CWE.PasswordChangeExamples.no_authentication_rejected

theorem password_change_wrong_old_password_rejected : (
(CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      { context := __src.context, evidence := { original := Option.some 999, alternate := Option.none },
        replacement := __src.replacement, routine := __src.routine })).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.authenticationRejected
) :=
CWE.PasswordChangeExamples.wrong_old_password_rejected

theorem password_change_alternate_wrong_identity_rejected : (
(CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      { context := __src.context,
        evidence :=
          { original := Option.none,
            alternate :=
              Option.some
                (let __src := CWE.PasswordChangeExamples.session;
                { issuer := __src.issuer, subject := 8, challenge := __src.challenge, verified := __src.verified }) },
        replacement := __src.replacement, routine := __src.routine })).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.authenticationRejected
) :=
CWE.PasswordChangeExamples.alternate_wrong_identity_rejected

theorem password_change_alternate_wrong_context_rejected : (
(CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      { context := __src.context,
        evidence :=
          { original := Option.none,
            alternate :=
              Option.some
                (let __src := CWE.PasswordChangeExamples.session;
                { issuer := __src.issuer, subject := __src.subject, challenge := 8, verified := __src.verified }) },
        replacement := __src.replacement, routine := __src.routine })).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.authenticationRejected
) :=
CWE.PasswordChangeExamples.alternate_wrong_context_rejected

theorem password_change_missing_current_is_error : (
(CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      {
        context :=
          let __src := CWE.PasswordChangeExamples.sampleContext;
          { identity := __src.identity, actor := __src.actor, issuer := __src.issuer, challenge := __src.challenge,
            current := Option.none, feasible := __src.feasible, authorized := __src.authorized },
        evidence := __src.evidence, replacement := __src.replacement, routine := __src.routine })).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.missingCurrent
) :=
CWE.PasswordChangeExamples.missing_current_is_error

theorem password_change_missing_replacement_is_error : (
(CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      { context := __src.context, evidence := __src.evidence, replacement := Option.none,
        routine := __src.routine })).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.missingReplacement
) :=
CWE.PasswordChangeExamples.missing_replacement_is_error

theorem password_change_forgotten_flow_is_separate : (
(CWE.PasswordChangeProtocol.repaired
      (let __src := CWE.PasswordChangeExamples.request;
      { context := __src.context, evidence := __src.evidence, replacement := __src.replacement,
        routine := Bool.false })).verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.wrongFlow
) :=
CWE.PasswordChangeExamples.forgotten_flow_is_separate

theorem password_change_rejection_preserves_audit_history : (
∀
  (history : List CWE.PasswordOperationProtocol.Audit),
  (CWE.PasswordChangeProtocol.execute CWE.PasswordChangeProtocol.repaired CWE.PasswordChangeExamples.request
        history).snd =
    history ++
      [{ identity := 7, actor := 99, check := Option.some Bool.false, established := Option.none,
          verdict :=
            CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.authenticationRejected }]
) :=
CWE.PasswordChangeExamples.rejection_preserves_audit_history

theorem password_change_repaired_excludes_all : (
∀ (request : CWE.PasswordChangeProtocol.Request),
  ¬CWE.UnverifiedPasswordChange (CWE.PasswordChangeProtocol.model CWE.PasswordChangeProtocol.repaired) request
) :=
CWE.PasswordChangeProtocol.repaired_excludes_all

theorem password_change_repaired_changes_valid_request : (
∀ (request : CWE.PasswordChangeProtocol.Request)
  (current replacement : Nat),
  request.context.feasible = Bool.true →
    request.routine = Bool.true →
      request.context.current = Option.some current →
        request.replacement = Option.some replacement →
          replacement ≠ current →
            CWE.PasswordOperationProtocol.verified request.context request.evidence →
              (CWE.PasswordChangeProtocol.repaired request).Changed
) :=
CWE.PasswordChangeProtocol.repaired_changes_valid_request

end VulnologyTests.Proofs.PasswordChangeExamples
