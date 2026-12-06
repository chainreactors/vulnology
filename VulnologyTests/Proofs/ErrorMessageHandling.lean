import Vulnology.CWE.ErrorMessageHandling

namespace VulnologyTests.Proofs.ErrorMessageHandling

theorem case_209_to_755_generated_message_bound_to_exception_response : (
open CWE CWE.ErrorMessageHandling in ∀ {Site Artifact Information Condition : Type} {messages : InformationInsertion Site Artifact Information}
      {record : ExceptionalConditionHandling Site Condition Artifact} {allowed : Site → Condition → Information → Prop} {site : Site},
    SensitiveErrorMessage messages site →
    record.inScope site ∧ record.reached site →
    (∀ artifact information, messages.content.produced site artifact → messages.generatedError site artifact →
      messages.content.contains artifact information → messages.content.sensitive information →
      ∃ condition, record.unusual site condition ∧ record.holds site condition ∧
        record.responded site condition (some artifact) ∧ ¬ allowed site condition information) →
    ImproperExceptionalConditionHandling (handling messages record allowed) site
) :=
@CWE.ErrorMessageHandling.returnedSensitiveErrorViolatesResponsePolicy

theorem case_209_and_755_forbidden_detail_in_returned_error : (
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in SensitiveErrorMessage messages 8 ∧ ImproperExceptionalConditionHandling (handling messages (record 8 [.privateDetail, .code]) (fun _ _ _ => False)) 8
) :=
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in ⟨sensitiveMessage, forbiddenReply⟩

theorem case_209_sanitized_response_to_the_same_condition : (
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in SensitiveErrorMessage messages 8 ∧ ¬ ImproperExceptionalConditionHandling (handling messages (record 8 [.code]) (fun _ _ _ => False)) 8
) :=
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in ⟨sensitiveMessage, sanitizedReply⟩

theorem case_209_response_to_another_occurrence : (
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in SensitiveErrorMessage messages 8 ∧ ¬ ImproperExceptionalConditionHandling (handling messages (record 9 [.privateDetail, .code]) (fun _ _ _ => False)) 8
) :=
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in by
  refine ⟨sensitiveMessage, correctResponses_exclude_exceptionalHandlingFailure ?_⟩
  intro _ _ _ returned
  exact False.elim ((by decide : (8 : Nat) ≠ 9) returned.1)

theorem case_209_authorized_diagnostic_response : (
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in SensitiveErrorMessage messages 8 ∧ ¬ ImproperExceptionalConditionHandling (handling messages (record 8 [.privateDetail, .code]) (fun _ _ _ => True)) 8
) :=
open CWE CWE.ErrorMessageHandling CWE.ErrorMessageHandling.Examples in by
  refine ⟨sensitiveMessage, correctResponses_exclude_exceptionalHandlingFailure ?_⟩
  exact fun _ _ _ _ => ⟨trivial, fun _ _ _ _ _ => trivial⟩

end VulnologyTests.Proofs.ErrorMessageHandling
