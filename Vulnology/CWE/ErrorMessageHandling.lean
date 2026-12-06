import Vulnology.CWE.InformationExposure
import Vulnology.Mod.ExceptionalHandling

namespace CWE.ErrorMessageHandling

def handling (messages : InformationInsertion Site Artifact Information)
    (base : ExceptionalConditionHandling Site Condition Artifact)
    (allowed : Site → Condition → Information → Prop) : ExceptionalConditionHandling Site Condition Artifact :=
  { base with intended := fun site condition response => base.intended site condition response ∧
      ∀ artifact information, response = some artifact → messages.content.contains artifact information →
        messages.content.sensitive information → allowed site condition information }

theorem returnedSensitiveErrorViolatesResponsePolicy :
    ∀ {Site Artifact Information Condition : Type} {messages : InformationInsertion Site Artifact Information}
      {record : ExceptionalConditionHandling Site Condition Artifact} {allowed : Site → Condition → Information → Prop} {site : Site},
    SensitiveErrorMessage messages site →
    record.inScope site ∧ record.reached site →
    (∀ artifact information, messages.content.produced site artifact → messages.generatedError site artifact →
      messages.content.contains artifact information → messages.content.sensitive information →
      ∃ condition, record.unusual site condition ∧ record.holds site condition ∧
        record.responded site condition (some artifact) ∧ ¬ allowed site condition information) →
    ImproperExceptionalConditionHandling (handling messages record allowed) site := by
  intro Site Artifact Information Condition messages record allowed site child reached bind
  obtain ⟨artifact, information, ⟨_, produced, contains, sensitive⟩, generated⟩ := child
  obtain ⟨condition, unusual, actual, sent, forbidden⟩ := bind artifact information produced generated contains sensitive
  exact ⟨reached.1, reached.2, condition, some artifact, unusual, actual, sent,
    fun policy => forbidden (policy.2 artifact information rfl contains sensitive)⟩

namespace Examples

inductive Field where | privateDetail | code deriving DecidableEq

def messages : InformationInsertion Nat (List Field) Field where
  content := {
    inScope := fun site => site = 8
    produced := fun site artifact => site = 8 ∧ artifact = [.privateDetail, .code]
    contains := fun artifact field => field ∈ artifact
    sensitive := fun field => field = .privateDetail }
  generatedError site artifact := site = 8 ∧ artifact = [.privateDetail, .code]
  writtenLog _ _ := False
  insertedDebugCode _ _ := False

def record (replySite : Nat) (reply : List Field) : ExceptionalConditionHandling Nat Unit (List Field) where
  inScope site := site = 8
  reached site := site = 8
  unusual _ _ := True
  holds site _ := site = 8
  intended _ _ _ := True
  responded site _ response := site = replySite ∧ response = some reply

theorem sensitiveMessage : SensitiveErrorMessage messages 8 :=
  ⟨[.privateDetail, .code], .privateDetail, ⟨rfl, ⟨rfl, rfl⟩, List.Mem.head _, rfl⟩, ⟨rfl, rfl⟩⟩

theorem forbiddenReply : ImproperExceptionalConditionHandling
    (handling messages (record 8 [.privateDetail, .code]) (fun _ _ _ => False)) 8 := by
  apply returnedSensitiveErrorViolatesResponsePolicy sensitiveMessage ⟨rfl, rfl⟩
  intro artifact information produced _ _ _
  exact ⟨(), trivial, rfl, ⟨rfl, congrArg some produced.2⟩, id⟩

theorem sanitizedReply : ¬ ImproperExceptionalConditionHandling
    (handling messages (record 8 [.code]) (fun _ _ _ => False)) 8 := by
  apply correctResponses_exclude_exceptionalHandlingFailure
  intro condition response _ returned
  refine ⟨trivial, ?_⟩
  intro artifact field same contains sensitive
  have artifactEq := Option.some.inj (same.symm.trans returned.2)
  subst artifact
  change field = .privateDetail at sensitive
  subst field
  exact (show Field.privateDetail ∉ [Field.code] from by decide) contains

end Examples
end CWE.ErrorMessageHandling
