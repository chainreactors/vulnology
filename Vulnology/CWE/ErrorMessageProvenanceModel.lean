import Vulnology.CWE.InformationExposure

namespace CWE

/-- Message content, actual generation provenance and observability are separate.
Neither 210 nor 211 requires a read or an unhandled/unsanitized exception. -/
structure ErrorMessageProvenance (Occurrence Artifact Information Operation Condition : Type) where
  insertion : InformationInsertion Occurrence Artifact Information
  identifiesError : Occurrence → Operation → Condition → Prop
  createsOwnMessage : Occurrence → Operation → Condition → Artifact → Prop
  performs : Occurrence → Operation → Prop
  externallyGenerates : Occurrence → Operation → Artifact → Prop
  notDirectlyGeneratedOrControlled : Occurrence → Operation → Artifact → Prop

variable {Occurrence Artifact Information Operation Condition : Type}

def SelfGeneratedSensitiveError
    (m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition) (occurrence : Occurrence) : Prop :=
  ∃ artifact information operation condition,
    m.insertion.content.SensitiveAt occurrence artifact information ∧ m.insertion.generatedError occurrence artifact ∧
    m.identifiesError occurrence operation condition ∧ m.createsOwnMessage occurrence operation condition artifact

def ExternallyGeneratedSensitiveError
    (m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition) (occurrence : Occurrence) : Prop :=
  ∃ artifact information operation,
    m.insertion.content.SensitiveAt occurrence artifact information ∧ m.insertion.generatedError occurrence artifact ∧
    m.performs occurrence operation ∧ m.externallyGenerates occurrence operation artifact ∧
    m.notDirectlyGeneratedOrControlled occurrence operation artifact

theorem self_generated_implies_209
    {m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition} {occurrence}
    (actual : SelfGeneratedSensitiveError m occurrence) : SensitiveErrorMessage m.insertion occurrence := by
  rcases actual with ⟨artifact,information,_,_,content,error,_,_⟩
  exact ⟨artifact,information,content,error⟩
theorem externally_generated_implies_209
    {m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition} {occurrence}
    (actual : ExternallyGeneratedSensitiveError m occurrence) : SensitiveErrorMessage m.insertion occurrence := by
  rcases actual with ⟨artifact,information,_,content,error,_,_,_⟩
  exact ⟨artifact,information,content,error⟩
theorem no_sensitive_messages_excludes_210_211
    {m : ErrorMessageProvenance Occurrence Artifact Information Operation Condition} {occurrence}
    (safe : ∀ artifact information, ¬ m.insertion.content.SensitiveAt occurrence artifact information) :
    ¬ SelfGeneratedSensitiveError m occurrence ∧ ¬ ExternallyGeneratedSensitiveError m occurrence := by
  have noError := (noSensitiveContent_excludes_insertions safe).1
  exact ⟨fun actual => noError (self_generated_implies_209 actual),fun actual => noError (externally_generated_implies_209 actual)⟩

end CWE
