import Vulnology.CWE.SecurityRecordingModel

namespace CWE

/-- CWE-221 adds a causal consequence for this SAME recorded information;
missing/improper recording alone does not establish the class. -/
structure SecurityInformationLoss (Context Information Use : Type) where
  recording : SecurityRecordingInformation Context Information
  improperlyRecorded : Context → Information → Prop
  used : Context → Information → Use → Prop
  recordingCausedIncorrectDecision : Context → Information → Use → Prop
  recordingHamperedLaterAnalysis : Context → Information → Use → Prop

variable {Context Information Use Transformation : Type}

def InformationLossOrOmission (m : SecurityInformationLoss Context Information Use) (context : Context) : Prop :=
  m.recording.inScope context ∧ ∃ information use,
    m.recording.important context information ∧
    (¬ m.recording.recorded context information ∨ m.improperlyRecorded context information) ∧
    m.used context information use ∧
    (m.recordingCausedIncorrectDecision context information use ∨ m.recordingHamperedLaterAnalysis context information use)

/-- CWE-222 allows a length or semantic-boundary cut in any of three channels.
Potential new source/nature ambiguity suffices; an actual attack is not required. -/
structure SecurityInformationTruncation (Context Information Transformation : Type) where
  inScope : Context → Prop
  relevant : Context → Information → Prop
  performed : Context → Transformation → Prop
  input : Transformation → Information → Prop
  displayTruncated : Context → Transformation → Prop
  recordingTruncated : Context → Transformation → Prop
  processingTruncated : Context → Transformation → Prop
  canObscureSourceOrNature : Context → Transformation → Information → Prop

def TruncationOfSecurityRelevantInformation
    (m : SecurityInformationTruncation Context Information Transformation) (context : Context) : Prop :=
  m.inScope context ∧ ∃ information transformation,
    m.relevant context information ∧ m.performed context transformation ∧ m.input transformation information ∧
    (m.displayTruncated context transformation ∨ m.recordingTruncated context transformation ∨ m.processingTruncated context transformation) ∧
    m.canObscureSourceOrNature context transformation information

theorem correct_uses_exclude_221 {m : SecurityInformationLoss Context Information Use} {context}
    (correct : ∀ information use, m.used context information use →
      ¬ m.recordingCausedIncorrectDecision context information use ∧ ¬ m.recordingHamperedLaterAnalysis context information use) :
    ¬ InformationLossOrOmission m context := by
  rintro ⟨_,information,use,_,_,used,consequence⟩
  rcases consequence with decision | analysis
  · exact (correct information use used).1 decision
  · exact (correct information use used).2 analysis

theorem no_actual_truncation_excludes_222 {m : SecurityInformationTruncation Context Information Transformation} {context}
    (complete : ∀ transformation, m.performed context transformation →
      ¬ m.displayTruncated context transformation ∧ ¬ m.recordingTruncated context transformation ∧ ¬ m.processingTruncated context transformation) :
    ¬ TruncationOfSecurityRelevantInformation m context := by
  rintro ⟨_,_,transformation,_,performed,_,cut,_⟩
  rcases cut with display | record | process
  · exact (complete transformation performed).1 display
  · exact (complete transformation performed).2.1 record
  · exact (complete transformation performed).2.2 process

end CWE
