import Vulnology.CWE.PresentationRecording

namespace VulnologyTests.Proofs.PresentationRecording

theorem case_451_defective_record_consumed : (
open CWE in ∀ {O I U : Type} {m : CriticalPresentation O} {o} (r : SecurityInformationLoss O I U) (i : I) (u : U), MisrepresentationOfCriticalInformation m o → (m.ui o → r.recording.inScope o) → (m.critical o → r.recording.important o i) → (¬ m.adequate o → ¬ r.recording.recorded o i ∨ r.improperlyRecorded o i) → r.used o i u → (r.recordingCausedIncorrectDecision o i u ∨ r.recordingHamperedLaterAnalysis o i u) → InformationLossOrOmission r o
) :=
@CWE.CriticalPresentation.recorded_loss

theorem case_451_obscured_with_intact_record : (
open CWE in ∃ (m : CriticalPresentation Unit) (r : SecurityInformationLoss Unit Unit Unit), MisrepresentationOfCriticalInformation m () ∧ r.recording.important () () ∧ r.recording.recorded () () ∧ ¬ InformationLossOrOmission r ()
) :=
@CWE.CriticalPresentation.obscured_with_intact_record

end VulnologyTests.Proofs.PresentationRecording
