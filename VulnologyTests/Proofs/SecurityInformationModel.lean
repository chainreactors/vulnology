import Vulnology.CWE.SecurityInformationModel

namespace VulnologyTests.Proofs.SecurityInformationModel

theorem case_222_to_221_attributed_outcome : (
open CWE in ∀ {C I T U : Type} (cut : SecurityInformationTruncation C I T) (loss : SecurityInformationLoss C I U)
    (later : T → U) (c : C), TruncationOfSecurityRelevantInformation cut c →
  (cut.inScope c → loss.recording.inScope c) →
  (∀ i, cut.relevant c i → loss.recording.important c i) →
  (∀ t i, cut.performed c t → cut.input t i →
    (cut.displayTruncated c t ∨ cut.recordingTruncated c t ∨ cut.processingTruncated c t) →
    loss.improperlyRecorded c i ∧ loss.used c i (later t)) →
  (∀ t i, cut.canObscureSourceOrNature c t i → loss.used c i (later t) →
    loss.recordingHamperedLaterAnalysis c i (later t)) → InformationLossOrOmission loss c
) :=
open CWE in fun cut loss later c ⟨sc,i,t,relevant,performed,input,short,canObscure⟩ scope important persisted impaired => by
  obtain ⟨recorded,used⟩ := persisted t i performed input short
  exact ⟨scope sc,i,later t,important i relevant,Or.inr recorded,used,Or.inr (impaired t i canObscure used)⟩

theorem case_223_to_221_attributed_outcome : (
open CWE in ∀ {C I U : Type} (loss : SecurityInformationLoss C I U) (c : C), OmissionOfSecurityRelevantInformation loss.recording c →
  (∀ i channel, loss.recording.requiredDelivery c i channel → channel = .record) →
  (∀ i, loss.recording.important c i → ¬ loss.recording.recorded c i →
    ∃ u, loss.used c i u ∧ loss.recordingHamperedLaterAnalysis c i u) → InformationLossOrOmission loss c
) :=
open CWE in fun loss c ⟨scope,i,channel,important,required,omitted⟩ record later => by
  obtain rfl := record i channel required
  obtain ⟨u,used,harm⟩ := later i important omitted
  exact ⟨scope,i,u,important,Or.inl omitted,used,Or.inr harm⟩

theorem case_224_to_221_attributed_outcome : (
open CWE in ∀ {C R E N U : Type} (names : CanonicalSecurityRecording C R E N)
    (loss : SecurityInformationLoss C R U) (c : C), ObscuredSecurityInformationByAlternateName names c →
  (names.inScope c → loss.recording.inScope c) →
  (∀ r, names.securityRelevant c r → loss.recording.important c r) →
  (∀ r e canon, names.written c r → names.affected c r e → names.requiresCanonical c e →
    names.canonical c e = some canon → ¬ names.named r canon → loss.improperlyRecorded c r) →
  (∀ r e alt canon, names.affected c r e → names.canonical c e = some canon →
    names.resolvesTo c alt e → alt ≠ canon → names.named r alt → ¬ names.named r canon →
    ∃ u, loss.used c r u ∧ loss.recordingCausedIncorrectDecision c r u) → InformationLossOrOmission loss c
) :=
open CWE in fun names loss c ⟨sc,r,e,alt,canon,written,security,affected,required,canonical,resolves,diff,named,absent⟩ scope important contract decision => by
  obtain ⟨u,used,wrong⟩ := decision r e alt canon affected canonical resolves diff named absent
  exact ⟨scope sc,r,u,important r security,Or.inr (contract r e canon written affected required canonical absent),used,Or.inl wrong⟩

end VulnologyTests.Proofs.SecurityInformationModel
