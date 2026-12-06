import Vulnology.CWE.CriticalPresentation
import Vulnology.CWE.SecurityInformationModel

namespace CWE.CriticalPresentation

/-- A defective UI can coexist with a complete underlying record. The bridge
requires a recording defect of this item, a real use, and its causal consequence. -/
theorem recorded_loss {m : CriticalPresentation O} {o : O}
    (r : SecurityInformationLoss O I U) (item : I) (use : U)
    (bad : MisrepresentationOfCriticalInformation m o) (scope : m.ui o → r.recording.inScope o)
    (important : m.critical o → r.recording.important o item)
    (record : ¬ m.adequate o → ¬ r.recording.recorded o item ∨ r.improperlyRecorded o item)
    (used : r.used o item use)
    (effect : r.recordingCausedIncorrectDecision o item use ∨ r.recordingHamperedLaterAnalysis o item use) :
    InformationLossOrOmission r o :=
  ⟨scope bad.1, item, use, important bad.2.1, record bad.2.2.1, used, effect⟩

theorem obscured_with_intact_record :
    ∃ (m : CriticalPresentation Unit) (r : SecurityInformationLoss Unit Unit Unit),
      MisrepresentationOfCriticalInformation m () ∧ r.recording.important () () ∧
      r.recording.recorded () () ∧ ¬ InformationLossOrOmission r () := by
  let m : CriticalPresentation Unit := ⟨fun _ => True, fun _ => True, fun _ => False,
    fun _ facet risk => facet = .information ∧ risk = .obscured⟩
  let r : SecurityInformationLoss Unit Unit Unit := ⟨
    ⟨fun _ => True, fun _ _ => True, fun _ _ _ => False, fun _ _ => True, fun _ _ => False⟩,
    fun _ _ => False, fun _ _ _ => True, fun _ _ _ => False, fun _ _ _ => False⟩
  exact ⟨m, r, ⟨trivial, trivial, id, .information, .obscured, rfl, rfl⟩, trivial, trivial,
    correct_uses_exclude_221 (fun _ _ _ => ⟨id, id⟩)⟩

end CWE.CriticalPresentation
