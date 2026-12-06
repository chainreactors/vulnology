import Vulnology.CWE.ExceptionTypeBreadth
import Vulnology.CWE.SecurityInformationModel

namespace CWE.ExceptionType

structure Review (T Decision : Type) where
  site : Site T
  cause : T
  relevant : Prop
  recordedType : Option T
  completedDecision : Option Decision
  classify : T → Decision

def Review.loss (r : Review T Decision) : SecurityInformationLoss (Site T) T Decision where
  recording := {
    inScope := fun site => site = r.site
    important := fun _ t => t = r.cause ∧ r.relevant
    requiredDelivery := fun _ t mode => t = r.cause ∧ r.relevant ∧ mode = .record
    recorded := fun _ t => r.recordedType = some t
    displayed := fun _ _ => False }
  improperlyRecorded := fun _ t => ∃ tag, r.recordedType = some tag ∧ tag ≠ t
  used := fun _ t decision => t = r.cause ∧ r.completedDecision = some decision ∧
    ∃ tag, r.recordedType = some tag ∧ r.classify tag = decision
  recordingCausedIncorrectDecision := fun _ t decision => decision ≠ r.classify t
  recordingHamperedLaterAnalysis := fun _ _ _ => False

theorem nominalRecord_implies_informationLoss {sub : T → T → Prop} {r : Review T Decision}
    (broad : TooBroad sub r.site) (relevant : r.relevant) (written : r.recordedType = some r.site.nominal)
    (used : r.completedDecision = some (r.classify r.site.nominal))
    (requiresPrecision : ∀ t, r.classify t = r.classify r.cause → ∃ b ∈ r.site.bounds, sub t b) :
    InformationLossOrOmission r.loss r.site := by
  have wrong : r.classify r.site.nominal ≠ r.classify r.cause :=
    fun equal => broad.2 (requiresPrecision _ equal)
  exact ⟨rfl, r.cause, r.classify r.site.nominal, ⟨rfl, relevant⟩,
    Or.inr ⟨r.site.nominal, written, fun equal => wrong (congrArg r.classify equal)⟩,
    ⟨rfl, used, r.site.nominal, written, rfl⟩, Or.inl wrong⟩

theorem preciseRecord_excludes_informationLoss {r : Review T Decision}
    (precise : r.recordedType = some r.cause) : ¬ InformationLossOrOmission r.loss r.site := by
  rintro ⟨_, t, _, ⟨rfl, _⟩, missing | ⟨tag, written, different⟩, _⟩
  · exact missing precise
  · exact different (Option.some.inj (written.symm.trans precise))

theorem unreviewedRecord_excludes_informationLoss {r : Review T Decision}
    (pending : r.completedDecision = none) : ¬ InformationLossOrOmission r.loss r.site := by
  rintro ⟨_, _, _, _, _, ⟨_, completed, _⟩, _⟩
  exact Option.noConfusion (pending.symm.trans completed)

end CWE.ExceptionType
