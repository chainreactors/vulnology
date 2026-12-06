import Vulnology.CWE.ExceptionTypeRecord

namespace VulnologyTests.Proofs.ExceptionTypeRecord

theorem case_396_to_221_recorded_nominal_tag_changes_completed_decision : (
open CWE CWE.ExceptionType in ∀ {T D : Type} (sub : T → T → Prop) (r : Review T D),
  CatchForGenericException sub r.site → r.relevant → r.recordedType = some r.site.nominal →
  r.completedDecision = some (r.classify r.site.nominal) →
  (∀ t, r.classify t = r.classify r.cause → ∃ b ∈ r.site.bounds, sub t b) →
  InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in fun _ _ defect => nominalRecord_implies_informationLoss defect.2

theorem case_396_and_221_coarse_tag_drives_different_decision : (
open CWE CWE.ExceptionType in let r : Review Nat Nat := ⟨⟨.handler, 1, [0]⟩, 0, True, some 1, some 1, id⟩
  CatchForGenericException Nat.le r.site ∧ InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in by
  let r : Review Nat Nat := ⟨⟨.handler, 1, [0]⟩, 0, True, some 1, some 1, id⟩
  letI : DecidableRel Nat.le := Nat.decLe
  have defect : CatchForGenericException Nat.le r.site := by decide
  refine ⟨defect, nominalRecord_implies_informationLoss defect.2 trivial rfl rfl ?_⟩
  intro t decision
  have exactCause : t = 0 := decision
  exact ⟨0, by decide, exactCause ▸ Nat.le_refl _⟩

theorem case_396_precise_cause_record_survives_the_broad_declaration : (
open CWE CWE.ExceptionType in let r : Review Nat Nat := ⟨⟨.handler, 1, [0]⟩, 0, True, some 0, some 0, id⟩
  CatchForGenericException Nat.le r.site ∧ ¬ InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨by decide, preciseRecord_excludes_informationLoss rfl⟩

theorem case_396_coarse_record_without_a_completed_review : (
open CWE CWE.ExceptionType in let r : Review Nat Nat := ⟨⟨.handler, 1, [0]⟩, 0, True, some 1, none, id⟩
  CatchForGenericException Nat.le r.site ∧ ¬ InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨by decide, unreviewedRecord_excludes_informationLoss rfl⟩

theorem case_397_to_221_recorded_nominal_tag_changes_completed_decision : (
open CWE CWE.ExceptionType in ∀ {T D : Type} (sub : T → T → Prop) (r : Review T D),
  ThrowsForGenericException sub r.site → r.relevant → r.recordedType = some r.site.nominal →
  r.completedDecision = some (r.classify r.site.nominal) →
  (∀ t, r.classify t = r.classify r.cause → ∃ b ∈ r.site.bounds, sub t b) →
  InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in fun _ _ defect => nominalRecord_implies_informationLoss defect.2

theorem case_397_and_221_coarse_tag_drives_different_decision : (
open CWE CWE.ExceptionType in let r : Review Nat Nat := ⟨⟨.raiseOperand, 1, [0]⟩, 0, True, some 1, some 1, id⟩
  ThrowsForGenericException Nat.le r.site ∧ InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in by
  let r : Review Nat Nat := ⟨⟨.raiseOperand, 1, [0]⟩, 0, True, some 1, some 1, id⟩
  letI : DecidableRel Nat.le := Nat.decLe
  have defect : ThrowsForGenericException Nat.le r.site := by decide
  refine ⟨defect, nominalRecord_implies_informationLoss defect.2 trivial rfl rfl ?_⟩
  intro t decision
  have exactCause : t = 0 := decision
  exact ⟨0, by decide, exactCause ▸ Nat.le_refl _⟩

theorem case_397_precise_cause_record_survives_the_broad_declaration : (
open CWE CWE.ExceptionType in let r : Review Nat Nat := ⟨⟨.raiseOperand, 1, [0]⟩, 0, True, some 0, some 0, id⟩
  ThrowsForGenericException Nat.le r.site ∧ ¬ InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨by decide, preciseRecord_excludes_informationLoss rfl⟩

theorem case_397_coarse_record_without_a_completed_review : (
open CWE CWE.ExceptionType in let r : Review Nat Nat := ⟨⟨.raiseOperand, 1, [0]⟩, 0, True, some 1, none, id⟩
  ThrowsForGenericException Nat.le r.site ∧ ¬ InformationLossOrOmission r.loss r.site
) :=
open CWE CWE.ExceptionType in by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨by decide, unreviewedRecord_excludes_informationLoss rfl⟩

end VulnologyTests.Proofs.ExceptionTypeRecord
