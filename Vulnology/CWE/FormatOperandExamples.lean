import Vulnology.CWE.CalendarFormat
import Vulnology.CWE.FormatOperandExposure
import Vulnology.CWE.FormatOperandValidation

namespace CWE.FormatOperand.Calendar.Examples

def pattern (source : Origin) : Argument := ⟨.text "%Y-%m-%d", some source⟩
def publicDay : Argument := ⟨.day [2004,2,29], some .request⟩
def use (f : Callee) (p : Argument) : Observation := ⟨some ⟨f,p,publicDay⟩,"2004-02-29"⟩
def externalUse := use .strftime (pattern .request)

theorem from_request : externalUse.violation := by decide
theorem external_catalogue : (use .strftime (pattern .managedCatalogue)).violation := by decide
theorem external_data_only : ¬ (use .strftime (pattern .product)).violation := by decide
theorem other_callee : ¬ (use .label (pattern .request)).violation := by decide
theorem non_string : ¬ (use .strftime publicDay).violation := by decide
theorem no_call : ¬ (⟨none,"unprinted"⟩ : Observation).violation := by decide

theorem validation_boundary : externalUse.violation ∧ ¬ ∃ b,
    ImproperInputValidation (externalUse.model.validation () (fun _ => False) (fun _ => True) (fun _ => none)) b :=
  ⟨from_request,no_required_validation _ _ _ _⟩

def approved : ControlSphereExposure Unit Unit Unit Unit Unit := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ _ => some true⟩

theorem exposure_boundary : externalUse.violation ∧
    ¬ ExposureOfResourceToWrongSphere (externalUse.model.provision approved (fun _ _ _ _ _ _ => True)) () :=
  ⟨from_request,approved_presentation _ _ _ _ (fun _ _ _ _ _ => rfl)⟩

end CWE.FormatOperand.Calendar.Examples
