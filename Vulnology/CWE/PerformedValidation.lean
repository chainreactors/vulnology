import Vulnology.CWE.InputValidationProperties

namespace CWE

/-- The host has designated these received inputs and this function as a
required check. Both Boolean return values are performed decisions. -/
def ValidationSite.performed (check : Input → Bool) : ValidationSite Input where
  inScope _ := True
  received _ := True
  mustValidate _ := True
  check i := some (check i)

theorem InputValidation.performed_iff {v : InputValidation Input} {check : Input → Bool}
    (site : v.site = ValidationSite.performed check) (i : Input) :
    ImproperInputValidation v i ↔ ¬ (check i = true ↔ v.property i) := by
  simp [ImproperInputValidation, Applies, Correct, site, ValidationSite.performed,
    Decision.Correct, Decision.Agrees]

end CWE
