import Vulnology.CWE.InputValidationProperties

/-! CWE-1284, Base. Check the quantity actually specified by received input.
Quantities may be lengths, rates, amounts, frequencies or other measures. -/
namespace CWE

abbrev ImproperQuantityValidation (p : ProjectedValidation Input Quantity) (input : Input) : Prop :=
  ImproperInputValidation p.validation input

end CWE
