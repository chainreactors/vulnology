import Vulnology.CWE.InputValidationProperties

/-! CWE-1287, Base. The inferred type of this input must match its expected
type. A claimed type tag is not evidence of the actual inferred type. -/
namespace CWE

abbrev ImproperTypeValidation (p : TypeValidation Input Tag) (input : Input) : Prop :=
  ImproperInputValidation p.validation input

end CWE
