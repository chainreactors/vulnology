import Vulnology.CWE.InputValidationProperties

/-! CWE-1285, Base. Validate the specified position against the actual target
resource. The admissibility policy may include bounds and authorization. -/
namespace CWE

abbrev ImproperIndexValidation (p : IndexValidation Input Resource) (input : Input) : Prop :=
  ImproperInputValidation p.validation input

end CWE
