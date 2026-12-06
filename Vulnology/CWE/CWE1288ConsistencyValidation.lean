import Vulnology.CWE.InputValidationProperties

/-! CWE-1288, Base. Validate a relation over the actual compound input fields.
The relation can constrain any number of fields, including metadata and data. -/
namespace CWE

abbrev ImproperConsistencyValidation
    (p : ProjectedValidation Input (List Field)) (input : Input) : Prop :=
  ImproperInputValidation p.validation input

end CWE
