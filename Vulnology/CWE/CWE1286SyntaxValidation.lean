import Vulnology.CWE.InputValidationProperties

/-! CWE-1286, Base. Validate well-formedness against the approved grammar.
Successful parsing at this boundary is separate from later interpretation. -/
namespace CWE

abbrev ImproperSyntaxValidation (p : SyntaxValidation Input Syntax) (input : Input) : Prop :=
  ImproperInputValidation p.validation input

end CWE
