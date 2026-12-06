import Vulnology.CWE.LiteralConstants

namespace CWE

/-- One initialization, identified by the target element's declaration or use
site. Provenance concerns the value supplied at this boundary. Notation concerns
the expression at this site, even when a named constant denotes a fixed value. -/
structure InitializerInput (Site Value Symbol : Type) extends LiteralConstants.Use Site Value Symbol where
  fixedInCode : Bool
  simpleInteger : Bool
  staticConstantElement : Bool

end CWE
