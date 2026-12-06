import Vulnology.Theories.ConstantReturnSource
import Vulnology.Theories.SourcePolicy

namespace ReturnValueSpecification

inductive Error where
  | document (reason : SourcePolicy.Error)
  | invalidAssertion
  deriving DecidableEq

/-- Read one independently approved literal return assertion for an exact
callable and revision. The caller chooses the document kind; neither an absent
assertion nor unsupported literal syntax supplies a default specification. -/
def read (scope : SourcePolicy.Scope) (header document : String) : Except Error String := do
  let line ← (SourcePolicy.assertion scope header document).mapError Error.document
  let quoted ← CheckedInput.require .invalidAssertion (ConstantReturnSource.consume "return: " line)
  let (value, trailing) ← CheckedInput.require .invalidAssertion (ConstantReturnSource.quoted quoted)
  if !trailing.all ConstantReturnSource.horizontal then throw .invalidAssertion
  return value

end ReturnValueSpecification
