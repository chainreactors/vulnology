import Vulnology.CWE.CWE1068DesignConsistency
import Vulnology.Theories.ReturnValueSpecification

namespace CWE.DesignConsistency.Source

structure Input where
  language : String
  revision : String
  callable : String
  source : String
  documentation : String

inductive Error where
  | invalidDocument
  | wrongDesignScope
  | invalidAssertion
  | documentText (error : SourcePhysicalLines.Error)
  | implementation (error : ConstantReturnSource.Error)
  deriving DecidableEq

/-- This admitted design fragment specifies the direct string result of one
callable in an exact source revision. The host approves its relevance. -/
def Input.design (input : Input) : Except Error (Design String Unit String Nat) := do
  let value ← (ReturnValueSpecification.read ⟨input.language, input.revision, input.callable⟩
    "# witness documented design/1" input.documentation).mapError fun error => match error with
      | .document .invalidDocument => Error.invalidDocument
      | .document .wrongScope => Error.wrongDesignScope
      | .document (.documentText error) => Error.documentText error
      | .invalidAssertion => Error.invalidAssertion
  return ⟨[⟨input.callable, (), value, 5⟩]⟩

def verdict (report : ConstantReturnSource.Report) (input : Input) : Except Error Bool := do
  let design ← input.design
  let actual ← (report.observe input.language input.revision input.callable input.source).mapError Error.implementation
  let behavior : ClaimObservation.Behavior String Unit String := ⟨input.callable, fun () => some actual⟩
  return decide (CWE.InconsistencyBetweenImplementationAndDocumentedDesign design behavior)

end CWE.DesignConsistency.Source
