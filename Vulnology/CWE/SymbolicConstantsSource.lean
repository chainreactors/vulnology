import Vulnology.CWE.CWE1106InsufficientSymbolicConstants
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.ConstantReturnSource

namespace CWE.SymbolicConstants.Source

structure Input where
  language : String
  revision : String
  callable : String
  source : String
  policy : String

inductive Error where
  | policy (error : SourcePolicy.Error)
  | unknownEvolutionRequirement
  | invalidEvolutionRequirement
  | implementation (error : ConstantReturnSource.Error)
  deriving DecidableEq

def Input.mayNeedChange (input : Input) : Except Error Bool := do
  (SourcePolicy.booleanAssertion ⟨input.language, input.revision, input.callable⟩
    "# witness evolving literal/1" "may-change" input.policy).mapError fun error => match error with
      | .document error => Error.policy error
      | .unknownAssertion => Error.unknownEvolutionRequirement
      | .invalidAssertion => Error.invalidEvolutionRequirement

/-- The shared reader admits only a direct string literal. A symbolic return
or unsupported declaration cannot become an empty inventory or a safe verdict. -/
def verdict (report : ConstantReturnSource.Report) (input : Input) : Except Error Bool := do
  let needed ← input.mayNeedChange
  let value ← (report.observe input.language input.revision input.callable input.source).mapError Error.implementation
  let uses : List (LiteralConstants.Use String String String) := [⟨input.callable, value, .literal⟩]
  return decide (CWE.InsufficientUseOfSymbolicConstants uses (fun _ => needed = true))

end CWE.SymbolicConstants.Source
