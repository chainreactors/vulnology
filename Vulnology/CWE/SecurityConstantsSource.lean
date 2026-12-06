import Vulnology.CWE.CWE547HardCodedSecurityConstants
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.ConstantReturnSource

namespace CWE.SecurityConstants.Source

structure Input where
  language : String
  revision : String
  callable : String
  source : String
  policy : String

inductive Error where
  | policy (error : SourcePolicy.BooleanError)
  | implementation (error : ConstantReturnSource.Error)
  deriving DecidableEq

/-- The host independently approves this use's security role. Literal text
alone cannot establish criticality or an observed maintenance mistake. -/
def verdict (report : ConstantReturnSource.Report) (input : Input) : Except Error Bool := do
  let critical ← (SourcePolicy.booleanAssertion ⟨input.language, input.revision, input.callable⟩
    "# witness security-critical literal/1" "security-critical" input.policy).mapError Error.policy
  let value ← (report.observe input.language input.revision input.callable input.source).mapError Error.implementation
  let uses : List (LiteralConstants.Use String String String) := [⟨input.callable, value, .literal⟩]
  return decide (CWE.UseOfHardCodedSecurityRelevantConstants uses (fun _ => critical = true))

end CWE.SecurityConstants.Source
