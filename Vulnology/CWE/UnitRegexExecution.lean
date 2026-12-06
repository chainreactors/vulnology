import Vulnology.CWE.ExecutableRegex
import Vulnology.CWE.PythonUnitReader
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ExecutableRegex.Python

open PythonFullmatch

/-- The checked two-unit literal has only character and alternation nodes.
The call's variable is bound exclusively as the subject. -/
def application (e : Evidence) : Application Unit String String Unit String where
  matching := RegularExpressionMatching.observed e.pattern e.input (some e.matched) (· ∈ e.intended)
  userControls := fun _ v => v = e.input
  executablePart := fun _ _ _ => False
  receives := fun _ _ _ => False
  insertModifier := fun _ _ _ _ => False
  executionEnabled := fun _ _ => False

def rule : SourceInspection.Rule Report (Option Approval) UnitReader.Failure Evidence where
  inspect := UnitReader.inspect
  meaning e := ExecutableRegularExpressionError (application e) ()
  decideMeaning _ := isFalse (fixed_data_pattern (fun _ h => h) (fun _ _ _ h => h))

end CWE.ExecutableRegex.Python
