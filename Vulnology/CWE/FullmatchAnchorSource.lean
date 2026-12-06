import Vulnology.CWE.RegexAnchors
import Vulnology.CWE.PythonUnitReader
import Vulnology.Theories.SourceInspectionRule

namespace CWE.RegexAnchors.Python

open PythonFullmatch

abbrev Failure := PythonFullmatch.UnitReader.Failure

namespace Failure
export PythonFullmatch.UnitReader.Failure (replay source engine result)
end Failure

def application (e : Evidence) : Application Unit String String :=
  let restriction : RegularExpressionRestriction Unit String String := {
    matching := RegularExpressionMatching.observed e.pattern e.input (some e.matched) (· ∈ e.intended)
    consume := fun _ b => some b
    restricted := fun _ b accepted => b = e.matched ∧ accepted = b
    allowed := fun _ word => word ∈ e.intended }
  wholeInput restriction (fun _ => True) (fun _ b => b = e.matched)

def rule : SourceInspection.Rule Report (Option Approval) Failure Evidence where
  inspect := PythonFullmatch.UnitReader.inspect
  meaning e := RegularExpressionWithoutAnchors (application e) ()
  decideMeaning _ := isFalse (bounded (fun _ _ => trivial))

end CWE.RegexAnchors.Python
