import Vulnology.CWE.PythonFullmatchObservation
import Vulnology.Theories.SourceDigest

namespace CWE.PythonFullmatch.UnitReader

inductive Failure where
  | replay (reason : PythonFullmatch.Error) | source | engine | result
  deriving DecidableEq

def inspect (r : Report) (src sr rr : String) (a : Option Approval) : Except Failure Evidence := do
  let e ← (PythonFullmatch.inspect r src sr rr a).mapError Failure.replay
  if !SourceDigest.isSha256 r.python_sha256 || !SourceDigest.isSha256 r.re_sha256 then throw .engine
  let before := "import re\n\n\ndef matches_unit(value):\n    return re."
  if src != before ++ "fullmatch(\"mm|cm\", value) is not None\n" || r.site != before.utf8ByteSize ||
      r.entry != "matches_unit" || r.pattern != "mm|cm" then throw .source
  if r.matched != (["mm","cm"] : List String).contains r.input then throw .result
  return e

end CWE.PythonFullmatch.UnitReader
