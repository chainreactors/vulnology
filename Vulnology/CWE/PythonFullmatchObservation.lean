import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.PythonFullmatch

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  re_sha256 : String
  entry : String
  pattern : String
  site : Nat
  input : String
  matched : Bool
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  entry : String
  input : String
  intended : List String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingEngine | missingApproval | differentSource | differentReplay
  | wrongEntry | wrongInput | wrongSite
  deriving DecidableEq

structure Evidence where
  pattern : String
  input : String
  matched : Bool
  intended : List String

def inspect (r : Report) (source sourceRevision reportRevision : String) (approval : Option Approval) :
    Except Error Evidence := do
  if r.format != "witness-python-fullmatch/1" then throw .wrongFormat
  if r.python.isEmpty || r.python_sha256.isEmpty || r.re_sha256.isEmpty then throw .missingEngine
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sourceRevision || a.sourceRevision != sourceRevision then throw .differentSource
  if a.reportRevision != reportRevision then throw .differentReplay
  if r.entry.isEmpty || a.entry != r.entry then throw .wrongEntry
  if a.input != r.input then throw .wrongInput
  if !SourceByteSpan.identifier source r.site "fullmatch" then throw .wrongSite
  return ⟨r.pattern, r.input, r.matched, a.intended⟩

end CWE.PythonFullmatch
