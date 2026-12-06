import Vulnology.Theories.Material
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest

namespace PythonSource.FunctionReceipt

structure Header where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  parameters : List String
  entrySite : Nat
  bodySite : Nat
  deriving Lean.FromJson

/-- Match a complete fixed-layout function and every byte site recorded for its statements. -/
def Header.matchesStatements (r : Header) (source : String) (parameters : List String)
    (lines : List (Option Nat × String × String)) : Bool :=
  let header := "def " ++ r.entry ++ "(" ++ String.intercalate ", " parameters ++ "):\n"
  let (text, aligned) := lines.foldl (fun (acc : String × Bool) (site, indent, code) =>
    let start := acc.1 ++ indent
    (start ++ code ++ "\n", acc.2 && site.all (· == start.utf8ByteSize))) (header, true)
  r.parameters == parameters && aligned && text == source

structure Approval where
  scope : SourcePolicy.Scope
  reportRevision : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unknownInterpreter | differentSource | differentReport | differentCallable | invalidDeclaration
  deriving DecidableEq

def Header.check (r : Header) (format source sr rr : String) (a : Approval) : Except Error Unit := do
  if r.format != format then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .unknownInterpreter
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentCallable
  if !r.parameters.Nodup || !r.parameters.all (fun n => SourceByteSpan.identifier n 0 n) ||
      !SourceByteSpan.identifier source r.entrySite r.entry || !codeBetween source 0 r.entrySite "def" ||
      !codeBetween source r.entrySite r.bodySite (r.entry ++ "(" ++ String.intercalate "," r.parameters ++ "):")
    then throw .invalidDeclaration

end PythonSource.FunctionReceipt
