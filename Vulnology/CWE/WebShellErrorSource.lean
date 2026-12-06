import Vulnology.Theories.Material
import Vulnology.CWE.WebShellError
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.WebShellError.Replay

structure Trial where
  name : String
  shellExit : Nat
  stderr : String
  escaped : Bool
  status : String
  body : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  shellRevision : String
  operation : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  shellRevision : String
  trial : String
  audience : Option String
  scope : String
  sensitive : Option Bool
  independent : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongInterpreter | wrongShell | unobservedDeployment | invalidTrials
  | invalidDiagnostic | invalidOutcome | unknownTrial | unknownAudience | unobservedAudience
  deriving DecidableEq

private def approvedDiagnostic (s : String) : Bool :=
  s == "gallery-preview: GALLERY_PUBLIC_CAPTION: unbound variable\n" ||
  s == "gallery-preview: 1: GALLERY_PUBLIC_CAPTION: parameter not set\n"

def checkTrial (t : Trial) : Except Error Unit := do
  let failed := t.shellExit != 0
  if failed != !t.stderr.isEmpty || (failed && !approvedDiagnostic t.stderr) then throw .invalidDiagnostic
  let (shouldFail, escapes, body) ← match t.name with
    | "published" => pure (true,true,t.stderr)
    | "withheld" => pure (true,true,"Preview unavailable")
    | "handled" => pure (true,false,"Caption unavailable")
    | "ordinary" => pure (false,false,"Map")
    | _ => throw .invalidTrials
  if failed != shouldFail || t.escaped != escapes || t.body != body ||
      t.status != (if escapes then "HTTP/1.0 500 Internal Server Error" else "HTTP/1.0 200 OK") then throw .invalidOutcome

def resolve (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-python-shell-publication/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.python_sha256 || r.python_sha256 != a.interpreter then throw .wrongInterpreter
  if !SourceDigest.isSha256 r.shellRevision || r.shellRevision != a.shellRevision ||
      r.operation != "printf \"%s\" \"$GALLERY_PUBLIC_CAPTION\"" then throw .wrongShell
  if a.scope != "local-wsgi-invocation" then throw .unobservedDeployment
  if r.trials.map Trial.name != ["published","withheld","handled","ordinary"] then throw .invalidTrials
  for t in r.trials do checkTrial t
  let t ← CheckedInput.lookupUnique .unknownTrial .invalidTrials a.trial (r.trials.map fun x => (x.name,x))
  let audience ← CheckedInput.require .unknownAudience a.audience
  if audience != "local-response-reader" then throw .unobservedAudience
  let diagnostic := t.shellExit != 0
  let published := diagnostic && t.body == t.stderr
  return ⟨true,t.escaped,diagnostic,diagnostic,diagnostic,published,a.sensitive,a.independent⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := resolve
  meaning e := WebApplicationExceptionDisclosedByShellError e.model () ()
  decideMeaning e := decidable_of_iff _ e.checked.symm

end CWE.WebShellError.Replay
