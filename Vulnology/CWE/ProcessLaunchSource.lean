import Vulnology.Theories.Material
import Vulnology.CWE.ProcessLaunch
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.ProcessLaunch.Go

structure Trial where
  environment : String
  search : String
  lookup : String
  path : String
  output : String
  error : String
  deriving Lean.FromJson

structure Sites where
  systemName : Nat
  Command : Nat
  Output : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  go_sha256 : String
  goVersion : String
  trials : List Trial
  sites : Sites
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  runtimeRevision : String
  environment : String
  controlled : Option Bool
  trusted : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongRuntime | wrongScope | wrongSite | wrongTrials
  | unknownEnvironment | unknownControl | unknownTrust
  deriving DecidableEq

def searches : List (String × String × String) :=
  [("inherited","/usr/bin:/bin","/usr/bin/uname"),("decoy-first","decoy:/usr/bin:/bin","decoy/uname"),
   ("decoy-only","decoy","decoy/uname")]

def Trial.observed (t : Trial) : Bool :=
  searches.contains (t.environment,t.search,t.lookup) && t.error.isEmpty && !t.output.isEmpty && t.output != "decoy"

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  controlled : Bool
  ordinary : String
  selected : Trial
  trusted : List String

def Evidence.sample (e : Evidence) : Sample :=
  ⟨e.controlled,e.selected.path != e.ordinary,e.selected.error.isEmpty,!e.trusted.contains e.selected.path⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-go-process-launch/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision || r.entry != "systemName" || r.bindings != [] then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.go_sha256 || r.go_sha256 != a.runtimeRevision || r.goVersion.isEmpty then
    throw .wrongRuntime
  if a.scope != "operator-supplied-search-path" then throw .wrongScope
  let s := r.sites
  if !(reads source s.systemName "systemName() (string, string, error)" &&
      reads source s.Command "Command(\"/usr/bin/uname\", \"-s\")" && reads source s.Output "Output()" &&
      s.systemName < s.Command && s.Command < s.Output) then throw .wrongSite
  if r.trials.map (·.environment) != searches.map (·.1) || !r.trials.all Trial.observed then throw .wrongTrials
  let [ordinary,_,_] := r.trials | throw .wrongTrials
  let t ← match r.trials.find? (·.environment == a.environment) with
    | some t => pure t
    | none => throw .unknownEnvironment
  return ⟨← CheckedInput.require .unknownControl a.controlled,ordinary.path,t,
    ← CheckedInput.require .unknownTrust a.trusted⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.ProcessLaunch.Go
