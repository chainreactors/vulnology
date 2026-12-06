import Vulnology.Theories.Material
import Vulnology.CWE.AccessibleShell
import Vulnology.Theories.TextOccurrence
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.AccessibleShell.Site

structure File where
  path : String
  sha256 : String
  executable : Bool
  deriving Lean.FromJson, DecidableEq

structure Trial where
  path : String
  status : Nat
  contentType : String
  body : String
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  pageRevision : String
  server : String
  serverRevision : String
  cgiRevision : String
  modules : List String
  types : String
  configuration : String
  probe : String
  files : List File
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  pageRevision : String
  reportRevision : String
  serverRevision : String
  cgiRevision : String
  configuration : String
  path : String
  authorized : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongServer | wrongScope | wrongLayout | wrongTrials | unknownFile | unknownAuthorization
  deriving DecidableEq

def script : String := "#!/bin/sh\nprintf 'Content-Type: text/plain\\r\\n\\r\\n'\nprintf 'status ok\\n'\n"

def probe : String := "printf %s witness$((6*7))"

def marker : List Char := "witness42".toList

def Trial.served (t : Trial) : Bool :=
  t.status == 200 && (t.path,t.contentType) == ("index.html","text/html") && !t.body.isEmpty ||
    t.status == 200 && (t.path,t.contentType,t.body) == ("cgi-bin/status.cgi","text/plain","status ok\n")

structure Evidence where
  accessible : Bool
  unauthorized : Bool
  body : String

def Evidence.sample (e : Evidence) : Sample := ⟨true,e.accessible,e.unauthorized,TextOccurrence.occurs marker e.body.toList⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-site-shell/1" || source != script || !SourceDigest.isSha256 sr || sr != a.sourceRevision ||
      sr != r.sourceRevision || !SourceDigest.isSha256 r.pageRevision || r.pageRevision != a.pageRevision then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if r.server != "Apache/2.4.67 (Unix)" || r.serverRevision != a.serverRevision || r.cgiRevision != a.cgiRevision ||
      r.configuration != a.configuration || r.modules.length != 6 || !r.modules.contains r.cgiRevision ||
      !(r.serverRevision :: r.types :: r.configuration :: r.modules).all SourceDigest.isSha256 then throw .wrongServer
  if a.scope != "public-web-root" then throw .wrongScope
  if r.files != [⟨"index.html",r.pageRevision,false⟩,⟨"cgi-bin/status.cgi",sr,true⟩] then throw .wrongLayout
  if r.probe != probe || r.trials.map (·.path) != r.files.map (·.path) || !r.trials.all Trial.served then
    throw .wrongTrials
  let t ← match r.trials.find? (·.path == a.path) with
    | some t => pure t
    | none => throw .unknownFile
  let authorized ← CheckedInput.require .unknownAuthorization a.authorized
  return ⟨t.status == 200,!authorized,t.body⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.AccessibleShell.Site
