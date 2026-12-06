import Vulnology.Theories.Material
import Vulnology.CWE.ServerInclude
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.TextOccurrence

namespace CWE.ServerInclude.Note

structure Trial where
  note : String
  page : String
  generated : String
  status : Nat
  contentType : String
  served : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  parameters : List String
  entrySite : Nat
  bodySite : Nat
  server : String
  serverRevision : String
  includeRevision : String
  modules : List String
  types : String
  configuration : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  serverRevision : String
  includeRevision : String
  configuration : String
  note : String
  upstream : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongServer | wrongScope | wrongSite | wrongTrials | unknownTrial | unknownOrigin
  deriving DecidableEq

def notes : List String :=
  ["Cedar","Cedar & Ash","<!--#echo var=\"DOCUMENT_NAME\" -->","<!--#include virtual=\"/note-0.shtml\" -->"]

def pages : List String := ["note-0.shtml","note-1.shtml","note-2.shtml","note-3.shtml"]

def escape (note : String) : String :=
  String.join (note.toList.map fun c => match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | c => c.toString)

def directiveStart : List Char := "<!--#".toList

def pageText (body footer : String) : String :=
  "<!doctype html><title>Note</title><p>" ++ body ++ "</p><footer>" ++ footer ++ "</footer>\n"

def Trial.parsed (t : Trial) (name : String) : Bool :=
  t.page == name && t.status == 200 && t.contentType == "text/html" &&
    t.generated == pageText (escape t.note) "<!--#echo var=\"DOCUMENT_NAME\" -->" && t.served == pageText (escape t.note) name

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  external : Bool
  body : String

def Evidence.sample (e : Evidence) : Sample :=
  ⟨e.external,TextOccurrence.occurs directiveStart e.body.toList,true,true,true⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-note-ssi/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 || r.entry != "render_note" || r.parameters != ["note"] then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if r.server != "Apache/2.4.67 (Unix)" || r.serverRevision != a.serverRevision ||
      r.includeRevision != a.includeRevision || r.configuration != a.configuration || r.modules.length != 5 ||
      !(r.serverRevision :: r.includeRevision :: r.types :: r.configuration :: r.modules).all SourceDigest.isSha256 ||
      !r.modules.contains r.includeRevision then throw .wrongServer
  if a.scope != "server-parsed-note-page" then throw .wrongScope
  if !(reads source r.entrySite "render_note(note):" &&
      reads source r.bodySite
        "escaped = note.replace(\"&\", \"&amp;\").replace(\"<\", \"&lt;\").replace(\">\", \"&gt;\").replace('\"', \"&quot;\")")
    then throw .wrongSite
  if r.trials.map (·.note) != notes || r.trials.length != pages.length ||
      !(r.trials.zip pages).all (fun (t,name) => t.parsed name) then throw .wrongTrials
  let t ← match r.trials.find? (·.note == a.note) with
    | some t => pure t
    | none => throw .unknownTrial
  return ⟨← CheckedInput.require .unknownOrigin a.upstream,escape t.note⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning _ := inferInstance

end CWE.ServerInclude.Note
