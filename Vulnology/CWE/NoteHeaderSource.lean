import Vulnology.Theories.Material
import Vulnology.CWE.HeaderScripting
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.HeaderScripting.Note

structure Trial where
  note : String
  request : String
  status : Nat
  header : String
  raw : String
  deriving Lean.FromJson

structure Sites where
  serveNoteHeader : Nat
  Set : Nat
  PathEscape : Nat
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
  note : String
  upstream : Option Bool
  rawReader : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongRuntime | wrongScope | wrongSite | wrongTrials
  | unknownTrial | unknownOrigin | unknownReader
  deriving DecidableEq

def notes : List String :=
  ["Cedar","Cedar & Ash","<script>void 0</script>","\"quoted\" note","line\r\nX-Other: 1"]

private def hex (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def decode : List Char → Option (List Char)
  | [] => some []
  | '%' :: high :: low :: rest => do
    let h ← hex high
    let l ← hex low
    return Char.ofNat (16 * h + l) :: (← decode rest)
  | '%' :: _ => none
  | c :: rest => (c :: ·) <$> decode rest

def segment (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || "-_.~$&+:=@%".toList.contains c

def scripting (value : String) : Bool := value.toList.any fun c => c == '<' || c == '>'

def Trial.encoded (t : Trial) : Bool :=
  t.status == 204 && t.header.toList.all segment && decode t.header.toList == some t.note.toList &&
    t.raw == "X-Note: " ++ t.header ++ "\r\n"

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  external : Bool
  value : String
  rawReader : Bool

def Evidence.sample (e : Evidence) : Sample := ⟨e.external,true,scripting e.value,e.rawReader⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-go-note-header/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision || r.entry != "serveNoteHeader" || r.bindings != ["note"] then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.go_sha256 || r.go_sha256 != a.runtimeRevision || r.goVersion.isEmpty then
    throw .wrongRuntime
  if a.scope != "public-note-header" then throw .wrongScope
  let s := r.sites
  if !(reads source s.serveNoteHeader "serveNoteHeader(w http.ResponseWriter, r *http.Request)" &&
      reads source s.Set "Set(\"X-Note\", url.PathEscape(note))" &&
      s.PathEscape == s.Set + "Set(\"X-Note\", url.".utf8ByteSize && s.serveNoteHeader < s.Set) then
    throw .wrongSite
  if r.trials.map (·.note) != notes || !r.trials.all Trial.encoded then throw .wrongTrials
  let t ← match r.trials.find? (·.note == a.note) with
    | some t => pure t
    | none => throw .unknownTrial
  return ⟨← CheckedInput.require .unknownOrigin a.upstream,t.header,← CheckedInput.require .unknownReader a.rawReader⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := Violation e.sample.model ()
  decideMeaning _ := inferInstance

end CWE.HeaderScripting.Note
