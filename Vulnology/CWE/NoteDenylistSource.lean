import Vulnology.Theories.Material
import Vulnology.CWE.DenylistXss
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.TextOccurrence

namespace CWE.DenylistXSS.Note

structure Node where
  depth : Nat
  kind : String
  value : String
  «namespace» : String
  attributes : Nat
  deriving Lean.FromJson, DecidableEq

structure Trial where
  note : String
  request : String
  status : Nat
  contentType : String
  body : String
  nodes : List Node
  deriving Lean.FromJson

structure Sites where
  serveNote : Nat
  Contains : Nat
  «Error» : Nat
  Execute : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  go_sha256 : String
  parserRevision : String
  goVersion : String
  trials : List Trial
  sites : Sites
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  runtimeRevision : String
  entries : List String
  note : String
  author : Option String
  reader : Option String
  defends : Option Bool
  relies : Option Bool
  safe : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongRuntime | wrongParser | wrongScope | wrongSite | wrongTrials
  | unknownTrial | unknownAuthor | unknownReader | unknownDefense | unknownReliance | unknownSafety
  deriving DecidableEq

def parser : String := "0b9fb21039c9c59cf0ffc5f63f1042b948100e3c3f8733e887335f6d67f674fe"

def notes : List String :=
  ["Cedar","Cedar & Ash","<script>void 0</script>","<SCRIPT>void 0</SCRIPT>","<img src=x onerror=void(0)>"]

private def lower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def listed (entries : List String) (note : String) : Bool :=
  entries.any fun entry => TextOccurrence.occurs (entry.toList.map lower) (note.toList.map lower)

private def node (depth : Nat) (kind value : String) : Node := ⟨depth,kind,value,"",0⟩

def acceptedNodes (note : String) : List Node :=
  [node 0 "DocumentNode" "",node 1 "DoctypeNode" "html",node 1 "ElementNode" "html",node 2 "ElementNode" "head",
   node 3 "ElementNode" "title",node 4 "TextNode" "Note",node 2 "ElementNode" "body",node 3 "ElementNode" "p",
   node 4 "TextNode" note]

def refusedNodes : List Node :=
  [node 0 "DocumentNode" "",node 1 "ElementNode" "html",node 2 "ElementNode" "head",node 2 "ElementNode" "body",
   node 3 "TextNode" "note refused\n"]

def Trial.consistent (entries : List String) (t : Trial) : Bool :=
  if listed entries t.note then
    t.status == 400 && t.contentType == "text/plain; charset=utf-8" && t.body == "note refused\n" &&
      t.nodes == refusedNodes
  else
    t.status == 200 && t.contentType == "text/html; charset=utf-8" && t.nodes == acceptedNodes t.note

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

structure Evidence where
  page : String
  author : String
  reader : String
  defends : Bool
  listed : Bool
  safe : Bool
  relies : Bool
  accepted : Bool

def Evidence.sample (e : Evidence) : Sample :=
  ⟨e.defends,true,e.listed,e.safe,e.relies,e.accepted,⟨e.page,e.page,e.author,e.reader,.text⟩⟩

theorem Evidence.escaped (e : Evidence) : ¬ e.sample.finding := fun h =>
  WebPageGeneration.Role.noConfusion ((WebPageGeneration.Caption.violation_iff _).1 ((Sample.finding_iff _).1 h).2.2.2).2.2

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-go-note-denylist/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision || r.entry != "serveNote" || r.bindings != ["note"] then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.go_sha256 || r.go_sha256 != a.runtimeRevision || r.goVersion.isEmpty then
    throw .wrongRuntime
  if r.parserRevision != parser then throw .wrongParser
  if a.scope != "public-note-page" then throw .wrongScope
  let s := r.sites
  if !(reads source s.serveNote "serveNote(w http.ResponseWriter, r *http.Request)" &&
      reads source s.Contains "Contains(lowered, marker)" &&
      reads source s.«Error» "Error(w, \"note refused\", http.StatusBadRequest)" &&
      reads source s.Execute "Execute(w, note)" &&
      s.serveNote < s.Contains && s.Contains < s.«Error» && s.«Error» < s.Execute) then throw .wrongSite
  if r.trials.map (·.note) != notes || !r.trials.all (Trial.consistent a.entries) then throw .wrongTrials
  let t ← match r.trials.find? (·.note == a.note) with
    | some t => pure t
    | none => throw .unknownTrial
  let author ← CheckedInput.require .unknownAuthor a.author
  let reader ← CheckedInput.require .unknownReader a.reader
  return ⟨t.request,author,reader,← CheckedInput.require .unknownDefense a.defends,listed a.entries t.note,
    ← CheckedInput.require .unknownSafety a.safe,← CheckedInput.require .unknownReliance a.relies,t.status == 200⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning e := isFalse e.escaped

end CWE.DenylistXSS.Note
