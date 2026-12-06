import Vulnology.Theories.Material
import Vulnology.CWE.HtmlAttributeCaption
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.HTMLAttribute.Catalog

structure Node where
  depth : Nat
  kind : String
  «namespace» : String
  data : String
  deriving Lean.FromJson, DecidableEq

structure URI where
  scheme : String
  host : String
  path : String
  rawQuery : String
  label : String
  view : String
  deriving Lean.FromJson, DecidableEq

structure Slot where
  owner : Nat
  «namespace» : String
  name : String
  value : String
  uri : Option URI
  deriving Lean.FromJson, DecidableEq

structure Trial where
  label : String
  body : String
  nodes : List Node
  slots : List Slot
  deriving Lean.FromJson

structure Sites where
  renderCatalog : Nat
  Encode : Nat
  String : Nat
  Execute : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  sites : Sites
  parserRevision : String
  goVersion : String
  go_sha256 : String
  trials : List Trial
  deriving Lean.FromJson

structure Delivery where
  body : String
  label : String
  author : Option String
  reader : Option String
  purpose : Option String
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  parserRevision : String
  goVersion : String
  go_sha256 : String
  label : String
  owner : Nat
  name : String
  delivery : Option Delivery
  deriving Lean.FromJson

inductive Error where
  | source | report | toolchain | site | inventory | body | tree | attributes | uri | unknownLabel
  | unknownSlot | publication | differentPublication | unknownAuthor | unknownReader | emptyPrincipal | purpose
  deriving DecidableEq

private def labels := [("Cedar","Cedar"),("Blue / White","Blue+%2F+White"),
  ("Volume 20%","Volume+20%25"),("Cedar & Ash","Cedar+%26+Ash")]

private def tree (label : String) : List Node :=
  let n := fun depth kind value => Node.mk depth kind "" value
  [n 0 "DocumentNode" "",n 1 "DoctypeNode" "html",n 1 "ElementNode" "html",n 2 "ElementNode" "head",
   n 3 "ElementNode" "title",n 4 "TextNode" "Catalog",n 2 "ElementNode" "body",n 3 "ElementNode" "img",
   n 3 "ElementNode" "a",n 4 "TextNode" label]

private def query (encoded : String) := "label=" ++ encoded ++ "&view=catalog"
private def url (path encoded : String) := "https://catalog.invalid" ++ path ++ "?" ++ query encoded

/-- Two HTML entities occur in the closed vocabulary. List recursion keeps the
same comparison reducible in the kernel used to check the exported proof. -/
private def escape (s : String) := String.mk (s.toList.flatMap fun c =>
  if c = '&' then "&amp;".toList else if c = '+' then "&#43;".toList else [c])

private def expectedBody (label encoded : String) : String :=
  let wire := fun path => "https://catalog.invalid" ++ path ++ "?label=" ++ escape encoded ++ "&amp;view=catalog"
  let text := escape label
  "<!doctype html><html><head><title>Catalog</title></head><body><img src=\"" ++ wire "/covers" ++
    "\" alt=\"" ++ text ++ "\"><a href=\"" ++ wire "/details" ++ "\">" ++ text ++ "</a></body></html>"

private def checkURI (s : Slot) (label encoded path : String) : Except Error Unit := do
  if s.value != url path encoded || s.uri != some ⟨"https","catalog.invalid",path,query encoded,label,"catalog"⟩ then throw .uri

private def check (t : Trial) (label encoded : String) : Except Error Unit := do
  if t.label != label then throw .inventory
  if t.body != expectedBody label encoded then throw .body
  if t.nodes != tree label then throw .tree
  let [image,alt,link] := t.slots | throw .attributes
  let key := fun (s : Slot) => (s.owner,s.«namespace»,s.name)
  if [key image,key alt,key link] != [(7,"","src"),(7,"","alt"),(8,"","href")] ||
      alt.value != label || alt.uri.isSome then throw .attributes
  checkURI image label encoded "/covers"
  checkURI link label encoded "/details"

private def principal (missing : Error) (value : Option String) : Except Error String := do
  let n ← CheckedInput.require missing value
  if n.toList.all Char.isWhitespace then throw .emptyPrincipal
  return n

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-go-edition-links/1" || sr != "40491c8bc7347857788662e3692d80f3801747299e35f3787e3a48052941913f" ||
      r.sourceRevision != sr || a.scope.revision != sr || a.scope.language != "go" || r.entry != "renderCatalog" ||
      a.scope.callable != r.entry || r.bindings != ["label"] then throw .source
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
  if r.parserRevision != "0b9fb21039c9c59cf0ffc5f63f1042b948100e3c3f8733e887335f6d67f674fe" ||
      r.goVersion.isEmpty || !SourceDigest.isSha256 r.go_sha256 ||
      (r.parserRevision,r.goVersion,r.go_sha256) != (a.parserRevision,a.goVersion,a.go_sha256) then throw .toolchain
  if ![(r.sites.renderCatalog,r.entry),(r.sites.Encode,"Encode"),(r.sites.String,"String"),(r.sites.Execute,"Execute")].all
      (fun (pos,name) => SourceByteSpan.identifier source pos name) then throw .site
  if r.trials.length != labels.length then throw .inventory
  for (t,label,encoded) in r.trials.zip labels do check t label encoded
  let t ← CheckedInput.require .unknownLabel (r.trials.find? (fun t => t.label == a.label))
  let slot ← CheckedInput.require .unknownSlot (t.slots.find? (fun s => s.owner == a.owner && s.name == a.name))
  let node ← CheckedInput.require .unknownSlot t.nodes[slot.owner]?
  let d ← CheckedInput.require .publication a.delivery
  if (d.label,d.body) != (t.label,t.body) then throw .differentPublication
  let author ← principal .unknownAuthor d.author
  let reader ← principal .unknownReader d.reader
  if d.purpose != some "public catalog label" then throw .purpose
  let use : Use := if slot.uri.isSome then .uri else .literal
  let origin := slot.uri.map fun u => if u.rawQuery = query t.label then URIOrigin.literal else .query
  return ⟨⟨t.body,d.body,author,reader,.text⟩,t.body,some ⟨"html",node.data,slot.«namespace»,slot.name,use⟩,false,origin,false⟩

def rule (b : Boundary) : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := Failure a.model b ()
  decideMeaning _ := inferInstance

def imageRule := rule .image
def attributeRule := rule .anyAttribute
def schemeRule := rule .encodedScheme

/-- Source evidence records the actual owner and component even when active
content is absent. A literal non-URI attribute has no URI provenance. -/
def Observed (b : Boundary) (a : Assessment) : Prop := match b with
  | .image => a.slot = some imageURI
  | .anyAttribute => ∃ s ∈ a.slot, s.scripting
  | .encodedScheme => a.uri = some .query

def observed (b : Boundary) : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning := Observed b
  decideMeaning a := by cases b <;> unfold Observed <;> infer_instance

def imageOwner := observed .image
def scriptingSlot := observed .anyAttribute
def encodedQuery := observed .encodedScheme

end CWE.HTMLAttribute.Catalog
