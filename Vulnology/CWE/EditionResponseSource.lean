import Vulnology.Theories.Material
import Vulnology.CWE.HtmlPageCaption
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.HTMLPage.Response

structure Node where
  depth : Nat
  kind : String
  value : String
  «namespace» : String
  attributes : Nat
  deriving Lean.FromJson, DecidableEq

structure Trial where
  label : String
  revision : String
  request : String
  status : Nat
  contentType : String
  body : String
  nodes : List Node
  deriving Lean.FromJson

structure Sites where
  serveEdition : Nat
  ParseUint : Nat
  WriteHeader : Nat
  Execute : Nat
  deriving Lean.FromJson

structure Tools where
  goVersion : String
  go_sha256 : String
  parserRevision : String
  deriving Lean.FromJson, DecidableEq

structure Report extends Tools where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Delivery where
  request : String
  input : String
  author : Option String
  reader : Option String
  literalRequired : Option Bool
  deriving Lean.FromJson

structure Review extends Tools where
  scope : SourcePolicy.Scope
  reportRevision : String
  request : String
  delivery : Option Delivery
  deriving Lean.FromJson

inductive Error where
  | source | report | toolchain | site | inventory | request | response | serialization | tree
  | unknownRequest | unknownDelivery | differentDelivery | unknownAuthor | unknownReader | emptyPrincipal | policy
  deriving DecidableEq

private def labels := [("Cedar","Cedar","Cedar"),("Cedar & Ash","Cedar+%26+Ash","Cedar &amp; Ash"),
  ("Book <leaf>","Book+%3Cleaf%3E","Book &lt;leaf&gt;"),("Ink \"Blue\"","Ink+%22Blue%22","Ink &#34;Blue&#34;")]

private def expectedTree (title label : String) : List Node :=
  let node := fun depth kind value => Node.mk depth kind value "" 0
  [node 0 "DocumentNode" "",node 1 "DoctypeNode" "html",node 1 "ElementNode" "html",
   node 2 "ElementNode" "head",node 3 "ElementNode" "title",node 4 "TextNode" title,
   node 2 "ElementNode" "body",node 3 "ElementNode" "p",node 4 "TextNode" label]

private def readTrial (t : Trial) (revision : String) (status : Nat) (title : String)
    (label query escaped : String) : Except Error Unit := do
  if t.revision != revision || t.label != label then throw .inventory
  if t.request != "/edition?label=" ++ query ++ "&revision=" ++ revision then throw .request
  if t.status != status || t.contentType != "text/html; charset=utf-8" then throw .response
  let wire := "<!doctype html><html><head><title>" ++ title ++ "</title></head><body><p>" ++ escaped ++ "</p></body></html>"
  if t.body != wire then throw .serialization
  if t.nodes != expectedTree title label then throw .tree

private def principal (missing : Error) (e : Option String) : Except Error String := do
  let n ← CheckedInput.require missing e
  if n.toList.all Char.isWhitespace then throw .emptyPrincipal
  return n

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-go-edition-response/1" || sr != "11b13b29ec1a54ca5f8ada1cc2292604fdc5a7f3fe2c1f360ba766f137c18e33" ||
      r.sourceRevision != sr || r.entry != "serveEdition" || r.bindings != ["revision","label"] ||
      a.scope.language != "go" || a.scope.callable != r.entry || a.scope.revision != sr then throw .source
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
  if r.toTools != a.toTools || r.goVersion.isEmpty || !SourceDigest.isSha256 r.go_sha256 ||
      r.parserRevision != "0b9fb21039c9c59cf0ffc5f63f1042b948100e3c3f8733e887335f6d67f674fe" then throw .toolchain
  if ![(r.sites.serveEdition,r.entry),(r.sites.ParseUint,"ParseUint"),(r.sites.WriteHeader,"WriteHeader"),
      (r.sites.Execute,"Execute")].all (fun (pos,name) => SourceByteSpan.identifier source pos name) then throw .site
  let runs := [("7",200,"Edition"),("blue",422,"Edition unavailable")].flatMap
    (fun (rev,status,title) => labels.map (fun (label,q,h) => (rev,status,title,label,q,h)))
  if r.trials.length != runs.length then throw .inventory
  for (trial,rev,status,title,label,q,h) in r.trials.zip runs do
    readTrial trial rev status title label q h
  let t ← CheckedInput.require .unknownRequest (r.trials.find? (fun v => v.request == a.request))
  let d ← CheckedInput.require .unknownDelivery a.delivery
  if (d.request,d.input) != (t.request,t.label) then throw .differentDelivery
  let author ← principal .unknownAuthor d.author
  let reader ← principal .unknownReader d.reader
  if d.literalRequired != some true then throw .policy
  return ⟨⟨t.request,d.request,author,reader,.text⟩,none,if t.status == 422 then some t.request else none⟩

def rule (b : Boundary) : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := Failure a.model b ()
  decideMeaning _ := inferInstance

def tagRule := rule .tagSyntax
def errorRule := rule .errorMessage

def Preserved (b : Boundary) (a : Assessment) : Prop :=
  a.caption.role = .text ∧ match b with
    | .tagSyntax => a.tagPage = none
    | .errorMessage => a.errorPage = some a.caption.generated

def observed (b : Boundary) : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning := Preserved b
  decideMeaning a := by cases b <;> unfold Preserved <;> infer_instance

def literalText := observed .tagSyntax
def errorText := observed .errorMessage

end CWE.HTMLPage.Response
