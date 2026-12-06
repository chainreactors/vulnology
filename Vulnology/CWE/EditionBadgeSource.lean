import Vulnology.Theories.Material
import Vulnology.CWE.BadgePublication
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.HTMLSpelling.Badge

structure Node where
  depth : Nat
  kind : String
  data : String
  «namespace» : String
  attributes : Nat
  deriving Lean.FromJson, DecidableEq

structure Trial where
  key : List Nat
  status : String
  body : String
  nodes : List Node
  deriving Lean.FromJson

structure Sites where
  renderBadge : Nat
  Valid : Nat
  ExecuteTemplate : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  sites : Sites
  bindings : List String
  trials : List Trial
  goVersion : String
  go_sha256 : String
  parserRevision : String
  deriving Lean.FromJson

structure Delivery where
  body : String
  reader : Option String
  deriving Lean.FromJson

structure UsePolicy where
  key : List Nat
  author : Option String
  fixedFormatting : Option Bool
  delivery : Option Delivery
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  goVersion : String
  go_sha256 : String
  parserRevision : String
  key : List Nat
  policy : Option UsePolicy
  deriving Lean.FromJson

inductive Error where
  | source | report | toolchain | site | inventory | disposition | partialPage | body | tree | alias
  | unknownKey | unknownPolicy | differentKey | purpose | unknownAuthor | unknownDelivery | strayDelivery
  | wrongPage | unknownReader | emptyPrincipal
  deriving DecidableEq

private def key (s : String) := s.toList.map Char.toNat
private def mark := key "mark"
private def aliasKey := key "highlight"
private def invalid (middle : List Nat) := key "ma" ++ middle ++ key "rk"

private def catalog : List (List Nat × String × Option String) :=
  [(mark,"rendered",some "mark"),(aliasKey,"rendered",some "mark"),(key "em","rendered",some "em"),
   (key "maark","unknown identifier",none),(invalid [63],"invalid identifier character",none),
   (invalid [255],"invalid identifier encoding",none),(key "?mark","invalid identifier character",none),
   (key "mark?","invalid identifier character",none),(key "note","unknown identifier",none)]

private def tree (element : String) : List Node :=
  let n := fun depth kind value => Node.mk depth kind value "" 0
  [n 0 "DocumentNode" "",n 1 "DoctypeNode" "html",n 1 "ElementNode" "html",n 2 "ElementNode" "head",
   n 3 "ElementNode" "title",n 4 "TextNode" "Edition",n 2 "ElementNode" "body",n 3 "ElementNode" "p",
   n 4 "ElementNode" element,n 5 "TextNode" "Card"]

private def check (t : Trial) (raw : List Nat) (status : String) (tag : Option String) : Except Error Unit := do
  if t.key != raw then throw .inventory
  if t.status != status then throw .disposition
  match tag with
  | none => if t.body != "" || !t.nodes.isEmpty then throw .partialPage
  | some element =>
    if t.body != "<!doctype html><title>Edition</title><p><" ++ element ++ ">Card</" ++ element ++ "></p>" then throw .body
    if t.nodes != tree element then throw .tree

private def role (t : Trial) : Option Nat := do
  let n ← t.nodes[8]?
  match n.data with | "mark" => some 1 | "em" => some 2 | _ => none

private def detail (t conventional : Trial) : Detail :=
  if t.key == key "maark" then .pair (key "m") 97 (key "rk")
  else if t.key == invalid [63] then .internal .otherIdentifier (key "ma") [63] (key "rk") true
  else if t.key == invalid [255] then .internal .otherIdentifier (key "ma") [255] (key "rk") true
  else if t.key == key "?mark" then .internal .otherIdentifier [] [63] mark true
  else if t.key == key "mark?" then .internal .otherIdentifier mark [63] [] true
  else if t.key == aliasKey then .alternative conventional.key (role conventional) (role t)
  else .ordinary

private def principal (failure : Error) (input : Option String) : Except Error String := do
  let value ← CheckedInput.require failure input
  if value.toList.all Char.isWhitespace then throw .emptyPrincipal
  return value

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Outcome := do
  if r.format != "witness-go-edition-badge/1" || sr != "7895ba1d65d63497fe9f0fa28d1c62cb20362f6e968047d8d5a6dec70b6a02d4" ||
      r.sourceRevision != sr || a.scope.revision != sr || a.scope.language != "go" || r.entry != "renderBadge" ||
      a.scope.callable != r.entry || r.bindings != ["key"] then throw .source
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
  if r.goVersion.isEmpty || !SourceDigest.isSha256 r.go_sha256 || r.parserRevision != "0b9fb21039c9c59cf0ffc5f63f1042b948100e3c3f8733e887335f6d67f674fe" ||
      (r.goVersion,r.go_sha256,r.parserRevision) != (a.goVersion,a.go_sha256,a.parserRevision) then throw .toolchain
  if ![(r.sites.renderBadge,r.entry),(r.sites.Valid,"Valid"),(r.sites.ExecuteTemplate,"ExecuteTemplate")].all
      (fun (pos,name) => SourceByteSpan.identifier source pos name) then throw .site
  if r.trials.length != catalog.length then throw .inventory
  for (t,raw,status,tag) in r.trials.zip catalog do check t raw status tag
  let normal ← CheckedInput.require .inventory r.trials[0]?
  let aliasTrial ← CheckedInput.require .inventory r.trials[1]?
  if aliasTrial.nodes != normal.nodes || aliasTrial.body != normal.body then throw .alias
  let t ← CheckedInput.require .unknownKey (r.trials.find? (fun t => t.key == a.key))
  let p ← CheckedInput.require .unknownPolicy a.policy
  if p.key != t.key then throw .differentKey
  if p.fixedFormatting != some true then throw .purpose
  let author ← principal .unknownAuthor p.author
  let token := Token.mk t.key (detail t normal)
  if t.status == "rendered" then
    let d ← CheckedInput.require .unknownDelivery p.delivery
    if d.body != t.body then throw .wrongPage
    let reader ← principal .unknownReader d.reader
    return .published ⟨t.body,author,reader,token⟩
  if p.delivery.isSome then throw .strayDelivery
  return .refused token

def rule (b : Mechanism) : SourceInspection.Rule Report Review Error Outcome where
  inspect := inspect
  meaning out := out.violation b
  decideMeaning _ := inferInstance

def doubledRule := rule .doubled
def identifierRule := rule .internalInvalid
def alternateRule := rule .alternate

def Observed (b : Mechanism) (out : Outcome) :=
  out.token.matches b = true ∧ out.publishedPage = (b == .alternate)

def observed (b : Mechanism) : SourceInspection.Rule Report Review Error Outcome where
  inspect := inspect
  meaning := Observed b
  decideMeaning out := inferInstanceAs (Decidable (out.token.matches b = true ∧ out.publishedPage = (b == .alternate)))

def doubledToken := observed .doubled
def identifierToken := observed .internalInvalid
def alternateToken := observed .alternate

end CWE.HTMLSpelling.Badge
