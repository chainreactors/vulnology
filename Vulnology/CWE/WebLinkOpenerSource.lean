import Vulnology.Theories.Material
import Vulnology.CWE.WebLinkOpenerPolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceTextFields

namespace CWE.WebLinkOpener.Directory

structure Link where
  id : String
  href : String
  origin : String
  target : Option String
  resolvedTarget : String
  rel : Option String
  tokens : List String

/-- Missing HTML attributes are recorded as explicit nulls. -/
instance : Lean.FromJson Link where
  fromJson? j := do
    let field := fun (k : String) => j.getObjVal? k
    return ⟨← Lean.fromJson? (← field "id"), ← Lean.fromJson? (← field "href"),
      ← Lean.fromJson? (← field "origin"), ← Lean.fromJson? (← field "target"),
      ← Lean.fromJson? (← field "resolvedTarget"), ← Lean.fromJson? (← field "rel"),
      ← Lean.fromJson? (← field "tokens")⟩

structure Report where
  format : String
  source_sha256 : String
  control : String
  browser : String
  links : List Link
  requests : Nat
  pages : Nat
  deriving Lean.FromJson

structure Use where
  id : String
  origin : String
  sourceWindow : String
  deriving BEq, Lean.FromJson

structure Trust where
  use : Use
  controlled : Option Bool
  trusted : Option Bool
  deriving Lean.FromJson

structure Opener where
  state : String
  window : Option String
  deriving Lean.FromJson

structure Property where
  window : String
  name : String
  critical : Option Bool
  writable : Option Bool
  deriving Lean.FromJson

structure Context where
  use : Use
  kind : String
  window : String
  opener : Option Opener
  property : Option Property
  deriving Lean.FromJson

structure Publication where
  revision : String
  origin : String
  window : String
  served : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  browser : String
  ordinaryActivation : Option Bool
  currentAnchorRules : Option Bool
  publication : Option Publication
  use : Use
  context : Option Context
  trust : Option Trust
  deriving Lean.FromJson

inductive Error where
  | source | report | browser | missingPublication | differentPublication | unpublished | inventory | link | markup | differentDOM | unknownLink | unknownActivation
  | unreviewedActivation | unknownClient | unreviewedClient | differentUse | missingTrust | unknownControl
  | unknownTrust | missingContext | differentContext | unobservedOpener | inconsistentOpener | strayProperty
  | unknownProperty | differentProperty | unknownCriticality | unknownPermission
  deriving DecidableEq

private def optionalAttr (name : String) : Option String → String
  | none => ""
  | some v => " " ++ name ++ "=\"" ++ v ++ "\""

private def line (a : Link) : String :=
  "<a id=\"" ++ a.id ++ "\" href=\"" ++ a.href ++ "\"" ++ optionalAttr "target" a.target ++
    optionalAttr "rel" a.rel ++ ">Edition</a>"

private def parseLink (a : Link) : Except Error Unit := do
  if a.id.isEmpty || a.id.length > 24 || !a.id.toList.all (fun c => 'a' ≤ c && c ≤ 'z') ||
      !(["https://studio.invalid","https://catalog.invalid"].contains a.origin) || a.href != a.origin ++ "/edition" then throw .link
  let dest := a.target.getD ""
  if a.target.isSome && !(foldedToken dest == "_blank" || dest == "_self" || dest == "editionView") then throw .link
  let raw := a.rel.getD ""
  if a.rel.isSome && (raw.isEmpty || raw.length > 48 || !raw.toList.all (fun c =>
      ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == ' ' || c == '\t')) then throw .link
  let tokens := ((SourceTextFields.split (fun c => c == ' ' || c == '\t') raw.toList).filterMap
    (fun cs => if cs.isEmpty then none else some (String.mk cs))).eraseDups
  if a.resolvedTarget != dest || a.tokens != tokens then throw .differentDOM

private def readOpener (d : Context) (detached : Bool) : Except Error (Option String) := do
  if detached && d.opener.isNone then return none
  let o ← CheckedInput.require .unobservedOpener d.opener
  match o.state, o.window with
  | "absent", none => return none
  | "bound", some w =>
    if detached || w.isEmpty || w == d.window || (d.kind == "new" && w != d.use.sourceWindow) then throw .inconsistentOpener
    return some w
  | _, _ => throw .inconsistentOpener

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-web-link-opener/1" || !SourceDigest.isSha256 sr || r.source_sha256 != sr ||
      a.scope.revision != sr || a.scope.language != "html" || a.scope.callable != "editions" || r.control != "editions" then throw .source
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
  if r.browser.isEmpty || r.browser != a.browser then throw .browser
  let ids := r.links.map Link.id
  if r.requests != 0 || r.pages != 1 || ids.isEmpty || ids.length > 16 || ids.eraseDups.length != ids.length then throw .inventory
  for l in r.links do parseLink l
  let full := ["<!doctype html>","<title>Public editions</title>","<nav id=\"editions\">"] ++ r.links.map line ++ ["</nav>",""]
  if source != String.intercalate "\n" full then throw .markup
  let u := a.use
  let l ← CheckedInput.require .unknownLink (r.links.find? fun l => l.id == u.id)
  if u.origin != l.origin || u.sourceWindow.isEmpty then throw .differentUse
  let published ← CheckedInput.require .missingPublication a.publication
  if published.revision != sr || published.origin != "https://catalog.invalid" || published.window != u.sourceWindow then throw .differentPublication
  let served ← CheckedInput.require .missingPublication published.served
  if !served then throw .unpublished
  let activation ← CheckedInput.require .unknownActivation a.ordinaryActivation
  if !activation then throw .unreviewedActivation
  let client ← CheckedInput.require .unknownClient a.currentAnchorRules
  if !client then throw .unreviewedClient
  let t ← CheckedInput.require .missingTrust a.trust
  if t.use != u then throw .differentUse
  let controlled ← CheckedInput.require .unknownControl t.controlled
  let trusted ← CheckedInput.require .unknownTrust t.trusted
  let d ← CheckedInput.require .missingContext a.context
  if d.use != u || d.window.isEmpty then throw .differentContext
  let target := foldedToken l.resolvedTarget
  let current := target == "" || target == "_self"
  let isolates := isolatesNew target l.tokens client
  if current then
    if d.kind != "current" || d.window != u.sourceWindow then throw .differentContext
  else if target == "_blank" || isolates then
    if d.kind != "new" || d.window == u.sourceWindow then throw .differentContext
  else if !(["new","reused"].contains d.kind) || (d.kind == "new" && d.window == u.sourceWindow) then throw .differentContext
  let opener ← readOpener d (d.kind == "new" && isolates)
  let base : Assessment := ⟨served,l.origin,l.origin != published.origin,some controlled,some trusted,u.sourceWindow,opener,false,none⟩
  if opener != some u.sourceWindow then
    if d.property.isSome then throw .strayProperty
    return base
  let p ← CheckedInput.require .unknownProperty d.property
  if p.window != u.sourceWindow || p.name.isEmpty then throw .differentProperty
  let critical ← CheckedInput.require .unknownCriticality p.critical
  let writable ← CheckedInput.require .unknownPermission p.writable
  return {base with critical := critical, writable := some writable}

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning e := WebLinkToUntrustedTargetWithOpenerAccess e.model ()
  decideMeaning _ := inferInstance

end CWE.WebLinkOpener.Directory
