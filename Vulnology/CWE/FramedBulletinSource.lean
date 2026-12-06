import Vulnology.Theories.Material
import Vulnology.CWE.RenderedLayer
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest

namespace CWE.FramedBulletin
open LayerRestriction

structure Trial where
  ancestors : List String
  requested : List String
  documents : List String
  markers : List String
  failed : List String
  diagnostics : List String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  browser : String
  control : String
  policy : Option String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  browser : String
  owners : List (String × String)
  permitted : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentBrowser | wrongScope | unsupportedHeader
  | differentResponse | incompleteTrials | differentRequests | differentDocuments | differentMarker
  | differentDenial | differentEnforcement | unknownOwner | repeatedOwner | invalidOwnership | missingPolicy
  | invalidPolicy
  deriving DecidableEq

private structure Page where
  url : String
  domain : String

private def bulletin : Page := ⟨"https://preview.invalid/bulletin","preview.invalid"⟩
private def home : Page := ⟨"https://preview.invalid/boards/home","preview.invalid"⟩
private def sibling : Page := ⟨"https://preview.invalid/gallery/home","preview.invalid"⟩
private def partner : Page := ⟨"https://partner.invalid/boards/home","partner.invalid"⟩
private def guest : Page := ⟨"https://archive.invalid/boards/home","archive.invalid"⟩
private def paths : List (List Page) := [[],[home],[sibling],[partner],[guest],[guest,partner]]

private def response (policy : Option String) :=
  "HTTP/1.1 200 OK\nContent-Type: text/html; charset=utf-8\n" ++
    policy.elim "" (fun h => "Content-Security-Policy: " ++ h ++ "\n") ++
    "\n<!doctype html>\n<meta charset=\"utf-8\">\n<p id=\"bulletin\">Public bulletin</p>\n"

/-- Each accepted header applies to the whole ancestor chain. A missing header
is a measured property of the complete HTTP response. -/
private def header (policy : Option String) : Except Error (Page → Bool) := do
  match policy with
  | none => return fun _ => true
  | some "frame-ancestors 'none'" => return fun _ => false
  | some "frame-ancestors 'self'" => return fun p => p.domain == bulletin.domain
  | some "frame-ancestors https://partner.invalid" => return fun p => p.domain == partner.domain
  | some "frame-ancestors 'self' https://partner.invalid" =>
    return fun p => p.domain == bulletin.domain || p.domain == partner.domain
  | _ => throw .unsupportedHeader

private def readTrial (t : Trial) (path : List Page) (policy : Option String) (allows : Page → Bool) :
    Except Error Bool := do
  let parents := path.map Page.url
  let urls := parents ++ [bulletin.url]
  if t.ancestors != parents then throw .incompleteTrials
  if t.requested != urls then throw .differentRequests
  let rendered ← if t.documents == urls then do
      if t.markers != ["Public bulletin"] then throw .differentMarker
      if !t.failed.isEmpty || !t.diagnostics.isEmpty then throw .differentDenial
      pure true
    else do
      if parents.isEmpty || (t.documents != parents ++ [""] &&
          t.documents != parents ++ ["chrome-error://chromewebdata/"]) then throw .differentDocuments
      let some directive := policy | throw .differentDenial
      let message := "Framing 'https://preview.invalid/' violates the following Content Security Policy directive: \"" ++
          directive ++ "\". The request has been blocked."
      if t.failed != ["net::ERR_BLOCKED_BY_RESPONSE"] || t.diagnostics != [message] then throw .differentDenial
      if !t.markers.isEmpty then throw .differentMarker
      pure false
  if rendered != path.all allows then throw .differentEnforcement
  return rendered

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error (List Observation) := do
  if r.format != "witness-framed-bulletin/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if r.browser.isEmpty || r.browser != a.browser then throw .differentBrowser
  if a.scope.language != "http" || r.control != "bulletin" || a.scope.callable != r.control then throw .wrongScope
  let allows ← header r.policy
  if source != response r.policy then throw .differentResponse
  if r.trials.length != paths.length then throw .incompleteTrials
  let pages := [home,sibling,partner,guest]
  let keys := (bulletin :: pages).map Page.url
  if !(a.owners.map Prod.fst).Nodup then throw .repeatedOwner
  if a.owners.any (fun (k,name) => !keys.contains k || name.isEmpty) then throw .invalidOwnership
  let owned (p : Page) : Except Error (LayerOwner String String) := do
    let name ← CheckedInput.lookupUnique .unknownOwner .repeatedOwner p.url a.owners
    return ⟨name,p.domain⟩
  let product ← owned bulletin
  let policy ← CheckedInput.require .missingPolicy a.permitted
  if !policy.Nodup || !policy.all ((pages.map Page.url).contains ·) then throw .invalidPolicy
  let mut observed := []
  for (path,t) in paths.zip r.trials do
    let shown ← readTrial t path r.policy allows
    for parent in path do
      let owner ← owned parent
      observed := (⟨.frame,product,owner,shown,policy.contains parent.url⟩ : Observation) :: observed
  return observed.reverse

def meaning (observed : List Observation) : Prop := ∃ item ∈ observed, item.violation

def rule : SourceInspection.Rule Report Review Error (List Observation) where
  inspect := inspect
  meaning := meaning
  decideMeaning e := inferInstanceAs (Decidable (∃ item ∈ e, item.violation))

end CWE.FramedBulletin
