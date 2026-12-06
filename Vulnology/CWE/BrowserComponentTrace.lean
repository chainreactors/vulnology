import Vulnology.Theories.Material
import Vulnology.Theories.SourcePolicy

namespace CWE.BrowserComponent

def product := "https://preview.invalid"

/-- SHA-256 of the single JavaScript response implemented by replay format v1. -/
def markerRevision := "49c57be700d6811bbea1da74f60c90bd4c1682929a0207525a040338efb64138"

structure Element where
  id : String
  tag : String
  target : String
  deriving Lean.FromJson, DecidableEq

structure Request where
  url : String
  type : String
  deriving Lean.FromJson, DecidableEq

structure Execution where
  asset : String
  realm : String
  frame : String
  deriving Lean.FromJson, DecidableEq

structure Report where
  format : String
  source_sha256 : String
  browser : String
  control : String
  kind : String
  origin : String
  stem : String
  assetRevision : String
  element : Element
  documents : List String
  requests : List Request
  executions : List Execution
  deriving Lean.FromJson

structure Binding where
  scope : SourcePolicy.Scope
  reportRevision : String
  browser : String
  origin : String
  asset : String
  assetRevision : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentBrowser | differentScope
  | unknownKind | invalidDocument | wrongElement | wrongRequests | wrongDocuments | wrongExecution
  | differentAsset | differentCriterion | unknownDecision
  deriving DecidableEq

structure Observation where
  origin : String
  asset : String
  realm : Option String

private def name (s : String) := !s.isEmpty && s.length ≤ 24 && s.toList.all (fun c => 'a' ≤ c && c ≤ 'z')

private inductive Kind where | script | frame | preload
  deriving DecidableEq

private def Kind.spelling (k : Kind) (id target : String) (pin : Option String) : String × String := match k with
  | .script => ("script","<script id=\"" ++ id ++ "\" src=\"" ++ target ++ "\"" ++
      (pin.elim "" (fun token => " integrity=\"" ++ token ++ "\" crossorigin=\"anonymous\"")) ++ "></script>")
  | .frame => ("iframe","<iframe id=\"" ++ id ++ "\" src=\"" ++ target ++ "\"></iframe>")
  | .preload => ("link","<link id=\"" ++ id ++ "\" rel=\"preload\" as=\"script\" href=\"" ++ target ++ "\">")

def markerDigest := "ScV75wDWgRu+odp09gyQvUwWgpKaAgdSWgQDOO+2QTg="
def markerPin := "sha256-" ++ markerDigest

def validPin (value : String) : Bool := Id.run do
  let algorithm := "sha256-".toList
  let input := value.toList
  if !algorithm.isPrefixOf input then return false
  let chars := input.drop algorithm.length
  return chars.length == 44 && chars[43]? == some '=' &&
    (chars.take 42).all (fun c => c.isAlphanum || c == '+' || c == '/') &&
    chars[42]?.any "AEIMQUYcgkosw048".toList.contains

def observe (r : Report) (source sr rr : String) (a : Binding) (format : String)
    (pin : Option String) : Except Error Observation := do
  if r.format != format then throw .wrongFormat
  if r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReport
  if r.browser.isEmpty || r.browser != a.browser then throw .differentBrowser
  if a.scope.language != "html" || r.control != a.scope.callable then throw .differentScope
  let k ← match r.kind with
    | "script" => pure Kind.script | "frame" => pure Kind.frame | "preload" => pure Kind.preload | _ => throw .unknownKind
  let host := (r.origin.drop 8).dropRight 8
  if !name host || r.origin != "https://" ++ host ++ ".invalid" || !name r.control || !name r.stem then throw .invalidDocument
  let root := product ++ "/"
  let base := r.origin ++ "/" ++ r.stem
  let asset := base ++ ".js"
  let child := base ++ ".html"
  let target := if k = .frame then child else asset
  if pin.any (fun token => k != .script || !validPin token) then throw .invalidDocument
  let (tag,markup) := k.spelling r.control target pin
  if source != "<!doctype html>\n<meta charset=\"utf-8\">\n" ++ markup ++ "\n" then throw .invalidDocument
  if r.element != ⟨r.control,tag,target⟩ then throw .wrongElement
  let documents := if k = .frame then [root,child] else [root]
  if r.documents != documents then throw .wrongDocuments
  let requests := documents.map (fun url => Request.mk url "document") ++ [⟨asset,"script"⟩]
  if r.requests != requests then throw .wrongRequests
  let expected := match k with
    | .script => if pin.all (· == markerPin) then [Execution.mk asset product root] else []
    | .frame => [Execution.mk asset r.origin child]
    | .preload => []
  if r.executions != expected then throw .wrongExecution
  if r.assetRevision != markerRevision || r.assetRevision != a.assetRevision ||
      r.origin != a.origin || asset != a.asset then throw .differentAsset
  return ⟨r.origin,asset,r.executions.head?.map Execution.realm⟩

end CWE.BrowserComponent
