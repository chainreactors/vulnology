import Vulnology.Theories.Material
import Vulnology.CWE.UrlAuthorizationPreview
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.URLAuthorizationOrder.Source

inductive Operation where | parser | resolve | raw | resolved | observe | returnTarget | returnAddress
  deriving DecidableEq, Lean.FromJson

structure Step where
  kind : Operation
  site : Nat
  deriving Lean.FromJson

structure Report extends PythonSource.FunctionReceipt.Header where
  plan : List Step
  address : String
  resolver : String
  resolver_sha256 : String
  parts : List String
  target : String
  deriving Lean.FromJson

structure Review extends PythonSource.FunctionReceipt.Approval where
  pythonRevision : String
  resolverRevision : String
  grammar : String
  address : Option String
  target : Option String
  web : Option Bool
  required : Option Bool
  requireResolved : Option Bool
  decisive : Option Bool
  configured : Option (List String)
  entitled : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | interpreter | resolver | grammar | unknownTarget
  | differentTarget | differentParts | unknownPolicy | unsupportedInventory | source | order
  deriving DecidableEq

private def Operation.spelling : Operation → String
  | .parser => "fromurllib.parseimporturlsplit"
  | .resolve => "target=urlsplit(address).path"
  | .raw => "decision=addressinpublic"
  | .resolved => "decision=targetinpublic"
  | .observe => "preliminary=addressinpublic"
  | .returnTarget => "returntarget,decision"
  | .returnAddress => "returnaddress,decision"

private def Operation.head : Operation → String
  | .parser => "from" | .resolve => "target" | .raw | .resolved => "decision"
  | .observe => "preliminary" | .returnTarget | .returnAddress => "return"

private def code (src : String) : List Step → Bool
  | [] => false
  | [s] => SourceByteSpan.identifier src s.site s.kind.head && PythonSource.codeToEnd src s.site s.kind.spelling
  | s :: n :: rest => SourceByteSpan.identifier src s.site s.kind.head &&
    PythonSource.codeBetween src s.site n.site s.kind.spelling && code src (n :: rest)

private def read (r : Report) (source sr rr : String) (p : Review) : Except Error Preview := do
  (r.toHeader.check "witness-python-public-url-plan/1" source sr rr p.toApproval).mapError Error.header
  if r.python_sha256 != p.pythonRevision then throw .interpreter
  if r.resolver != "urllib.parse.urlsplit.path" || !SourceDigest.isSha256 r.resolver_sha256 || r.resolver_sha256 != p.resolverRevision then throw .resolver
  if p.grammar != "public-https-label/1" then throw .grammar
  let paths := ["/blue","/green"]
  let address ← CheckedInput.require .unknownTarget p.address
  let target ← CheckedInput.require .unknownTarget p.target
  if !paths.contains target || address != "https://labels.invalid" ++ target || address != r.address || target != r.target then throw .differentTarget
  if r.parts != ["https","labels.invalid",target,"",""] then throw .differentParts
  let web ← CheckedInput.require .unknownPolicy p.web
  let required ← CheckedInput.require .unknownPolicy p.required
  let requires ← CheckedInput.require .unknownPolicy p.requireResolved
  let decisive ← CheckedInput.require .unknownPolicy p.decisive
  let configured ← CheckedInput.require .unknownPolicy p.configured
  let entitled ← CheckedInput.require .unknownPolicy p.entitled
  let inputs := paths ++ paths.map ("https://labels.invalid" ++ ·)
  if !configured.Nodup || !entitled.Nodup || !configured.all inputs.contains || !entitled.all paths.contains then throw .unsupportedInventory
  if r.plan.length > 5 || r.parameters != ["address","public"] || r.plan.head?.map (·.site) != some r.bodySite || !code source r.plan then throw .source
  let finish := fun stage site parsed value => Preview.mk address target web required requires decisive stage site parsed (some (configured.contains value)) (entitled.contains target)
  match r.plan with
  | [⟨.parser,_⟩,⟨.raw,check⟩,⟨.resolve,parse⟩,⟨.returnTarget,_⟩] => return finish .unresolved check (some parse) address
  | [⟨.parser,_⟩,⟨.resolve,parse⟩,⟨.resolved,check⟩,⟨.returnTarget,_⟩]
  | [⟨.parser,_⟩,⟨.observe,_⟩,⟨.resolve,parse⟩,⟨.resolved,check⟩,⟨.returnTarget,_⟩] => return finish .resolved check (some parse) target
  | [⟨.raw,check⟩,⟨.returnAddress,_⟩] => return finish .unresolved check none address
  | _ => throw .order

def early : SourceInspection.Rule Report Review Error Preview where
  inspect := read
  meaning := Preview.holds
  decideMeaning e := decidable_of_iff (e.test = true) e.holds_iff

def compared : SourceInspection.Rule Report Review Error Preview where
  inspect := read
  meaning := Preview.withWrong
  decideMeaning e := decidable_of_iff (e.mismatch = true) e.mismatch_iff

end CWE.URLAuthorizationOrder.Source
