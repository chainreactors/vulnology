import Vulnology.Theories.Material
import Vulnology.CWE.WebRedirect
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.WebRedirect.Python
open PythonSource.FunctionReceipt

structure Site where
  scheme : String
  authority : String
  path : String
  deriving Lean.FromJson, DecidableEq, BEq

structure Trial where
  target : String
  wire : String
  status : Nat
  location : Option String
  site : Option Site
  afterWriteOpcodes : List String
  returns : List Nat
  deriving Lean.FromJson

structure Report extends Header where
  origin : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  authority : Option String
  routes : Option (List String)
  userControlsPath : Option Bool
  interpreterRevision : String
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | differentInterpreter | unknownAuthority | unknownRoutes
  | unknownControl | wrongOrigin | unsupportedRoutes | wrongHandler | missingTrial | wrongResponse
  | wrongDestination | wrongContinuation | missingRefusal
  deriving DecidableEq

structure Evidence where
  first : String
  second : String
  refused : String
  authority : String
  userControlsPath : Bool
  excluded : refused ≠ first ∧ refused ≠ second

def Evidence.selected (e : Evidence) (t : String) : Option String :=
  if t = e.first ∨ t = e.second then some t else none

def Evidence.site (e : Evidence) (n : String) : Site := ⟨"https", e.authority, n⟩

/-- Guard, Location operand and relative resolution are those of the admitted
source. The response uses a link only on the two accepted branches. -/
def Evidence.destination (e : Evidence) : Destination String String Site where
  links := ⟨⟨fun _ => True, fun t n => t = n, fun _ n s => s = e.site n,
    fun _ s => s.scheme = "https" ∧ s.authority = e.authority,
    fun t n s => e.selected t = some n ∧ s = e.site n⟩, fun _ _ => e.userControlsPath = true⟩
  web _ := True
  externalSite _ s := s.scheme ≠ "https" ∨ s.authority ≠ e.authority

/-- Both branches immediately return from the same response-committing call. -/
def Evidence.run (e : Evidence) (t : String) : HandlerRun String Nat := ⟨e.selected t, none⟩

inductive Facet where | destination | termination

def Evidence.defended (e : Evidence) (k : Facet) : Prop :=
  e.selected e.first = some e.first ∧ e.selected e.second = some e.second ∧ e.selected e.refused = none ∧
  match k with
  | .destination => ∀ t, ¬ URLRedirectionToUntrustedSite e.destination t
  | .termination => ∀ t, ¬ ExecutionAfterRedirect (e.run t)

theorem Evidence.defense (e : Evidence) (k : Facet) : e.defended k := by
  refine ⟨by simp [selected], by simp [selected], by simp [selected, e.excluded.1, e.excluded.2], ?_⟩
  cases k with
  | destination =>
    intro t wrong
    apply e.destination.links.contained t _ (to_other_sphere wrong)
    rintro n s ⟨_, rfl⟩
    exact ⟨rfl,rfl⟩
  | termination => exact fun t => terminal (e.selected t)

private def route (s : String) : Bool :=
  match s.toList with | '/' :: cs => !cs.isEmpty && cs.all Char.isAlpha | _ => false

private def sourceText (entry p a b : String) :=
  "def " ++ entry ++ "(" ++ p ++ "):\n    target = " ++ p ++ ".path\n    if target not in (\"" ++ a ++
    "\", \"" ++ b ++ "\"):\n        " ++ p ++ ".send_response_only(404)\n        return " ++ p ++
    ".end_headers()\n    " ++ p ++ ".send_response_only(303)\n    " ++ p ++
    ".send_header(\"Location\", target)\n    return " ++ p ++ ".end_headers()\n"

private def Trial.check (t : Trial) (e : Evidence) : Except Error Unit := do
  let location := e.selected t.target
  let (status, wire, line) := match location with
    | some p => (303, "HTTP/1.0 303 See Other\r\nLocation: " ++ p ++ "\r\n\r\n", 8)
    | none => (404, "HTTP/1.0 404 Not Found\r\n\r\n", 5)
  if t.status != status || t.wire != wire then throw .wrongResponse
  if t.location != location || t.site != location.map e.site then throw .wrongDestination
  if t.afterWriteOpcodes != ["RETURN_VALUE"] || t.returns != [line] then throw .wrongContinuation

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-local-redirect/1" source sr rr a.toApproval).mapError Error.header
  if r.python_sha256 != a.interpreterRevision then throw .differentInterpreter
  let authority ← CheckedInput.require .unknownAuthority a.authority
  if authority != "catalogue.invalid" || r.origin != "https://" ++ authority then throw .wrongOrigin
  let [first, second] ← CheckedInput.require .unknownRoutes a.routes | throw .unsupportedRoutes
  if !route first || !route second || first == second then throw .unsupportedRoutes
  let control ← CheckedInput.require .unknownControl a.userControlsPath
  let [p] := r.parameters | throw .wrongHandler
  if source != sourceText r.entry p first second then throw .wrongHandler
  let [left,right,reject] := r.trials | throw .missingTrial
  if [left.target,right.target] != [first,second] then throw .missingTrial
  if reject.target != "/missing" then throw .missingRefusal
  if h : reject.target ≠ first ∧ reject.target ≠ second then
    let e : Evidence := ⟨first,second,reject.target,authority,control,h⟩
    r.trials.forM (fun t => t.check e)
    return e
  throw .missingRefusal

def rule (k : Facet) : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.defended k
  decideMeaning e := isTrue (e.defense k)

end CWE.WebRedirect.Python
