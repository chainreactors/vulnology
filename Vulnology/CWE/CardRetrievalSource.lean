import Vulnology.Theories.Material
import Vulnology.CWE.ServerRetrieval
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.ServerRetrieval.Source
open PythonSource.FunctionReceipt

structure Fetch where
  destination : String
  host : String
  path : String
  body : String
  deriving Lean.FromJson, DecidableEq, BEq

structure Trial where
  reference : String
  calls : List Fetch
  status : Nat
  body : String
  deriving Lean.FromJson

structure Report extends Header where
  permitted : List String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  permitted : List String
  reference : String
  domain : Option (List String)
  expected : Option (List String)
  server : Option Bool
  upstream : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error)
  | differentSource | configuration | domain | target | incompleteTrials | differentDispatch | wrongResponse
  | missing (field : String)
  deriving DecidableEq

private def destinations := ["north", "south"]
private def references := ["urn:card:north", "urn:card:south", "urn:card:unlisted"]

def resolve (name : String) : Option String :=
  if name == "urn:card:north" then some "north"
  else if name == "urn:card:south" then some "south" else none

private def Trial.validate (t : Trial) (permitted : List String) : Except Error Unit := do
  let checkStopped := fun (status : Nat) (body : String) => do
    if !t.calls.isEmpty then throw Error.differentDispatch
    if t.status != status || t.body != body then throw Error.wrongResponse
  let some d := resolve t.reference | checkStopped 404 "unknown"
  if d ∉ permitted then checkStopped 403 "denied"
  else
    let [call] := t.calls | throw .differentDispatch
    if call.destination != d || call.host != d ++ ".gallery.invalid" || call.path != "/card" then
      throw .differentDispatch
    if t.status != 200 || call.body != "edition" || t.body != call.body then throw .wrongResponse

structure Evidence where
  server : Bool
  upstream : Bool
  resolved : Option String
  actual : Option Fetch
  admitted : List String
  expected : List String

def Evidence.model (e : Evidence) : Model Unit Unit Unit String String where
  server _ := e.server = true
  received _ _ _ := e.upstream = true
  resolved _ _ d := e.resolved = some d
  retrieved _ _ d c := ∃ call, e.actual = some call ∧ d = call.destination ∧ c = call.body
  admitted _ _ d := d ∈ e.admitted
  expected _ d := d ∈ e.expected

def Evidence.finding (e : Evidence) : Bool := e.server && e.upstream && match e.actual with
  | none => false
  | some call => e.resolved == some call.destination &&
      !(e.expected.contains call.destination && e.admitted.all e.expected.contains)

theorem Evidence.decision (e : Evidence) :
    e.finding = true ↔ ServerSideRequestForgery e.model () := by
  cases h : e.actual with
  | none => simp [finding, ServerSideRequestForgery, Model.fetched, model, h]
  | some call =>
    simp [finding, ServerSideRequestForgery, Model.fetched, Model.ensures, model, h, List.all_eq_true, and_assoc]
    intro _ _
    constructor
    · rintro ⟨resolved, insufficient⟩
      exact ⟨_, resolved, rfl, fun expected => insufficient.resolve_left (fun denied => denied expected)⟩
    · rintro ⟨_, resolved, rfl, insufficient⟩
      refine ⟨resolved, ?_⟩
      by_cases expected : call.destination ∈ e.expected
      · exact Or.inr (insufficient expected)
      · exact Or.inl expected

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-card-retrieval/1" src sr rr a.toApproval).mapError Error.header
    if !r.toHeader.matchesStatements src ["request", "permitted", "retrieve"] [
        (some r.bodySite,"    ","reference = request.headers.get(\"Card-Reference\")"),
        (none,"    ","routes = {\"urn:card:north\": \"north\", \"urn:card:south\": \"south\"}"),
        (none,"    ","destination = routes.get(reference)"), (none,"    ","if destination is None:"),
        (none,"        ","return 404, b\"unknown\""), (none,"    ","if destination not in permitted:"),
        (none,"        ","return 403, b\"denied\""), (none,"    ","return 200, retrieve(destination)")]
      then throw .differentSource
    if r.permitted != a.permitted ||
        !r.permitted.Nodup || !r.permitted.all destinations.contains then throw .configuration
    let domain ← CheckedInput.require (.missing "domain") a.domain
    let expected ← CheckedInput.require (.missing "expected") a.expected
    let server ← CheckedInput.require (.missing "server") a.server
    let upstream ← CheckedInput.require (.missing "upstream") a.upstream
    if !domain.Nodup || !domain.all references.contains || !domain.contains a.reference then throw .domain
    if !expected.Nodup || !expected.all destinations.contains then throw .target
    if r.trials.map Trial.reference != references then throw .incompleteTrials
    for t in r.trials do t.validate r.permitted
    let some observed := r.trials.find? (·.reference == a.reference) | throw .incompleteTrials
    let admitted := (r.trials.filter (fun t => domain.contains t.reference)).flatMap (fun t => t.calls.map Fetch.destination)
    return ⟨server, upstream, resolve a.reference, observed.calls.head?, admitted, expected⟩
  meaning e := ServerSideRequestForgery e.model ()
  decideMeaning e := decidable_of_iff (e.finding = true) e.decision

end CWE.ServerRetrieval.Source
