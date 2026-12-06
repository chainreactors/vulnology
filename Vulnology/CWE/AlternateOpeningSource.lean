import Vulnology.Theories.Material
import Vulnology.CWE.AlternateOpening
import Vulnology.CWE.WorkChannelEvidence
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ChannelOpening.Notice

structure Sites where
  guard : Nat
  closed : Nat
  create : Nat
  loop : Nat
  give : Nat
  send : Nat
  finish : Nat
  deriving Lean.FromJson

structure Trial where
  route : String
  enabled : Bool
  openings : List (List String)
  grants : List String
  trace : List Nat
  accessible : List String
  content : List String
  deriving Lean.FromJson

structure Report extends PythonSource.FunctionReceipt.Header where
  transport : String
  actors : List String
  recipient : String
  desk : List String
  tray : List String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Review extends PythonSource.FunctionReceipt.Approval where
  pythonRevision : String
  primary : Option String
  route : String
  enabled : Bool
  actors : Option (List String)
  recipient : Option String
  authorized : Option (List String)
  bindingsComplete : Option Bool
  comparison : Option (List String)
  comparisonMode : Option WorkChannel.Comparison
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | interpreter | source | transport | unknownRoute
  | unknownRecipient | unknownActors | unknownAuthority | incompleteBindings | incompleteTrials | differentOpening
  | differentGrant | differentAccess | differentTrace | differentLabel | unknownComparison | unavailableComparison
  deriving DecidableEq

private def program (r : Report) (src : String) : Bool := Id.run do
  let s := r.sites
  let code := PythonSource.codeBetween src
  return r.parameters == ["route","recipient","enabled","holders","open_channel","give"] &&
    r.bodySite == s.guard && [(s.guard,"if"),(s.closed,"return"),(s.create,"channel"),(s.loop,"for"),
     (s.give,"give"),(s.send,"channel"),(s.finish,"return")].all (fun (pos,id) => SourceByteSpan.identifier src pos id) &&
    code s.guard s.closed "ifnotenabled:" && code s.closed s.create "returnNone" &&
    code s.create s.loop "channel=open_channel(route,recipient)" && code s.loop s.give "forholderinholders:" &&
    code s.give s.send "give(holder,channel.get_nowait)" && code s.send s.finish "channel.put_nowait(\"blue\")" &&
    PythonSource.codeToEnd src s.finish "returnchannel"

private def actorList (xs : List String) := xs.Nodup && xs.length ≤ 16 && xs.all (fun s =>
  !s.isEmpty && s.length ≤ 20 && s.toList.all (fun c => 'a' ≤ c && c ≤ 'z'))

private def validate (r : Report) (t : Trial) : Except Error Unit := do
  let supplied := if t.route == "desk" then r.desk else r.tray
  let s := r.sites
  let granted := if t.enabled then supplied else []
  let available := r.actors.filter granted.contains
  let path := if t.enabled then [s.guard,s.create,s.loop] ++ supplied.flatMap (fun _ => [s.give,s.loop]) ++ [s.send,s.finish]
    else [s.guard,s.closed]
  if t.openings != (if t.enabled then [[t.route,r.recipient]] else []) then throw .differentOpening
  if t.grants != granted then throw .differentGrant
  if t.accessible != available then throw .differentAccess
  if t.trace != path then throw .differentTrace
  if t.content != (if t.enabled then ["blue"] else []) then throw .differentLabel

structure Evidence where
  alternate : Bool
  selected : Trial
  main : Trial
  other : Trial
  recipient : String
  authorized : List String

def Evidence.opening (e : Evidence) := notice e.alternate (!e.selected.openings.isEmpty) e.recipient e.authorized e.selected.accessible

def meaning (e : Evidence) := RaceConditionDuringAccessToAlternateChannel e.opening () ()

instance (e : Evidence) : Decidable (meaning e) :=
  decidable_of_iff _ (notice_iff e.alternate (!e.selected.openings.isEmpty) e.recipient e.authorized e.selected.accessible).symm

def inspect (r : Report) (src sr rr : String) (p : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-notice-channel/1" src sr rr p.toApproval).mapError Error.header
  if r.python_sha256 != p.pythonRevision then throw .interpreter
  if r.transport != "queue.Queue(1)" then throw .transport
  if !program r src then throw .source
  let routes := ["desk","tray"]
  let primary ← CheckedInput.require .unknownRoute p.primary
  if !routes.contains primary || !routes.contains p.route then throw .unknownRoute
  let recipient ← CheckedInput.require .unknownRecipient p.recipient
  if r.recipient != recipient then throw .unknownRecipient
  let actors ← CheckedInput.require .unknownActors p.actors
  if actors != r.actors || !actorList actors || !actors.contains recipient then throw .unknownActors
  let authorized ← CheckedInput.require .unknownAuthority p.authorized
  if !actorList authorized || !authorized.all actors.contains then throw .unknownAuthority
  if p.bindingsComplete != some true || ![r.desk,r.tray].all (fun xs => actorList xs && xs.all actors.contains)
    then throw .incompleteBindings
  let modes := routes.flatMap fun route => [false,true].map fun enabled => (route,enabled)
  if r.trials.map (fun t => (t.route,t.enabled)) != modes then throw .incompleteTrials
  for trial in r.trials do validate r trial
  let select := fun route => CheckedInput.require .incompleteTrials
    (r.trials.find? fun t => t.route == route && t.enabled == p.enabled)
  let main ← select primary
  let other ← select (if primary == "desk" then "tray" else "desk")
  let alternate := p.route != primary
  return ⟨alternate,if alternate then other else main,main,other,recipient,authorized⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := meaning
  decideMeaning _ := inferInstance

structure Compared where
  opening : Evidence
  pair : WorkChannel.Pair

def Compared.holds (v : Compared) := meaning v.opening ∧ v.pair.meaning

def compared : SourceInspection.Rule Report Review Error Compared where
  inspect r src sr rr p := do
    let e ← inspect r src sr rr p
    let mode ← CheckedInput.require .unknownComparison p.comparisonMode
    if p.comparison != some ["receiver isolation"] then throw .unknownComparison
    if e.main.openings.isEmpty || e.other.openings.isEmpty || !e.main.accessible.contains e.recipient ||
        !e.other.accessible.contains e.recipient then throw .unavailableComparison
    let coverage := fun (t : Trial) => if t.accessible.all e.authorized.contains then ["receiver isolation"] else []
    return ⟨e,⟨true,coverage e.main,coverage e.other,["receiver isolation"],mode⟩⟩
  meaning := Compared.holds
  decideMeaning v := by
    haveI : Decidable v.pair.meaning := decidable_of_iff (v.pair.test = true) (WorkChannel.Pair.correct v.pair)
    unfold Compared.holds
    infer_instance

end CWE.ChannelOpening.Notice
