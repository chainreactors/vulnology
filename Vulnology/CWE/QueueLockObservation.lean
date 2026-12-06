import Vulnology.Theories.Material
import Vulnology.CWE.LockOperation
import Vulnology.Theories.PythonFunctionReceipt

namespace CWE.QueueLock
open PythonSource.FunctionReceipt

structure Sites where
  lockGuard : Nat
  acquire : Nat
  init : Nat
  beforeGuard : Nat
  before : Nat
  earlyGuard : Nat
  drop : Nat
  useGuard : Nat
  append : Nat
  afterGuard : Nat
  after : Nat
  releaseGuard : Nat
  release : Nat
  finish : Nat
  deriving Lean.FromJson

structure Event where
  site : Nat
  action : String
  target : String
  before : List String
  after : List String
  result : Option Bool
  deriving Lean.FromJson, DecidableEq

structure Receipt extends Header where
  sites : Sites
  «local» : String
  resource : String
  locks : List String
  chosen : String
  inspected : String
  hold : Bool
  early : Bool
  «when» : Nat
  enforce : Bool
  events : List Event
  trace : List Nat
  returned : Option Bool
  items : List Nat
  deriving Lean.FromJson

structure Review extends Approval where
  resource : String
  protecting : String
  deriving Lean.FromJson

inductive Error where
  | header (detail : PythonSource.FunctionReceipt.Error) | invalidSource | invalidBindings | unknownProtectingLock
  | wrongResource | differentTrace | incompleteEvents | differentCall (site : Nat) | differentHoldings (site : Nat)
  | differentResult (site : Nat) | differentReturn | differentQueue | unknownExclusive | unknownSensitivity
  deriving DecidableEq

private def Receipt.program (r : Receipt) (src : String) : Bool := Id.run do
  let [queue,chosen,inspected,hold,early,timing,enforce] := r.parameters | return false
  let v := r.«local»
  let s := r.sites
  let rows : List (Nat × String) := [
    (s.lockGuard, "if" ++ hold ++ ":"), (s.acquire, chosen ++ ".acquire()"),
    (s.init, v ++ "=None"), (s.beforeGuard, "if" ++ timing ++ "==1:"),
    (s.before, v ++ "=" ++ inspected ++ ".locked()"), (s.earlyGuard, "if" ++ hold ++ "and" ++ early ++ ":"),
    (s.drop, chosen ++ ".release()"), (s.useGuard, "ifnot" ++ enforce ++ "or" ++ v ++ ":"),
    (s.append, queue ++ ".append(17)"), (s.afterGuard, "if" ++ timing ++ "==2:"),
    (s.after, v ++ "=" ++ inspected ++ ".locked()"), (s.releaseGuard, "if" ++ hold ++ "andnot" ++ early ++ ":"),
    (s.release, chosen ++ ".release()")]
  return s.lockGuard == r.bodySite && !r.parameters.contains v && SourceByteSpan.identifier src s.init v &&
    (rows.zip ((rows.drop 1).map Prod.fst ++ [s.finish])).all (fun ((start, code), stop) =>
      PythonSource.codeBetween src start stop code) && PythonSource.codeToEnd src s.finish ("return" ++ v)

structure Observation where
  operation : LockOperation String Nat
  held : List String
  checks : List (String × Nat × Bool)
  protecting : String

def observe (r : Receipt) (src sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-python-queue-lock/1" src sr rr a.toApproval).mapError Error.header
  if !r.program src then throw .invalidSource
  if r.resource != "work-queue" || a.resource != r.resource then throw .wrongResource
  if r.locks != ["queue-lock","shelf-lock"] || !r.locks.contains r.chosen || !r.locks.contains r.inspected || r.«when» > 2 then
    throw .invalidBindings
  if !r.locks.contains a.protecting then throw .unknownProtectingLock
  let s := r.sites
  let acquired := if r.hold then [r.chosen] else []
  let atAppend := if r.early then [] else acquired
  let before := r.«when» == 1
  let after := r.«when» == 2
  let early := r.hold && r.early
  let release := r.hold && !r.early
  let beforeAnswer := acquired.contains r.inspected
  let afterAnswer := atAppend.contains r.inspected
  let used := !r.enforce || (before && beforeAnswer)
  let steps : List (Nat × Bool) := [(s.lockGuard,true),(s.acquire,r.hold),(s.init,true),(s.beforeGuard,true),
    (s.before,before),(s.earlyGuard,true),(s.drop,early),(s.useGuard,true),(s.append,used),(s.afterGuard,true),
    (s.after,after),(s.releaseGuard,true),(s.release,release),(s.finish,true)]
  if r.trace != (steps.filter Prod.snd).map Prod.fst then throw .differentTrace
  let calls : List (Bool × Event) := [
    (r.hold, ⟨s.acquire,"acquire",r.chosen,[],acquired,some true⟩),
    (before, ⟨s.before,"check",r.inspected,acquired,acquired,some beforeAnswer⟩),
    (early, ⟨s.drop,"release",r.chosen,acquired,[],none⟩),
    (used, ⟨s.append,"append",r.resource,atAppend,atAppend,none⟩),
    (after, ⟨s.after,"check",r.inspected,atAppend,atAppend,some afterAnswer⟩),
    (release, ⟨s.release,"release",r.chosen,atAppend,[],none⟩)]
  let expected := (calls.filter Prod.fst).map Prod.snd
  if r.events.length != expected.length then throw .incompleteEvents
  let mut operation := none
  let mut covered := []
  let mut checks := []
  for ((seen,e),i) in (r.events.zip expected).zipIdx do
    if seen.site != e.site || seen.action != e.action || seen.target != e.target then throw (.differentCall e.site)
    if seen.before != e.before || seen.after != e.after then throw (.differentHoldings e.site)
    if seen.result != e.result then throw (.differentResult e.site)
    if seen.action == "append" then
      operation := some i
      covered := seen.before
    if seen.action == "check" then
      let answer ← CheckedInput.require (.differentResult e.site) seen.result
      checks := checks ++ [(seen.target,i,answer)]
  if r.returned != (if before then some beforeAnswer else if after then some afterAnswer else none) then throw .differentReturn
  if r.items != (if used then [17] else []) then throw .differentQueue
  return ⟨⟨r.resource,operation⟩,covered,checks,a.protecting⟩

end CWE.QueueLock
