import Vulnology.Theories.Material
import Vulnology.CWE.SessionLedger
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SessionLedger.Python

open PythonSource.FunctionReceipt

structure Key where
  actor : String
  generation : Nat
  deriving DecidableEq, Lean.FromJson

structure Request where
  session : Nat
  write : Option Nat
  deliver : Bool
  deriving DecidableEq, Lean.FromJson

structure Use where
  session : Nat
  stamp : Nat
  deriving DecidableEq, Lean.FromJson

structure Trial extends Request where
  used : List Use
  returned : Option Nat
  stored : List (Option Nat)
  deriving Lean.FromJson

structure Receipt extends Header where
  keys : List Key
  payloads : List String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  interpreterRevision : String
  sessionBinding : Option String
  ledger : Option String
  consumer : Option String
  deriving Lean.FromJson

inductive Error where
  | header (error : PythonSource.FunctionReceipt.Error)
  | differentInterpreter | differentBody | unreviewedSession | unreviewedLedger | unreviewedConsumer
  | differentKeys | differentPayloads | incompleteRequests | wrongStorage | wrongProvision | wrongUse
  deriving DecidableEq

private def body (entry : String) : String :=
  "def " ++ entry ++ "(ledger, session, note, deliver, consume):\n" ++
  "    if note is not None:\n        ledger[session] = note\n    selected = ledger.get(session)\n" ++
  "    if selected is None:\n        return None\n    if deliver:\n        return selected\n" ++
  "    consume(session, selected)\n    return None\n"

private def schedule : List Request :=
  [⟨0,none,true⟩,⟨2,none,false⟩,⟨0,some 0,true⟩,⟨1,some 1,false⟩,⟨0,none,false⟩,
   ⟨1,none,true⟩,⟨0,some 2,false⟩,⟨1,none,false⟩,⟨0,none,true⟩,⟨2,none,true⟩]

/-- A calibrated state and its independently proved key/provenance invariant. -/
structure Evidence where
  state : State Nat Nat
  isolated : state.isolated

private def Evidence.advance (e : Evidence) (a : Action Nat Nat) : Evidence :=
  ⟨e.state.apply a, preserves _ _ _ rfl e.isolated⟩

private def Trial.check (t : Trial) (e : Evidence) : Except Error Evidence := do
  let written := match t.write with
    | some stamp => e.advance (.write t.session stamp)
    | none => e
  let next := written.advance (.read t.session (if t.deliver then .provided else .used))
  let states := [0,1,2].map fun key => (next.state.atKey key).map Entry.value
  if t.stored != states then throw .wrongStorage
  let current := next.state.last
  if t.returned != (if t.deliver then current.map (·.selected.value) else none) then throw .wrongProvision
  let used := if t.deliver then [] else (current.map fun d => Use.mk d.recipient d.selected.value).toList
  if t.used != used then throw .wrongUse
  return next

def inspect (r : Receipt) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-session-note/1" source sr rr a.toApproval).mapError Error.header
  if r.python_sha256 != a.interpreterRevision then throw .differentInterpreter
  if source != body r.entry then throw .differentBody
  if a.sessionBinding != some "stable injective key per server session instance" then throw .unreviewedSession
  if a.ledger != some "initially empty private built-in dict with immutable keys and values" then throw .unreviewedLedger
  if a.consumer != some "uses the selected note only for the supplied session" then throw .unreviewedConsumer
  if r.keys != [⟨"orchard",1⟩,⟨"orchard",2⟩,⟨"harbour",1⟩] then throw .differentKeys
  if r.payloads != List.replicate 3 "public caption" then throw .differentPayloads
  if r.trials.map Trial.toRequest != schedule then throw .incompleteRequests
  r.trials.foldlM (fun e t => t.check e) ⟨initial, fresh_isolated⟩

/-- Quantify over arbitrary future operations from a fresh ledger as well as from
the actual replay's final state. Natural keys and stamps name session instances
and write occurrences, independently of the principal or byte contents. -/
def Evidence.violation (e : Evidence) : Prop :=
  ∃ start events finish, (start = initial ∨ start = e.state) ∧ TransitionSystem.Runs step start events finish ∧
    ExposureOfDataElementToWrongSession (boundary Nat Nat) finish

theorem Evidence.excludes (e : Evidence) : ¬ e.violation := by
  rintro ⟨start,_,_,choice,run,bad⟩
  have separate : start.isolated := choice.elim (fun h => h ▸ fresh_isolated) (fun h => h ▸ e.isolated)
  exact safe separate run bad

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning e := .isFalse e.excludes

end CWE.SessionLedger.Python
