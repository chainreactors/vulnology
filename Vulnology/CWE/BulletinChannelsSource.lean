import Vulnology.Theories.Material
import Vulnology.CWE.CommunicationOrigin
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.BulletinChannels

open PythonSource.FunctionReceipt

structure Trial where
  invocationOrigin : String
  invocationActor : String
  initiator : String
  transportPeer : String
  actor : String
  specified : String
  connected : String
  returned : List Nat
  deriving Lean.FromJson

structure Report extends Header where
  transport : String
  configuredOrigin : String
  trials : List Trial
  deriving Lean.FromJson

structure Destination where
  actor : String
  endpoint : String
  deriving Lean.FromJson

structure Review extends Approval where
  sender : String
  actor : String
  expectedOrigin : Option String
  destinationFor : Option Destination
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error)
  | wrongSource | wrongTransport | badConfiguration | incompleteTrials | wrongInitiator | wrongDestination
  | wrongHandling | unknownOccurrence | unknownOriginPolicy | unknownDestinationPolicy | differentActor
  deriving DecidableEq

private def origins := ["red","blue"]
private def routes := [("bulletin","north"),("digest","south")]

private def Report.admits (r : Report) (source : String) : Bool := Id.run do
  let [client, listener, table, actor, required] := r.parameters | return false
  if ["channel","peer","payload"].any r.parameters.contains then return false
  return source == "def " ++ r.entry ++ "(" ++ String.intercalate ", " r.parameters ++ "):\n" ++
    "    " ++ client ++ ".connect(" ++ table ++ "[" ++ actor ++ "])\n" ++
    "    with " ++ listener ++ ".accept()[0] as channel:\n" ++
    "        " ++ client ++ ".sendall(b\"N\")\n" ++
    "        peer = channel.getpeername()\n        payload = channel.recv(1)\n" ++
    "        return " ++ client ++ ".getpeername(), peer, payload if peer == " ++ required ++ " else b\"\"\n"

private def observe (r : Report) (source sr rr : String) (a : Review) : Except Error Trial := do
  (r.toHeader.check "witness-python-bulletin-channels/1" source sr rr a.toApproval).mapError Error.header
  if !r.admits source then throw .wrongSource
  if r.transport != "AF_UNIX/SOCK_STREAM" then throw .wrongTransport
  if !origins.contains r.configuredOrigin then throw .badConfiguration
  let domain := origins.flatMap fun p => routes.map fun (actor,_) => (p,actor)
  if r.trials.map (fun t => (t.invocationOrigin,t.invocationActor)) != domain then throw .incompleteTrials
  for t in r.trials do
    if t.initiator != t.invocationOrigin || t.transportPeer != t.initiator then throw .wrongInitiator
    if t.actor != t.invocationActor || routes.lookup t.actor != some t.specified || t.connected != t.specified then
      throw .wrongDestination
    if t.returned != (if t.transportPeer == r.configuredOrigin then [78] else []) then throw .wrongHandling
  CheckedInput.require .unknownOccurrence (r.trials.find? fun t => t.initiator == a.sender && t.actor == a.actor)

structure Evidence where
  trial : Trial
  expected : String

def Evidence.incoming (e : Evidence) : IncomingChannel Unit String String String where
  establishedFor _ c a := c = e.trial.connected ∧ a = e.trial.initiator
  origin := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some (!e.trial.returned.isEmpty)⟩,
    fun _ => e.trial.transportPeer, fun _ peer => peer = e.expected⟩

abbrev Evidence.sourceFault (e : Evidence) :=
  ImproperVerificationOfSourceOfCommunicationChannel e.incoming () e.trial.connected e.trial.initiator

def Evidence.outgoing (e : Evidence) : OutgoingChannel Unit String String String where
  createdFor _ c a := c = e.trial.connected ∧ a = e.trial.actor
  specified _ _ _ := e.trial.specified
  correct _ a d := a = e.trial.actor ∧ d = e.expected

abbrev Evidence.destinationFault (e : Evidence) :=
  IncorrectlySpecifiedDestinationInCommunicationChannel e.outgoing () e.trial.connected e.trial.actor

theorem Evidence.sourceFault_iff (e : Evidence) : e.sourceFault ↔
    ¬ ((!e.trial.returned.isEmpty) = true ↔ e.trial.transportPeer = e.expected) := by
  by_cases empty : e.trial.returned = [] <;> by_cases same : e.trial.transportPeer = e.expected <;>
    simp [empty, same, Evidence.sourceFault, Evidence.incoming, ImproperVerificationOfSourceOfCommunicationChannel,
    OriginValidationError, OriginValidation.validation, InputValidation.Applies, InputValidation.Correct,
    Decision.Correct, Decision.Agrees]

instance (e : Evidence) : Decidable e.sourceFault :=
  decidable_of_iff _ e.sourceFault_iff.symm

instance (e : Evidence) : Decidable e.destinationFault := by
  unfold Evidence.destinationFault IncorrectlySpecifiedDestinationInCommunicationChannel Evidence.outgoing
  infer_instance

def incoming : SourceInspection.Rule Report Review Error Evidence where
  inspect r source sr rr a := do
    let t ← observe r source sr rr a
    let wanted ← CheckedInput.require .unknownOriginPolicy a.expectedOrigin
    if !origins.contains wanted then throw .unknownOriginPolicy
    return ⟨t,wanted⟩
  meaning := Evidence.sourceFault
  decideMeaning := fun _ => inferInstance

def outgoing : SourceInspection.Rule Report Review Error Evidence where
  inspect r source sr rr a := do
    let t ← observe r source sr rr a
    let spec ← CheckedInput.require .unknownDestinationPolicy a.destinationFor
    if spec.actor != t.actor then throw .differentActor
    if !(routes.map Prod.snd).contains spec.endpoint then throw .unknownDestinationPolicy
    return ⟨t,spec.endpoint⟩
  meaning := Evidence.destinationFault
  decideMeaning := fun _ => inferInstance

end CWE.BulletinChannels
