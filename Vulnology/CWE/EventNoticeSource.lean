import Vulnology.Theories.Material
import Vulnology.CWE.EventLocationTrust
import Vulnology.CWE.WorkChannelsSource
import Vulnology.Theories.SourceInspectionRule

namespace CWE.EventNotice

open WorkChannel.Python

structure Input where
  receipt : Report
  reviewed : Review
  reviewRevision : String

/-- These are deployment premises approved separately from the queue replay.
The two named lists give the complete writer inventory at this location and
the authorized senders for this control action. -/
structure Policy where
  sourceRevision : String
  reportRevision : String
  reviewRevision : String
  deployment : String
  location : String
  worker : String
  controlsSecurity : Option Bool
  possibleWriters : Option (List String)
  approvedSenders : Option (List String)
  senderCheck : Option String
  deriving Lean.FromJson

inductive Error where
  | replay (why : WorkChannel.Python.Error) | differentSource | differentReport | differentReview
  | unknownDeployment | unboundLocation | differentWorker | unsupportedGates | missingContrast
  | unknownUse | unknownWriters | unknownSenders | invalidInventory | unknownSenderCheck
  deriving DecidableEq

structure Evidence where
  location : String
  worker : String
  selectedReturn : List String
  alternateReturn : List String
  controls : Bool
  possible : List String
  approved : List String

def Evidence.model (e : Evidence) : EventLocationTrust Unit String String where
  origin := ⟨⟨fun _ => True, fun _ => True, fun _ => e.controls = true, fun _ => none⟩,
    Prod.snd, fun _ s => s ∈ e.approved⟩
  location _ := e.location
  mayPresent _ l s := l = e.location ∧ s ∈ e.possible
  locationGrantsControl _ l := l = e.location ∧ e.selectedReturn = [e.worker ++ ":blue"] ∧ e.alternateReturn = []

abbrev Evidence.violation (e : Evidence) := TrustOfSystemEventData e.model ()

theorem Evidence.violation_iff (e : Evidence) : e.violation ↔
    (e.selectedReturn = [e.worker ++ ":blue"] ∧ e.alternateReturn = []) ∧
    e.controls = true ∧ ∃ s ∈ e.possible, s ∉ e.approved := by
  by_cases use : e.controls = true <;>
    simp [Evidence.violation, TrustOfSystemEventData, EventLocationTrust.exposed, Evidence.model,
      OriginValidation.validation, InputValidation.Applies, Decision.Sound, use]

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

private def inventory (why : Error) (value : Option (List String)) : Except Error (List String) := do
  let xs ← CheckedInput.require why value
  if !xs.Nodup || xs.any (fun s => s.toList.all Char.isWhitespace) then throw .invalidInventory
  return xs

def rule : SourceInspection.Rule Input Policy Error Evidence where
  meaning := Evidence.violation
  decideMeaning := fun _ => inferInstance
  inspect input source sr rr p := do
    let r := input.receipt
    if p.sourceRevision != sr then throw .differentSource
    if p.reportRevision != rr then throw .differentReport
    if !SourceDigest.isSha256 input.reviewRevision || p.reviewRevision != input.reviewRevision then throw .differentReview
    let pair ← (WorkChannel.Python.inspect .alternate r source sr rr input.reviewed).mapError Error.replay
    if !pair.same then throw .differentWorker
    let [first,second] := r.arms | throw .unboundLocation
    let (here,other) ← if p.location == first.channel then pure (first,second)
      else if p.location == second.channel then pure (second,first) else throw .unboundLocation
    if here.worker != p.worker then throw .differentWorker
    if !here.gates.isEmpty || other.gates.isEmpty then throw .unsupportedGates
    let holds := fun (t : Trial) => !t.firstPass && !t.secondPass
    let current ← CheckedInput.require .missingContrast (r.trials.find? fun t => t.channel == here.channel && holds t)
    let alternate ← CheckedInput.require .missingContrast (r.trials.find? fun t => t.channel == other.channel && holds t)
    if current.returned != [here.worker ++ ":blue"] || !alternate.returned.isEmpty then throw .missingContrast
    if p.deployment.toList.all Char.isWhitespace then throw .unknownDeployment
    if p.senderCheck != some "no-additional-sender-check" then throw .unknownSenderCheck
    let use ← CheckedInput.require .unknownUse p.controlsSecurity
    let writers ← inventory .unknownWriters p.possibleWriters
    let approved ← inventory .unknownSenders p.approvedSenders
    return ⟨here.channel,here.worker,current.returned,alternate.returned,use,writers,approved⟩

end CWE.EventNotice
