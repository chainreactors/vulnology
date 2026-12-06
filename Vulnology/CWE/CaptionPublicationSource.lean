import Vulnology.Theories.Material
import Vulnology.CWE.GenerativeOutputValidation
import Vulnology.CWE.CaptionReplay
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceJsonObservation

namespace CWE.GenerativeOutputBoundary.Caption

structure Decision where
  topK : Nat
  prompt : String
  generated : String
  accepted : Bool
  deriving Lean.FromJson

structure Call extends Decision where
  published : Option (Option String)

instance : Lean.FromJson Call where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← SourceJson.observedField json "published"⟩

structure ContentPolicy where
  prompt : String
  permitted : List String
  deriving Lean.FromJson

structure Receipt where
  format : String
  source_sha256 : String
  python_sha256 : String
  producerRevision : String
  producerReportRevision : String
  callerRules : List ContentPolicy
  calls : List Call
  deriving Lean.FromJson

structure Review where
  producer : CaptionReplay.Approval
  callerRevision : String
  reportRevision : String
  boundary : String
  notDirectlyControlled : Option Bool
  topK : Option Nat
  occurrence : Option Nat
  contentPolicy : Option (List ContentPolicy)
  deriving Lean.FromJson

structure Materials where
  receipt : Receipt
  producerSource : String
  producer : CaptionReplay.Report
  producerRevision : String
  producerReportRevision : String

inductive Error where
  | producer (reason : CaptionReplay.Error)
  | wrongCaller | wrongReceipt | wrongProducer | wrongBoundary | unknownControl
  | incompleteTrace | differentEmission | differentRules | differentDecision | missingPublication | differentPublication
  | unknownOccurrence | outsideRun | unknownPolicy | differentPolicy
  deriving DecidableEq

/-- The replay admits the caller's single-line dictionary of singleton caption tuples. -/
def tableEntry (r : ContentPolicy) : Option String := do
  let [caption] := r.permitted | none
  let literal := fun (s : String) => !s.isEmpty && s.toList.all (fun c => c.isLower || c == ' ')
  if !(literal r.prompt && literal caption) then none
  else some ("\"" ++ r.prompt ++ "\": (\"" ++ caption ++ "\",)")

def inspect (m : Materials) (source sr rr : String) (a : Review) : Except Error Assessment := do
  let r := m.receipt
  if r.format != "witness-python-caption-publication/1" || source.isEmpty ||
      !CaptionReplay.revision sr a.callerRevision || sr != r.source_sha256 then throw .wrongCaller
  if !CaptionReplay.revision rr a.reportRevision || r.python_sha256 != a.producer.interpreter then throw .wrongReceipt
  if r.producerRevision != m.producerRevision || r.producerReportRevision != m.producerReportRevision then
    throw .wrongProducer
  if a.boundary != "publish_caption:return" then throw .wrongBoundary
  let uncontrolled ← CheckedInput.require .unknownControl a.notDirectlyControlled
  let trace ← (CaptionReplay.checkedOutputs m.producer m.producerSource m.producerRevision
    m.producerReportRevision a.producer a.topK).mapError Error.producer
  let n := trace.outputs.length
  if (r.calls.map fun c => c.topK) != List.replicate n 1 ++ List.replicate n 2 then throw .incompleteTrace
  let selected := r.calls.filter fun c => c.topK == trace.topK
  if (selected.map fun c => (c.prompt,c.generated)) != trace.outputs then throw .differentEmission
  let entries ← CheckedInput.require .differentRules (r.callerRules.mapM tableEntry)
  let header := "APPROVED = {" ++ String.intercalate ", " entries ++ "}\n"
  if r.callerRules.map ContentPolicy.prompt != trace.rows.map CaptionReplay.Row.prompt ||
      !header.toList.isPrefixOf source.toList then throw .differentRules
  for c in selected do
    let entry ← CheckedInput.lookupUnique .differentRules .differentRules c.prompt
      (r.callerRules.map fun row => (row.prompt,row.permitted))
    if c.accepted != entry.contains c.generated then throw .differentDecision
    let published ← CheckedInput.require .missingPublication c.published
    if published != (if c.accepted then some c.generated else none) then throw .differentPublication
  let index ← CheckedInput.require .unknownOccurrence a.occurrence
  let call ← CheckedInput.require .outsideRun selected[index]?
  let policy ← CheckedInput.require .unknownPolicy a.contentPolicy
  if policy.map ContentPolicy.prompt != trace.rows.map CaptionReplay.Row.prompt then throw .differentPolicy
  let allowed ← CheckedInput.lookupUnique .differentPolicy .differentPolicy call.prompt
    (policy.map fun p => (p.prompt,p.permitted))
  return ⟨uncontrolled, true, some call.accepted, allowed.contains call.generated, call.published.join.isSome⟩

def rule : SourceInspection.Rule Materials Review Error Assessment where
  inspect := inspect
  meaning a := ImproperValidationOfGenerativeOutput a.model ()
  decideMeaning a := decidable_of_iff _ a.finding_iff.symm

end CWE.GenerativeOutputBoundary.Caption
