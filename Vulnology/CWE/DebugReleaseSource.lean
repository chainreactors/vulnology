import Vulnology.Theories.Material
import Vulnology.CWE.ActiveDebugCode
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.DebugRelease.Source

open PythonSource.FunctionReceipt

structure Trial where
  selected : Bool
  counts : List Nat
  returned : Nat
  deriving Lean.FromJson

structure Receipt extends Header where
  gated : Bool
  site : Nat
  configured : Bool
  artifactRevision : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  edition : String
  artifactRevision : String
  released : Option Bool
  site : Nat
  debugging : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | invalidSource | differentArtifact
  | invalidEdition | unknownRelease | wrongSite | unknownPurpose | invalidTrials | unknownActivity
  deriving DecidableEq

/-- Delivered source and its byte digest are independent mapping materials. -/
structure Input where
  receipt : Receipt
  delivered : String
  artifactDigest : String

def rule : SourceInspection.Rule Input Review Error (DebugRelease Nat) where
  inspect input source sr rr review := do
    let r := input.receipt
    (r.toHeader.check "witness-python-debug-release/1" source sr rr review.toApproval).mapError Error.header
    let [sample, emit] := r.parameters | throw .invalidSource
    if (r.entry :: r.parameters).contains "COUNTER_ENABLED" || r.parameters.contains r.entry then throw .invalidSource
    let condition := (if r.gated then "COUNTER_ENABLED and " else "") ++ sample
    let head := "def " ++ r.entry ++ "(" ++ sample ++ ", " ++ emit ++ "):\n    if " ++ condition ++ ":\n        "
    if source != head ++ emit ++ "(1)\n    return 7\n" || r.site != head.utf8ByteSize then throw .invalidSource
    if !SourceDigest.isSha256 input.artifactDigest || input.artifactDigest != r.artifactRevision ||
        input.artifactDigest != review.artifactRevision ||
        input.delivered != "COUNTER_ENABLED = " ++ (if r.configured then "True" else "False") ++ "\n\n" ++ source then
      throw .differentArtifact
    if review.edition.toList.all Char.isWhitespace then throw .invalidEdition
    let released ← CheckedInput.require .unknownRelease review.released
    if review.site != r.site then throw .wrongSite
    let debugging ← CheckedInput.require .unknownPurpose review.debugging
    let inputs := r.trials.map Trial.selected
    if inputs != [false] && inputs != [false, true] then throw .invalidTrials
    for t in r.trials do
      if t.returned != 7 || t.counts != (if t.selected && (!r.gated || r.configured) then [1] else []) then
        throw .invalidTrials
    let active := r.trials.any (fun t => !t.counts.isEmpty)
    if released && debugging && !r.gated && !active then throw .unknownActivity
    return ⟨released, [⟨r.site, debugging, r.gated && r.configured, active⟩]⟩
  meaning := ActiveDebugCode
  decideMeaning _ := inferInstance

end CWE.DebugRelease.Source
