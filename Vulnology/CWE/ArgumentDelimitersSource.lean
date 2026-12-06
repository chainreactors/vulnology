import VulnologyExamples.NeutralizationExamples
import Vulnology.Theories.Material
import Vulnology.CWE.ArgumentDelimiters
import Vulnology.CWE.NeutralizationModel
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ArgumentDelimiter.Python
open PythonSource.FunctionReceipt
open LiteralDelivery (Frame)
open NeutralizationExamples (Symbol quoted parse)

structure Selection where
  color : String
  grouped : Bool
  deriving DecidableEq, Lean.FromJson

structure Trial extends Selection where
  wire : String
  decoded : Frame
  groupingWire : String
  groupingDecoded : Frame
  deriving Lean.FromJson

structure Report extends Header where
  grammar : String
  receiver : String
  trials : List Trial
  deriving Lean.FromJson

structure Context extends Selection where
  receiver : String
  deriving DecidableEq, Lean.FromJson

structure Boundary extends Context where
  commandPurpose : Option Bool
  separateComponent : Option Bool
  anotherControlSphere : Option Bool
  deriving Lean.FromJson

structure Intent extends Context where
  grammar : String
  requested : Option Frame
  deriving Lean.FromJson

structure Review extends Approval where
  selected : Context
  boundary : Option Boundary
  intent : Option Intent
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | source | grammar | receiver | trialInventory
  | wire | interpretation | groupingWire | groupingInterpretation | unknownSelection
  | missingBoundary | differentBoundary | unknownPurpose | unknownComponent | unknownSphere
  | missingIntent | differentIntent | unknownIntent
  deriving DecidableEq

private def colors := ["sky blue", "pale green", "blue grey", "red", "light sky blue"]

private def line (color : String) (grouped : Bool) : String :=
  "swatch " ++ (if grouped then "\"" ++ color ++ "\"" else color) ++ " matte"

/-- Decode only the admitted color field using the shared argument grammar. Its
data symbols retain their original codepoints, including a grouped ASCII space. -/
private def operands (color : String) (grouped : Bool) : Frame :=
  let points := color.toList.map Char.toNat
  let symbols := if grouped then quoted points else points.map fun c =>
    if c = ' '.toNat then Symbol.separator else Symbol.literal c
  let arguments := (parse symbols).map (fun data => String.mk (data.map Char.ofNat))
  ⟨["swatch"], arguments ++ ["matte"]⟩

private def Trial.check (t : Trial) : Except Error Unit := do
  if t.wire != line t.color t.grouped then throw .wire
  if t.decoded != operands t.color t.grouped then throw .interpretation
  if t.groupingWire != line t.color true then throw .groupingWire
  if t.groupingDecoded != operands t.color true then throw .groupingInterpretation

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-python-swatch-line/1" source sr rr a.toApproval).mapError .header
  if !r.toHeader.matchesStatements source ["color", "grouped"] [
      (some r.bodySite, "    ", "if grouped:"),
      (none, "        ", "return 'swatch \"' + color + '\" matte'"),
      (none, "    ", "return 'swatch ' + color + ' matte'")] then throw .source
  if r.grammar != "palette fields (ASCII space, double-quoted group)" then throw .grammar
  if r.receiver != "palette-reader" || a.selected.receiver != r.receiver then throw .receiver
  let inventory := colors.flatMap (fun color => [Selection.mk color false, Selection.mk color true])
  if r.trials.map Trial.toSelection != inventory then throw .trialInventory
  r.trials.forM Trial.check
  let t ← CheckedInput.require .unknownSelection (r.trials.find? (fun v => v.toSelection == a.selected.toSelection))
  let b ← CheckedInput.require .missingBoundary a.boundary
  if b.toContext != a.selected then throw .differentBoundary
  let purpose ← CheckedInput.require .unknownPurpose b.commandPurpose
  let separate ← CheckedInput.require .unknownComponent b.separateComponent
  let sphere ← CheckedInput.require .unknownSphere b.anotherControlSphere
  let i ← CheckedInput.require .missingIntent a.intent
  if i.toContext != a.selected || i.grammar != r.grammar then throw .differentIntent
  let intended ← CheckedInput.require .unknownIntent i.requested
  return ⟨t.wire, some t.decoded, intended, some t.groupingDecoded, t.color.toList.contains ' ', purpose,
    separate, sphere, true, false⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.finding
  decideMeaning _ := inferInstance

end CWE.ArgumentDelimiter.Python
