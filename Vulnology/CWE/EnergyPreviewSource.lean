import Vulnology.Theories.Material
import Vulnology.CWE.PowerConsumptionWindow
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedAssessment

namespace CWE.PowerRestriction.Python

open PythonSource.FunctionReceipt

structure Sites where
  start : Nat
  loop : Nat
  lookup : Nat
  guard : Nat
  skip : Nat
  paint : Nat
  charge : Nat
  done : Nat
  deriving Lean.FromJson

structure Completion where
  site : Nat
  kind : Nat
  before : Nat
  after : Nat
  deriving Lean.FromJson, BEq

structure Report extends Header where
  sites : Sites
  items : List Nat
  estimates : List Nat
  budget : Nat
  enforce : Bool
  completed : List Completion
  trace : List Nat
  booked : Nat
  canvas : String
  deriving Lean.FromJson

structure Calibration where
  format : String
  sourceRevision : String
  scope : String
  operationSite : Nat
  unit : String
  complete : Option Bool
  base : Option EnergyBand
  charges : Option (List (Nat × EnergyBand))
  deriving Lean.FromJson

structure Supply where
  limited : Bool
  automatic : Bool
  maxEnergy : Option Nat
  deriving Lean.FromJson

structure Billing where
  restricted : Bool
  rate : Option Nat
  allowance : Option Nat
  deriving Lean.FromJson

structure Review extends Approval where
  context : String
  calibrationRevision : String
  operationSite : Nat
  supply : Option Supply
  billing : Option Billing
  requiresMechanism : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | wrongCalibrationFormat | differentSource | differentCalibration | differentContext
  | unknownSite | invalidSource | unsupportedWork | differentTrace | differentWork | differentLedger
  | unknownSupply | invalidSupplyLimit | unknownBilling | invalidTariff | missingMechanismPolicy
  | unknownAttribution | incompleteAttribution | unknownBase | missingCharges | unknownCharge (kind : Nat)
  | duplicateCharge (kind : Nat) | unexpectedCharges | invalidBand | uncertainBound
  deriving DecidableEq

private def Report.matchesSource (r : Report) (source : String) : Bool :=
  let s := r.sites
  let lines : List (Option Nat × String × String) := [(some s.start, "    ", "booked = 0"), (some s.loop, "    ", "for kind in items:"),
    (some s.lookup, "        ", "cost = estimates[kind]"), (some s.guard, "        ", "if enforce and booked + cost > budget:"),
    (some s.skip, "            ", "continue"), (some s.paint, "        ", "paint(kind)"),
    (some s.charge, "        ", "booked += cost"), (some s.done, "    ", "return booked")]
  r.bodySite == s.start && r.toHeader.matchesStatements source ["items","estimates","budget","enforce","paint"] lines

private def Report.checkWork (r : Report) : Except Error Unit := do
  let s := r.sites
  let [first, second] := r.estimates | throw .unsupportedWork
  if first > 16 || second > 16 || r.budget > 64 || r.items.length > 4 then throw .unsupportedWork
  let mut booked := 0
  let mut position := 0
  let mut canvas := ""
  let mut completions := []
  let mut trace := [s.start]
  for kind in r.items do
    if kind > 1 then throw .unsupportedWork
    let cost := if kind == 0 then first else second
    trace := trace ++ [s.loop, s.lookup, s.guard]
    if r.enforce && booked + cost > r.budget then
      trace := trace ++ [s.skip]
    else
      trace := trace ++ [s.paint, s.charge]
      let length := if kind == 0 then 1 else 2
      completions := completions ++ [⟨s.paint, kind, position, position + length⟩]
      canvas := canvas ++ (if kind == 0 then "A" else "BC")
      position := position + length
      booked := booked + cost
  if r.trace != trace ++ [s.loop, s.done] then throw .differentTrace
  if r.completed != completions || r.canvas != canvas then throw .differentWork
  if r.booked != booked then throw .differentLedger

private def Billing.tariff (b : Billing) : Except Error (Option Tariff) :=
  match b.restricted, b.rate, b.allowance with
  | false, none, none => .ok none
  | true, some (n + 1), some cap => .ok (some ⟨n + 1, cap⟩)
  | _, _, _ => .error .invalidTariff

private def Calibration.total (c : Calibration) (work : List Completion) : Except Error EnergyBand := do
  if !(← CheckedInput.require .unknownAttribution c.complete) then throw .incompleteAttribution
  let base ← CheckedInput.require .unknownBase c.base
  let rows ← CheckedInput.require .missingCharges c.charges
  let charge k := CheckedInput.lookupUnique (.unknownCharge k) (.duplicateCharge k) k rows
  let a ← charge 0
  let b ← charge 1
  if rows.length != 2 then throw .unexpectedCharges
  if [base,a,b].any (fun r => r.high < r.low) then throw .invalidBand
  return work.foldl (fun (sum : EnergyBand) op =>
    let tick := if op.kind == 0 then a else b
    ⟨sum.low + tick.low, sum.high + tick.high⟩) base

def inspect (r : Report) (source sr rr : String) (c : Calibration) (cr : String) (a : Review) : Except Error WindowEvidence := do
  (r.toHeader.check "witness-python-energy-preview/1" source sr rr a.toApproval).mapError Error.header
  if c.format != "witness-software-energy-calibration/1" then throw .wrongCalibrationFormat
  if c.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 cr || a.calibrationRevision != cr then throw .differentCalibration
  if a.context.isEmpty || c.scope != a.context || c.unit != "mJ" then throw .differentContext
  if a.operationSite != r.sites.paint || c.operationSite != r.sites.paint then throw .unknownSite
  if !r.matchesSource source then throw .invalidSource
  r.checkWork
  let supply ← CheckedInput.require .unknownSupply a.supply
  if (supply.limited && !supply.automatic) != supply.maxEnergy.isSome then throw .invalidSupplyLimit
  let billing ← CheckedInput.require .unknownBilling a.billing
  let tariff ← billing.tariff
  let required ← CheckedInput.require .missingMechanismPolicy a.requiresMechanism
  let w : Window := ⟨supply.limited, supply.automatic, supply.maxEnergy, tariff, required, r.enforce⟩
  let band ← c.total r.completed
  if ordered : band.low ≤ band.high then
    if agreement : w.bad band.low = w.bad band.high then return ⟨w, band, ordered, agreement⟩
    else throw .uncertainBound
  else throw .invalidBand

def assess (r source sr rr c cr a) := (inspect r source sr rr c cr a).map fun e => e.window.bad e.band.low

theorem positive_iff (r source sr rr c cr a) : assess r source sr rr c cr a = .ok true ↔
    ∃ e, inspect r source sr rr c cr a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ WindowEvidence.correct

theorem negative_iff (r source sr rr c cr a) : assess r source sr rr c cr a = .ok false ↔
    ∃ e, inspect r source sr rr c cr a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ WindowEvidence.correct

theorem error_iff (r source sr rr c cr a reason) : assess r source sr rr c cr a = .error reason ↔
    inspect r source sr rr c cr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.PowerRestriction.Python
