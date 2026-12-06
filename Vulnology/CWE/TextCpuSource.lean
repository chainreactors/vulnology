import Vulnology.Theories.Material
import Vulnology.CWE.TextConstructionSource
import Vulnology.CWE.CpuComparison

namespace CWE.TextCPUSource

open TextConstructionSource (Report)

structure Workload where
  left : String
  right : String
  expected : String
  calls : Nat
  rounds : Nat
  deriving Lean.FromJson

structure Sample where
  function : String
  calls : Nat
  mismatches : Nat
  cpuNs : Option Nat
  deriving DecidableEq, Lean.FromJson

structure Receipt where
  format : String
  sourceRevision : String
  driverRevision : String
  workloadRevision : String
  goVersion : String
  os : String
  arch : String
  samples : List Sample
  deriving Lean.FromJson

/-- The approval fixes the two checked functions, complete workload, runner
and toolchain. The host binds each revision to its complete input bytes. -/
structure Approval where
  actual : Report
  alternative : Report
  driverRevision : String
  workloadRevision : String
  goVersion : String
  os : String
  arch : String
  deriving Lean.FromJson

structure Inputs where
  source : String
  actual : Report
  alternative : Report
  workload : Workload
  receipt : Receipt
  sourceRevision : String
  driverRevision : String
  workloadRevision : String

inductive Failure where
  | missingApproval | incompatibleMaterials | incompatibleHost | wrongFormat | sameFunction
  | actualSource (reason : TextConstructionSource.Failure)
  | alternativeSource (reason : TextConstructionSource.Failure)
  | wrongConstruction | invalidWorkload | incompleteRounds | differentFunction | incompleteCalls
  | mismatchedOutput | missingCost (reason : CPUComparison.Failure) | unresolvedInterval
  deriving DecidableEq

private def Sample.check (s : Sample) (name : String) (w : Workload) : Except Failure Unit := do
  if s.function != name then throw .differentFunction
  if s.calls != w.calls then throw .incompleteCalls
  if s.mismatches != 0 then throw .mismatchedOutput

structure Evidence where
  actual : Nat
  alternative : Nat

private def totalCPU (w : Workload) (actual alternative : String) (actualFirst : Bool) (total : Evidence) :
    List Sample → Except Failure Evidence
  | [] => .ok total
  | [_] => .error .incompleteRounds
  | first :: second :: rest => do
    let (base, other) := if actualFirst then (first, second) else (second, first)
    base.check actual w
    other.check alternative w
    let (x, y) ← (CPUComparison.measuredCosts base.cpuNs other.cpuNs).mapError Failure.missingCost
    if x == 0 || y == 0 then throw .unresolvedInterval
    totalCPU w actual alternative (!actualFirst) ⟨total.actual + x, total.alternative + y⟩ rest

def inspect (m : Inputs) (approval : Option Approval) : Except Failure Evidence := do
  let a ← CheckedInput.require .missingApproval approval
  let r := m.receipt
  if r.format != "witness-go-process-cpu/1" then throw .wrongFormat
  if r.sourceRevision != m.sourceRevision || r.driverRevision != m.driverRevision ||
      r.workloadRevision != m.workloadRevision || r.driverRevision != a.driverRevision ||
      r.workloadRevision != a.workloadRevision then throw .incompatibleMaterials
  if r.goVersion != a.goVersion || r.os != a.os || r.arch != a.arch then throw .incompatibleHost
  if a.actual.function == a.alternative.function then throw .sameFunction
  let actual ← (TextConstructionSource.inspect m.actual ⟨"go", m.sourceRevision, a.actual.function⟩ m.source
    (some a.actual)).mapError Failure.actualSource
  let alternative ← (TextConstructionSource.inspect m.alternative ⟨"go", m.sourceRevision, a.alternative.function⟩ m.source
    (some a.alternative)).mapError Failure.alternativeSource
  if actual != ⟨.concatenate, true⟩ || alternative != ⟨.reuse, true⟩ then throw .wrongConstruction
  let w := m.workload
  if w.calls = 0 || w.calls > 10000000 || w.rounds = 0 || w.rounds > 10 then throw .invalidWorkload
  if r.samples.length != 2 * w.rounds then throw .incompleteRounds
  totalCPU w a.actual.function a.alternative.function true ⟨0, 0⟩ r.samples

abbrev Evidence.model (e : Evidence) := CPUComputation.comparison true true true e.actual e.alternative

def Evidence.cheaper (e : Evidence) := decide (e.alternative < e.actual)

theorem Evidence.cheaper_iff (e : Evidence) : e.cheaper = true ↔ InefficientCPUComputation e.model () false := by
  simp [cheaper, model, CPUComputation.comparison_iff]

def assess (m a) := (inspect m a).map Evidence.cheaper

theorem positive_iff (m a) : assess m a = .ok true ↔
    ∃ e, inspect m a = .ok e ∧ InefficientCPUComputation e.model () false :=
  CheckedAssessment.positive_iff _ _ _ Evidence.cheaper_iff

theorem negative_iff (m a) : assess m a = .ok false ↔
    ∃ e, inspect m a = .ok e ∧ ¬ InefficientCPUComputation e.model () false :=
  CheckedAssessment.negative_iff _ _ _ Evidence.cheaper_iff

theorem error_iff (m a reason) : assess m a = .error reason ↔ inspect m a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.TextCPUSource
