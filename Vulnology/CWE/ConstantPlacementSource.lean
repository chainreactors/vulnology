import Vulnology.Theories.Material
import Vulnology.CWE.CWE1107SymbolicConstantPlacement
import Vulnology.CWE.DataInitializerReport
import Vulnology.Theories.CheckedAssessment

namespace CWE.ConstantPlacementSource

open DataInitializerSource (Report Value)

structure Zones where
  definition : Nat
  centralized : List SourceByteSpan
  isolated : List SourceByteSpan
  deriving Lean.FromJson

structure Approval where
  reportSha256 : String
  zones : Option Zones
  deriving Lean.FromJson

inductive Failure where
  | report (reason : DataInitializerSource.Error)
  | missingApproval | differentReport | missingZones | unexpectedZones | wrongDefinition
  | invalidRegion (span : SourceByteSpan)
  deriving DecidableEq

abbrev Placement := ConstantPlacement Nat Value Nat SourceByteSpan

structure Evidence where
  placement : Placement
  centralized : List SourceByteSpan
  isolated : List SourceByteSpan

private def contains (zones : List SourceByteSpan) (definition : SourceByteSpan) : Bool :=
  zones.any fun zone => SourceOperands.contained zone definition

abbrev Evidence.meaning (e : Evidence) : Prop :=
  InsufficientIsolationOfSymbolicConstantDefinitions e.placement (contains e.centralized) (contains e.isolated)

def inspect (report : Report) (scope : SourcePolicy.Scope) (source digest : String)
    (approval : Option Approval) : Except Failure Evidence := do
  let a ← CheckedInput.require .missingApproval approval
  if a.reportSha256 != digest then throw .differentReport
  let o ← (report.read scope source report.«local».site).mapError Failure.report
  match report.constant with
  | none =>
    if a.zones.isSome then throw .unexpectedZones
    return ⟨⟨o.toUse, none⟩, [], []⟩
  | some c =>
    let z ← CheckedInput.require .missingZones a.zones
    if c.site != z.definition then throw .wrongDefinition
    for region in z.centralized ++ z.isolated do
      let _ ← (SourceOperands.readSpan source region).mapError fun _ => Failure.invalidRegion region
    return ⟨⟨o.toUse, some (c.site, c.statement)⟩, z.centralized, z.isolated⟩

def assess (report scope source digest approval) :=
  (inspect report scope source digest approval).map fun e => decide e.meaning

theorem positive_iff (report scope source digest approval) :
    assess report scope source digest approval = .ok true ↔
      ∃ e, inspect report scope source digest approval = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (report scope source digest approval) :
    assess report scope source digest approval = .ok false ↔
      ∃ e, inspect report scope source digest approval = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (report scope source digest approval reason) :
    assess report scope source digest approval = .error reason ↔
      inspect report scope source digest approval = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ConstantPlacementSource
