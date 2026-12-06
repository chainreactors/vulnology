import Vulnology.Theories.Material
import Vulnology.CWE.ProtectionEconomy
import Vulnology.CWE.PrivacyPreviewReceipt

namespace CWE.ProtectionDesign.Preview

open UI.Preview (Receipt)

structure Policy where
  currentReport : String
  alternateReport : String
  control : String
  inputs : Option (List String)
  fields : Option (List (String × String))
  feasibleAlternative : Option Bool
  metric : Option String
  deriving Lean.FromJson

inductive Error where
  | receipt (reason : UI.Preview.ReceiptError) | differentBrowser | differentSource
  | missingDesignScope | differentInputs | differentField | unknownMetric | missingFeasibility | missingGoal
  deriving DecidableEq

/-- Under the independently reviewed goal, checking an input must hide its own
protected field and leaving it unchecked must keep that field available, for
every combination of the other inputs. -/
private def meets (r : UI.Preview.Report) (goals : List (String × String)) : Except Error Bool := do
  let obligations ← goals.mapM fun (input, field) => do
    let bit ← CheckedInput.require .differentInputs (r.inputs.idxOf? input)
    if !(r.paragraphs.map (·.id)).contains field then throw .differentField
    return r.states.zipIdx.all fun (visible, mask) => visible.contains field == !mask.testBit bit
  return obligations.all id

structure Comparison where
  security : Bool
  feasible : Bool
  adequate : Bool
  usedCost : Nat
  alternateCost : Nat

/-- The design domain of this comparison is the reviewed deployed and alternative
implementation. Conclusions about other candidate designs require their evidence. -/
abbrev Comparison.model (e : Comparison) : MechanismChoice Unit Bool Unit where
  usedFor _ design _ := design = false ∧ e.security = true
  feasible _ design := design = true ∧ e.feasible = true
  meets _ design _ := design = true ∧ e.adequate = true
  simpler _ a b := a = true ∧ b = false ∧ e.alternateCost < e.usedCost

def Comparison.finding (e : Comparison) := UnnecessaryComplexityInProtectionMechanism e.model () false ()
instance (e : Comparison) : Decidable e.finding := by
  dsimp [Comparison.finding, UnnecessaryComplexityInProtectionMechanism, Comparison.model]
  infer_instance

def inspect (current alternative : Receipt) (p : Policy) : Except Error Comparison := do
  let actual ← (current.interaction p.currentReport p.control).mapError Error.receipt
  let other ← (alternative.interaction p.alternateReport p.control).mapError Error.receipt
  if current.report.browser != alternative.report.browser then throw .differentBrowser
  if current.sourceRevision == alternative.sourceRevision then throw .differentSource
  if actual.occurrence.target != other.occurrence.target then throw .differentField
  let inputs ← CheckedInput.require .missingDesignScope p.inputs
  if inputs != current.report.inputs || inputs != alternative.report.inputs then throw .differentInputs
  let goals ← CheckedInput.require .missingGoal p.fields
  if goals.isEmpty || !goals.Nodup then throw .missingGoal
  for (_, field) in goals do
    if !current.release.fields.contains field || !alternative.release.fields.contains field then throw .differentField
  if !goals.any (fun g => g.2 == actual.occurrence.target) then throw .missingGoal
  let metric ← CheckedInput.require .unknownMetric p.metric
  if metric != "public privacy-label bindings" then throw .unknownMetric
  let feasible ← CheckedInput.require .missingFeasibility p.feasibleAlternative
  let adequate ← meets alternative.report goals
  -- Both complete source documents and their browser receipts describe the same reviewed deployment goal.
  return ⟨actual.security && other.security, feasible, adequate, current.report.labels.length, alternative.report.labels.length⟩

def assess (current alternative p) := (inspect current alternative p).map fun e => decide e.finding

theorem positive_iff (current alternative p) : assess current alternative p = .ok true ↔
    ∃ e, inspect current alternative p = .ok e ∧ e.finding := CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)
theorem negative_iff (current alternative p) : assess current alternative p = .ok false ↔
    ∃ e, inspect current alternative p = .ok e ∧ ¬ e.finding := CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)
theorem error_iff (current alternative p err) : assess current alternative p = .error err ↔
    inspect current alternative p = .error err := CheckedAssessment.error_iff _ _ _

end CWE.ProtectionDesign.Preview
