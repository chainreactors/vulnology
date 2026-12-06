import Vulnology.Theories.Material
import Vulnology.CWE.MultibyteStringLength
import Vulnology.CWE.StringParameterExpression
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.StringLengthExpression

namespace CWE.StringLengthSource

open UnicodeStringLength

abbrev Input := SourcePolicy.Invocation

structure Approval where
  scope : SourcePolicy.Scope
  usage : String
  report : Report
  required : Option String
  deriving Lean.FromJson

/-- The host records the actual primitive parameter and the return value from
this occurrence. A scalar rendering alone cannot establish its native units. -/
structure Environment where
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  expression : SourceByteSpan
  binding : Option Nat
  text : Option String
  nativeUnits : Option (List Nat)
  returnedLength : Option Nat
  deriving Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | missingApproval | missingEnvironment | wrongApprovalScope | wrongEnvironmentScope
  | emptyUsage | differentUsage | differentReport | differentOccurrence | differentExpression
  | missingUnit | unsupportedUnit | missingBinding | differentBinding
  | missingText | missingNativeUnits | inconsistentEncoding | missingReturn | inconsistentReturn
  deriving DecidableEq

def inspect (report : Report) (input : Input) (approval : Option Approval) (environment : Option Environment) :
    Except Failure Observation := do
  let operation ← (report.read input.toScope input.source).mapError Failure.source
  let policy ← CheckedInput.require .missingApproval approval
  let observed ← CheckedInput.require .missingEnvironment environment
  if policy.scope != input.toScope then throw .wrongApprovalScope
  if observed.scope != input.toScope then throw .wrongEnvironmentScope
  if input.usage.isEmpty then throw .emptyUsage
  if policy.usage != input.usage || observed.usage != input.usage then throw .differentUsage
  if policy.report != report then throw .differentReport
  if observed.occurrence != input.occurrence then throw .differentOccurrence
  if observed.expression != report.expression then throw .differentExpression
  let spelling ← CheckedInput.require .missingUnit policy.required
  let required ← CheckedInput.require .unsupportedUnit ((Lean.fromJson? (.str spelling) : Except String UnitOfLength).toOption)
  let binding ← CheckedInput.require .missingBinding observed.binding
  if binding != operation.binding then throw .differentBinding
  let text ← CheckedInput.require .missingText observed.text
  let units ← CheckedInput.require .missingNativeUnits observed.nativeUnits
  if operation.encoding.units text != units then throw .inconsistentEncoding
  let result ← CheckedInput.require .missingReturn observed.returnedLength
  if result != operation.unit.measure text then throw .inconsistentReturn
  return ⟨text, result, required⟩

def assess (report : Report) (input : Input) (approval : Option Approval) (environment : Option Environment) :=
  (inspect report input approval environment).map Observation.violated

def execute (report : Report) (input : Input) (approval : Option Approval) (environment : Option Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

/-- The source boundary observes a return. The length verdict is independent
of which downstream consumers, if any, a separate observer establishes. -/
theorem occurrence_iff (o : Observation) : o.violated = true ↔
    ∀ used, IncorrectMultibyteStringLength (o.model used) () :=
  ⟨fun h used => (o.violated_iff used).mp h,
    fun h => (o.violated_iff _).mpr (h (fun _ _ => False))⟩

theorem positive_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔ ∃ o, inspect report input approval environment = .ok o ∧
      ∀ used, IncorrectMultibyteStringLength (o.model used) () :=
  CheckedAssessment.positive_iff _ _ _ occurrence_iff

theorem negative_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔ ∃ o, inspect report input approval environment = .ok o ∧
      ¬ (∀ used, IncorrectMultibyteStringLength (o.model used) ()) :=
  CheckedAssessment.negative_iff _ _ _ occurrence_iff

end CWE.StringLengthSource
