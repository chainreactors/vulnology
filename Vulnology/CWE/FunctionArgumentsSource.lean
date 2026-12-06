import Vulnology.Theories.Material
import Vulnology.Theories.DirectCallSource
import Vulnology.CWE.ArgumentOrderProtocol
import Vulnology.CWE.FunctionArgumentsAssessment
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.FunctionArgumentsSource

open FunctionArgumentsProtocol

abbrev Input := SourcePolicy.Invocation

structure Binding where
  site : Nat
  reference : Variable
  deriving DecidableEq, Lean.FromJson

/-- The independently approved contract and role interpretation belong to the
same complete caller/callee declarations, call site and selected source use. -/
structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  caller : DirectCallSource.Function
  callee : DirectCallSource.Function
  call : SourceByteSpan
  bindings : List Binding
  target : Callee
  signature : Signature
  integerBits : Option Nat
  observation : String
  deriving DecidableEq, Lean.FromJson

structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  entered : Option Bool
  request : Option Request
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : DirectCallSource.Error)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat
  | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentCaller | differentCallee | differentCall
  | differentOccurrence | differentRequestOccurrence
  | wrongBindings | aliasedBindings | unknownBinding (site : Nat)
  | wrongSignature | unsupportedLanguage | unknownIntegerWidth | unsupportedIntegerWidth
  | unsupportedObservation | unknownEntry | callerNotEntered | incompleteInvocation
  | parameterTypeMismatch (site : Nat) | unsupportedNumericValue (site : Nat)
  | execution (reason : FunctionArgumentsProtocol.Failure)
  | unexpectedEvaluation
  deriving DecidableEq

def sourceTag : DirectCallSource.ValueType → Tag
  | .integer | .number => .numeric
  | .boolean => .boolean

def integerLimit (language : String) (bits : Option Nat) : Except Failure Nat :=
  match language with
  | "typescript" =>
    if bits.isSome then .error .unsupportedIntegerWidth else .ok 9007199254740991
  | "go" => match bits with
    | none => .error .unknownIntegerWidth
    | some 32 => .ok 2147483647
    | some 64 => .ok 9223372036854775807
    | some _ => .error .unsupportedIntegerWidth
  | _ => .error .unsupportedLanguage

def checkValue (site limit : Nat) (expected : DirectCallSource.ValueType) (value : Value) : Except Failure Unit := do
  let actual ← CheckedInput.require (.execution .missingType) (runtimeType value)
  if actual != sourceTag expected then throw (.parameterTypeMismatch site)
  match value with
  | .number number => if number > limit then throw (.unsupportedNumericValue site) else pure ()
  | .flag _ => pure ()
  | .opaque => throw (.execution .missingType)

def Approval.read (approval : Approval) (input : Input) (source : DirectCallSource.Evidence) : Except Failure Nat := do
  if approval.format != "witness-call-arguments-approval/1" then throw .wrongApprovalFormat
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.caller != source.report.caller then throw .differentCaller
  if approval.callee != source.report.callee then throw .differentCallee
  if approval.call != source.report.call then throw .differentCall
  if approval.observation != "call-entry-arguments/1" then throw .unsupportedObservation
  if approval.bindings.map Binding.site != source.report.caller.parameters.map SourceDeclaration.Parameter.site then throw .wrongBindings
  if approval.bindings.length != source.callerTypes.length then throw .wrongBindings
  if !(approval.bindings.map Binding.reference).Nodup then throw .aliasedBindings
  if !approval.signature.optional.isEmpty || approval.signature.variadic.isSome ||
      approval.signature.required.map Slot.types != source.calleeTypes.map (fun type => [sourceTag type]) then
    throw .wrongSignature
  integerLimit input.language approval.integerBits

def Environment.read (environment : Environment) (input : Input) : Except Failure Request := do
  if environment.format != "witness-call-arguments-environment/1" then throw .wrongEnvironmentFormat
  if environment.scope != input.toScope then throw .wrongEnvironmentScope
  if environment.usage != input.usage then throw .differentUsage
  if environment.occurrence != input.occurrence then throw .differentOccurrence
  let entered ← CheckedInput.require .unknownEntry environment.entered
  if !entered then throw .callerNotEntered
  let request ← CheckedInput.require (.execution .missingRequest) environment.request
  if request.occurrence != input.occurrence then throw .differentRequestOccurrence
  return request

def expression (bindings : List Binding) : DirectCallSource.Term → Except Failure Expression
  | .number value => .ok (.literal (.number value))
  | .boolean value => .ok (.literal (.flag value))
  | .parameter site => do
    let binding ← CheckedInput.require (.unknownBinding site) (bindings.find? (fun binding => binding.site == site))
    return .variable (some binding.reference)

structure Prepared where
  source : DirectCallSource.Evidence
  approval : Approval
  request : Request
  expressions : List Expression
  limit : Nat

def Prepared.registry (prepared : Prepared) : Registry := fun callee =>
  if callee = prepared.approval.target then some prepared.approval.signature else none

def Prepared.program (prepared : Prepared) : Program := .invoke prepared.approval.target prepared.expressions

def checkParameters (approval : Approval) (source : DirectCallSource.Evidence) (request : Request) (limit : Nat) : Except Failure Unit := do
  for (binding, type) in approval.bindings.zip source.callerTypes do
    let value ← CheckedInput.require (.execution (.missingVariable binding.reference)) (lookup request binding.reference)
    checkValue binding.site limit type value

def prepare (report : DirectCallSource.Report) (input : Input) (approval : Option Approval) (environment : Option Environment) :
    Except Failure Prepared := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  let limit ← approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  let request ← environment.read input
  checkParameters approval source request limit
  let expressions ← source.arguments.mapM (expression approval.bindings)
  return ⟨source, approval, request, expressions, limit⟩

structure Evidence where
  prepared : Prepared
  invocation : Invocation prepared.request
  actual : evaluate prepared.registry prepared.program prepared.request = .called invocation

def inspect (report : DirectCallSource.Report) (input : Input) (approval : Option Approval) (environment : Option Environment) :
    Except Failure Evidence := do
  let prepared ← prepare report input approval environment
  match actual : evaluate prepared.registry prepared.program prepared.request with
  | .called invocation =>
    if invocation.arguments.length != prepared.source.report.arguments.length ||
        invocation.arguments.length != prepared.source.calleeTypes.length then throw .incompleteInvocation
    for ((argument, occurrence), type) in (invocation.arguments.zip prepared.source.report.arguments).zip prepared.source.calleeTypes do
      checkValue occurrence.span.start_byte prepared.limit type argument.value
    return ⟨prepared, invocation, actual⟩
  | .error reason => throw (.execution reason)
  | .returned _ | .textOnly => throw .unexpectedEvaluation

def Evidence.argumentsModel (evidence : Evidence) :=
  FunctionArgumentsProtocol.model evidence.prepared.registry evidence.prepared.program
    evidence.prepared.request evidence.invocation evidence.actual

def Evidence.orderModel (evidence : Evidence) :=
  ArgumentOrderProtocol.model evidence.prepared.registry evidence.prepared.program
    evidence.prepared.request evidence.invocation evidence.actual

/-- The source-specific integration inherits the existing CWE refinement;
both predicates concern the same actual call, approved contract and operands. -/
theorem Evidence.order_implies_arguments (evidence : Evidence)
    (wrong : FunctionCallWithIncorrectOrderOfArguments evidence.orderModel ()) :
    FunctionCallWithIncorrectlySpecifiedArguments evidence.argumentsModel () :=
  wrongOrder_implies_incorrectArguments (ArgumentOrderProtocol.refines _ _ _ _ _) wrong

theorem Evidence.actual_callee_and_operands (evidence : Evidence) :
    evidence.invocation.callee = evidence.prepared.approval.target ∧
      evaluateArguments evidence.prepared.request evidence.prepared.expressions = .ok evidence.invocation.arguments :=
  invocation_retains_callee_and_evaluated_operands evidence.actual

theorem Evidence.same_approved_signature (evidence : Evidence) :
    evidence.prepared.registry evidence.invocation.callee = some evidence.prepared.approval.signature := by
  rw [evidence.actual_callee_and_operands.1]
  simp [Prepared.registry]

inductive Rule where
  | arguments | order
  | component (constraint : Component)
  deriving DecidableEq

def Rule.violated (rule : Rule) (evidence : Evidence) : Bool :=
  match rule with
  | .arguments => !wellSpecified evidence.prepared.registry evidence.invocation.callee evidence.invocation.arguments
  | .order => !ArgumentOrderProtocol.orderAllowed evidence.prepared.approval.signature evidence.invocation.arguments
  | .component constraint => !constraint.allowed evidence.prepared.approval.signature evidence.invocation.arguments

def Rule.meaning (rule : Rule) (evidence : Evidence) : Prop :=
  match rule with
  | .arguments => FunctionCallWithIncorrectlySpecifiedArguments evidence.argumentsModel ()
  | .order => FunctionCallWithIncorrectOrderOfArguments evidence.orderModel ()
  | .component constraint => constraint.meaning evidence.argumentsModel ()

theorem Rule.meaning_implies_arguments (rule : Rule) (evidence : Evidence)
    (wrong : rule.meaning evidence) :
    FunctionCallWithIncorrectlySpecifiedArguments evidence.argumentsModel () := by
  cases rule with
  | arguments => exact wrong
  | order => exact evidence.order_implies_arguments wrong
  | component constraint =>
    exact constraint.implies_arguments (FunctionArgumentsProtocol.refines _ _ _ _ _) wrong

theorem Rule.violated_iff (rule : Rule) (evidence : Evidence) : rule.violated evidence = true ↔ rule.meaning evidence := by
  cases rule with
  | arguments =>
    change (!wellSpecified _ _ _) = true ↔ FunctionCallWithIncorrectlySpecifiedArguments _ ()
    unfold Evidence.argumentsModel
    rw [FunctionArgumentsProtocol.incorrect_iff (program := evidence.prepared.program) (actual := evidence.actual)]
    simp
  | order =>
    change (!ArgumentOrderProtocol.orderAllowed _ _) = true ↔ FunctionCallWithIncorrectOrderOfArguments _ ()
    unfold Evidence.orderModel
    rw [ArgumentOrderProtocol.approved_order_iff (program := evidence.prepared.program)
      (actual := evidence.actual) evidence.same_approved_signature]
    simp
  | component constraint =>
    change (!constraint.allowed _ _) = true ↔ constraint.meaning _ ()
    unfold Evidence.argumentsModel
    rw [Component.approved_iff constraint (program := evidence.prepared.program)
      (actual := evidence.actual) evidence.same_approved_signature]
    simp

def assess (rule : Rule) (report : DirectCallSource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map rule.violated

def execute (rule : Rule) (report : DirectCallSource.Report) (input : Input) (approval : Option Approval) (environment : Option Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess rule report input approval environment) history

theorem positive_assessment_iff (rule report input approval environment) :
    assess rule report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ rule.meaning evidence :=
  CheckedAssessment.positive_iff _ _ _ rule.violated_iff

theorem negative_assessment_iff (rule report input approval environment) :
    assess rule report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ ¬ rule.meaning evidence :=
  CheckedAssessment.negative_iff _ _ _ rule.violated_iff

theorem assessment_preserves_exact_error (rule report input approval environment reason) :
    assess rule report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (rule report input approval environment history) :
    (execute rule report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess rule report input approval environment⟩] := rfl

end CWE.FunctionArgumentsSource
