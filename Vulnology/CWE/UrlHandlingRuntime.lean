import Vulnology.CWE.UrlInputHandlingModel
import Vulnology.CWE.UrlDecodingRuntime

/-! A received byte component is handled under one independently approved URL
dialect. The complete expected behavior is one certified decoding pass, including
explicit malformed-input rejection. Actual implementations may omit decoding,
secondPass it, choose the wrong dialect, or reject every input. Their returned bytes
and the full actual decoder prefix are separate observations. -/
namespace CWE.UrlHandlingRuntime

open UrlByteCodec

inductive Plan where
  | single (dialect : Dialect) | repeated (dialect : Dialect) | omit | reject
  deriving DecidableEq

inductive Failure where
  | unknownInput | policyDenied | codec (reason : UrlByteCodec.Failure)
  | execution (index : Nat) (reason : UrlDecodingRuntime.Failure) | missingOutput
  deriving DecidableEq

inductive Outcome where
  | value (bytes : List Nat) | error (reason : Failure)
  deriving DecidableEq

structure Request where
  occurrence : Nat
  bytes : Option (List Nat)
  deriving DecidableEq

structure Output where
  outcome : Outcome
  decoding : Option UrlDecodingRuntime.Execution
  deriving DecidableEq

def outcomeOfCodec : Result → Outcome
  | .ok output => .value output
  | .error reason => .error (.codec reason)

def approvedOutcome (dialect : Dialect) : Option (List Nat) → Outcome
  | none => .error .unknownInput
  | some input => outcomeOfCodec (decode dialect input)

def commands (dialect : Dialect) (secondPass : Bool) : List UrlDecodingRuntime.Command :=
  let first := ⟨.original 0, 0, some dialect⟩
  if secondPass then [first, ⟨.decoded 0, 0, some dialect⟩] else [first]

def outcomeOfExecution (execution : UrlDecodingRuntime.Execution) : Outcome :=
  match execution.failure with
  | some (_, .codec reason) => .error (.codec reason)
  | some (index, reason) => .error (.execution index reason)
  | none => match execution.events.getLast? with
    | none => .error .missingOutput
    | some event => .value event.output

def decodeInput (dialect : Dialect) (secondPass : Bool) (bytes : List Nat) : Output :=
  let execution := UrlDecodingRuntime.run (commands dialect secondPass) (some [⟨0, bytes⟩])
  ⟨outcomeOfExecution execution, some execution⟩

def evaluate (plan : Plan) (request : Request) : Output :=
  match request.bytes with
  | none => ⟨.error .unknownInput, none⟩
  | some bytes => match plan with
    | .single dialect => decodeInput dialect false bytes
    | .repeated dialect => decodeInput dialect true bytes
    | .omit => ⟨.value bytes, none⟩
    | .reject => ⟨.error .policyDenied, none⟩

def isHex (byte : Nat) : Bool :=
  (48 ≤ byte && byte ≤ 57) || (65 ≤ byte && byte ≤ 70) || (97 ≤ byte && byte ≤ 102)

def encoded : List Nat → Bool
  | [] => false
  | byte :: rest =>
    (match rest with
      | high :: low :: _ => byte == 37 && isHex high && isHex low
      | _ => false) || encoded rest

def model (approvedDialect : Dialect) (operation : Request → Output) :
    UrlInputHandling Request (Option (List Nat)) Output where
  calculation := {
    inScope := fun _ => True
    produced := fun request output => output = operation request
    correct := fun request output => output.outcome = approvedOutcome approvedDialect request.bytes
    consumed := fun _ _ _ => False }
  source := Request.bytes
  received := fun request source => source = request.bytes ∧ source.isSome = true
  urlEncoded := fun source => ∃ bytes, source = some bytes ∧ encoded bytes = true

inductive Summary where
  | value (decodingCount : Nat) | error (reason : Failure)
  deriving DecidableEq

def summarize (output : Output) : Summary :=
  match output.outcome with
  | .error reason => .error reason
  | .value _ => match output.decoding with
    | none => .value 0
    | some execution => .value execution.events.length

abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Output) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

theorem single_outcome (dialect request) :
    (evaluate (.single dialect) request).outcome = approvedOutcome dialect request.bytes := by
  cases known : request.bytes with
  | none => simp [evaluate, approvedOutcome, known]
  | some bytes =>
    cases actual : decode dialect bytes with
    | error reason =>
      simp [evaluate, known, decodeInput, commands, UrlDecodingRuntime.run,
        UrlDecodingRuntime.sequence, UrlDecodingRuntime.step, UrlDecodingRuntime.resolve,
        actual, outcomeOfExecution, approvedOutcome, outcomeOfCodec]
    | ok output =>
      simp [evaluate, known, decodeInput, commands, UrlDecodingRuntime.run,
        UrlDecodingRuntime.sequence, UrlDecodingRuntime.step, UrlDecodingRuntime.resolve,
        actual, outcomeOfExecution, approvedOutcome, outcomeOfCodec]

theorem single_correct_no_177 (dialect request) :
    ¬ ImproperHandlingOfUrlEncoding (model dialect (evaluate (.single dialect))) request := by
  apply correctUrlHandling_excludes_177
  intro behavior actual
  change behavior = evaluate (.single dialect) request at actual
  subst behavior
  exact single_outcome dialect request

theorem unknown_input_no_177 (dialect operation occurrence) :
    ¬ ImproperHandlingOfUrlEncoding (model dialect operation) ⟨occurrence, none⟩ := by
  rintro ⟨_, received, _⟩
  simp [model] at received

end CWE.UrlHandlingRuntime
