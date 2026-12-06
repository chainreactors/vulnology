import Vulnology.CWE.ControlAuditRuntime

/-! Closed byte-regular AST language. Each derivative is structural over a
bounded state; all candidate scans share an explicit finite execution budget.
Limits produce errors with the complete partial trace, never a false match.
This is not a PCRE, JavaScript, Unicode, or complexity interpretation. -/
namespace CWE.RegularExpressionRuntime

def maxDepth : Nat := 8
def maxSourceNodes : Nat := 63
def maxStateNodes : Nat := 127
def maxInputBytes : Nat := 16
def maxBudget : Nat := 2048

inductive Regex where
  | zero | epsilon | literal (byte : Nat) | any
  | sequence (left right : Regex) | alternate (left right : Regex) | star (body : Regex)
  deriving DecidableEq

inductive Syntax where
  | zero | epsilon | literal (byte : Nat) | any
  | sequence (left right : Syntax) | alternate (left right : Syntax)
  | star (body : Syntax) | missingOperand | unsupported
  deriving DecidableEq

inductive CompileFailure where
  | depthLimit | nodeLimit | invalidLiteral | missingOperand | unsupportedSyntax
  deriving DecidableEq

def nodes : Regex → Nat
  | .sequence left right | .alternate left right => 1 + nodes left + nodes right
  | .star body => 1 + nodes body
  | _ => 1

def compileAt : Nat → Syntax → Except CompileFailure Regex
  | 0, _ => .error .depthLimit
  | _ + 1, .zero => .ok .zero
  | _ + 1, .epsilon => .ok .epsilon
  | _ + 1, .literal byte => if byte < 256 then .ok (.literal byte) else .error .invalidLiteral
  | _ + 1, .any => .ok .any
  | depth + 1, .sequence left right => do pure (.sequence (← compileAt depth left) (← compileAt depth right))
  | depth + 1, .alternate left right => do pure (.alternate (← compileAt depth left) (← compileAt depth right))
  | depth + 1, .star body => do pure (.star (← compileAt depth body))
  | _ + 1, .missingOperand => .error .missingOperand
  | _ + 1, .unsupported => .error .unsupportedSyntax

def compile (source : Syntax) : Except CompileFailure Regex := do
  let expression ← compileAt maxDepth source
  if nodes expression ≤ maxSourceNodes then pure expression else .error .nodeLimit

structure Flags where
  asciiInsensitive : Bool
  dotAll : Bool
  deriving DecidableEq

def plain : Flags := ⟨false,false⟩
def foldByte (byte : Nat) : Nat := if 65 ≤ byte ∧ byte ≤ 90 then byte + 32 else byte
def sameByte (flags : Flags) (left right : Nat) : Bool :=
  if flags.asciiInsensitive then foldByte left == foldByte right else left == right

def nullable : Regex → Bool
  | .zero | .literal _ | .any => false
  | .epsilon | .star _ => true
  | .sequence left right => nullable left && nullable right
  | .alternate left right => nullable left || nullable right

def sequence : Regex → Regex → Regex
  | .zero, _ | _, .zero => .zero
  | .epsilon, right => right
  | left, .epsilon => left
  | left, right => .sequence left right

def alternate : Regex → Regex → Regex
  | .zero, right => right
  | left, .zero => left
  | left, right => .alternate left right

def derivative (flags : Flags) (byte : Nat) : Regex → Regex
  | .zero | .epsilon => .zero
  | .literal expected => if sameByte flags byte expected then .epsilon else .zero
  | .any => if flags.dotAll || byte != 10 then .epsilon else .zero
  | .sequence left right => alternate (sequence (derivative flags byte left) right)
      (if nullable left then derivative flags byte right else .zero)
  | .alternate left right => alternate (derivative flags byte left) (derivative flags byte right)
  | .star body => sequence (derivative flags byte body) (.star body)

inductive Mode where
  | full | prefix | search
  deriving DecidableEq

inductive Language where
  | byteRegular | unsupported
  deriving DecidableEq

inductive Use where
  | observe | allowMatches | denyMatches
  deriving DecidableEq

structure Configuration where
  language : Language
  source : Option Syntax
  flags : Option Flags
  mode : Option Mode
  anchorStart : Bool
  anchorEnd : Bool
  use : Use
  budget : Nat
  deriving DecidableEq

structure Candidate where
  start : Nat
  finish : Nat
  deriving DecidableEq

def candidates (mode : Mode) (anchorStart anchorEnd : Bool) (size : Nat) : List Candidate :=
  let spans : List Candidate := match mode with
    | .full => [⟨0,size⟩]
    | .prefix => (List.range (size + 1)).map (fun finish => ⟨0,finish⟩)
    | .search => (List.range (size + 1)).flatMap (fun start =>
        (List.range (size + 1 - start)).map (fun length => ⟨start,start + length⟩))
  spans.filter (fun span => (!anchorStart || span.start == 0) && (!anchorEnd || span.finish == size))

inductive Trace where
  | candidate (span : Candidate)
  | derived (position : Nat) (before after : Regex)
  | finished (position : Nat) (state : Regex) (matched : Bool)
  deriving DecidableEq

inductive EngineFailure where
  | exhausted (position : Nat) | stateLimit (position : Nat)
  deriving DecidableEq

inductive EngineOutcome where
  | ok (matched : Bool) | error (reason : EngineFailure)
  deriving DecidableEq

structure EngineResult where
  result : EngineOutcome
  remaining : Nat
  trace : List Trace
  deriving DecidableEq

def scan (flags : Flags) : Nat → Regex → List Nat → Nat → List Trace → EngineResult
  | 0, _, _, position, trace => ⟨.error (.exhausted position),0,trace⟩
  | fuel + 1, expression, [], position, trace =>
      ⟨.ok (nullable expression),fuel,trace ++ [.finished position expression (nullable expression)]⟩
  | fuel + 1, expression, byte :: rest, position, trace =>
      let next := derivative flags byte expression
      let recorded := trace ++ [.derived position expression next]
      if nodes next > maxStateNodes then ⟨.error (.stateLimit position),fuel,recorded⟩
      else scan flags fuel next rest (position + 1) recorded

def runCandidates (flags : Flags) (expression : Regex) (input : List Nat) :
    List Candidate → Nat → List Trace → EngineResult
  | [], fuel, trace => ⟨.ok false,fuel,trace⟩
  | _ :: _, 0, trace => ⟨.error (.exhausted 0),0,trace⟩
  | span :: rest, fuel + 1, trace =>
      let scanned := scan flags fuel expression ((input.drop span.start).take (span.finish - span.start))
        span.start (trace ++ [.candidate span])
      match scanned.result with
      | .error reason => ⟨.error reason,scanned.remaining,scanned.trace⟩
      | .ok true => scanned
      | .ok false => runCandidates flags expression input rest scanned.remaining scanned.trace

def run (flags : Flags) (mode : Mode) (anchorStart anchorEnd : Bool) (budget : Nat)
    (expression : Regex) (input : List Nat) : EngineResult :=
  runCandidates flags expression input (candidates mode anchorStart anchorEnd input.length) budget []

inductive Failure where
  | missingSource | missingInput | invalidByte | inputTooLong
  | unsupportedLanguage | unknownFlags | unknownMode | budgetLimit | denied
  | engine (reason : EngineFailure)
  deriving DecidableEq

inductive MatchResult where
  | matched (value : Bool) | invalid (reason : CompileFailure)
  deriving DecidableEq

def MatchResult.value : MatchResult → Option Bool
  | .matched value => some value
  | .invalid _ => none

def consume : Use → MatchResult → Option Bool
  | .observe, _ | _, .invalid _ => none
  | .allowMatches, .matched value => some value
  | .denyMatches, .matched value => some (!value)

structure Event where
  configuration : Configuration
  input : List Nat
  expression : Option Regex
  result : MatchResult
  decision : Option Bool
  trace : List Trace
  deriving DecidableEq

def event (configuration : Configuration) (input : List Nat) (expression : Option Regex)
    (result : MatchResult) (trace : List Trace) : Event :=
  ⟨configuration,input,expression,result,consume configuration.use result,trace⟩

inductive Program where
  | regex (configuration : Configuration) | constant (value : Bool) | deny
  deriving DecidableEq

structure Request where
  occurrence : Nat
  input : Option (List Nat)
  deriving DecidableEq

inductive Evaluation where
  | ran (event : Event) | returned (value : Bool) | error (reason : Failure) (trace : List Trace)
  deriving DecidableEq

def evaluate : Program → Request → Evaluation
  | .constant value, _ => .returned value
  | .deny, _ => .error .denied []
  | .regex configuration, request =>
      if configuration.language ≠ .byteRegular then .error .unsupportedLanguage [] else
      match configuration.source, configuration.flags, configuration.mode, request.input with
      | none, _, _, _ => .error .missingSource []
      | _, none, _, _ => .error .unknownFlags []
      | _, _, none, _ => .error .unknownMode []
      | _, _, _, none => .error .missingInput []
      | some source, some flags, some mode, some input =>
          if input.length > maxInputBytes then .error .inputTooLong []
          else if !(input.all (fun byte => byte < 256)) then .error .invalidByte []
          else if configuration.budget > maxBudget then .error .budgetLimit []
          else match compile source with
            | .error reason => .ran (event configuration input none (.invalid reason) [])
            | .ok expression =>
                let execution := run flags mode configuration.anchorStart configuration.anchorEnd
                  configuration.budget expression input
                match execution.result with
                | .error reason => .error (.engine reason) execution.trace
                | .ok value => .ran (event configuration input (some expression) (.matched value) execution.trace)

inductive Reporting where
  | exact | hide | forge (value : Bool)
  deriving DecidableEq

structure Output where
  result : Evaluation
  reported : Option Bool
  deriving DecidableEq

def actualValue : Evaluation → Option Bool
  | .ran execution => execution.result.value
  | _ => none

def present (reporting : Reporting) (evaluation : Evaluation) : Output :=
  ⟨evaluation,match reporting with | .exact => actualValue evaluation | .hide => none | .forge value => some value⟩

inductive Summary where
  | matched (used : Bool) (accepted : Option Bool)
  | invalid (reason : CompileFailure) | returned | error (reason : Failure)
  deriving DecidableEq

def summarize (output : Output) : Summary :=
  match output.result with
  | .ran execution => match execution.result with
    | .matched _ => .matched (execution.configuration.use != .observe) execution.decision
    | .invalid reason => .invalid reason
  | .returned _ => .returned
  | .error reason _ => .error reason

abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Output) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.RegularExpressionRuntime
