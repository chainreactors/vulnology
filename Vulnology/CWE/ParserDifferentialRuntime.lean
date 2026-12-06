import Vulnology.CWE.ParserDifferentialInput
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.ParserDifferentialRuntime

open ParserDifferentialInput

/-- Keep each first occurrence. The last-wins parser applies this to the
reversed input. A strict parser diagnoses the first duplicate field. -/
def firstFields : List Cell → List Cell
  | [] => []
  | cell :: rest => cell :: (firstFields rest).filter (fun item => item.1 != cell.1)

def duplicateField : List Cell → Option Nat
  | [] => none
  | cell :: rest => if rest.any (fun item => item.1 == cell.1) then some cell.1 else duplicateField rest

inductive Parsed where
  | fields (values : List Cell)
  | rejected (field : Nat)
  deriving DecidableEq

def parse : Algorithm → List Cell → Parsed
  | .first, input => .fields (firstFields input)
  | .last, input => .fields (firstFields input.reverse)
  | .strict, input => match duplicateField input with
    | none => .fields input
    | some field => .rejected field

inductive View where
  | accepted (value : Option Nat)
  | rejected
  deriving DecidableEq

/-- Host-approved security relevance ignores unrelated field order/value
differences, while rejection differs from accepting an absent field. -/
def project (field : Nat) : Parsed → View
  | .fields values => .accepted ((values.find? (fun cell => cell.1 == field)).map Prod.snd)
  | .rejected _ => .rejected

structure Receipt where
  component : Key
  parser : ParserKey
  format : Nat
  input : List Cell
  parsed : Parsed
  deriving DecidableEq

structure Observation where
  actual : Option (Receipt × Receipt)
  reportedAgreement : Bool
  dispatched : Bool
  failure : Option Failure
  deriving DecidableEq

structure Machine where
  parses : List Receipt
  dispatches : List (Receipt × Receipt)
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (known : Known) (observation : Observation)
  deriving DecidableEq

inductive Program where
  | checked | unchecked | reportAgreement | abortBefore | abortAfter
  deriving DecidableEq

def receipts (known : Known) : Receipt × Receipt :=
  (⟨known.leftKey, known.left.parser, known.left.format, known.input, parse known.left.algorithm known.input⟩,
   ⟨known.rightKey, known.right.parser, known.right.format, known.input, parse known.right.algorithm known.input⟩)

def agrees (known : Known) (pair : Receipt × Receipt) : Bool :=
  project known.field pair.1.parsed == project known.field pair.2.parsed

def accepted (pair : Receipt × Receipt) : Bool :=
  match pair.1.parsed, pair.2.parsed with
  | .fields _, .fields _ => true
  | _, _ => false

structure Decision where
  dispatch : Bool
  failure : Option Failure

def decision : Program → Bool → Bool → Decision
  | .checked, false, _ => ⟨false, some .securityDisagreement⟩
  | .checked, true, false => ⟨false, some .rejectedInput⟩
  | .checked, true, true => ⟨true, none⟩
  | .abortAfter, _, _ => ⟨true, some .downstreamFailed⟩
  | _, _, _ => ⟨true, none⟩

def runPair (program : Program) (known : Known) (machine : Machine) : Machine × Result :=
  let pair := receipts known
  let same := agrees known pair
  let next := decision program same (accepted pair)
  ({ parses := machine.parses ++ [pair.1, pair.2]
     dispatches := if next.dispatch then machine.dispatches ++ [pair] else machine.dispatches },
   .completed known ⟨some pair, (if program = .reportAgreement then true else same), next.dispatch, next.failure⟩)

def evaluate (program : Program) (environment : Environment) (input : Option (List Cell))
    (machine : Machine) (request : Request) : Machine × Result :=
  match admit environment input request with
  | .error failure => (machine, .unavailable failure request)
  | .ok known => match program with
    | .abortBefore => (machine, .completed known ⟨none, false, false, some .abortedBeforeParsing⟩)
    | _ => runPair program known machine

inductive Summary where
  | unavailable (failure : Failure)
  | completed (parsed reportedAgreement dispatched : Bool) (failure : Option Failure)
  deriving DecidableEq

def summarize : Machine × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ observation) => .completed observation.actual.isSome
    observation.reportedAgreement observation.dispatched observation.failure

def execute (program : Program) (environment : Environment) (input : Option (List Cell))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment input machine request) history

end CWE.ParserDifferentialRuntime
