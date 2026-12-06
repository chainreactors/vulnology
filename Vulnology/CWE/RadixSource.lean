import Vulnology.Theories.Material
import Vulnology.CWE.PositionalNumeral
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.Radix.Source

open Numeral (Evidence)

inductive Argument where | omitted | explicit (radix site : Nat)
  deriving Lean.FromJson

inductive Outcome where | parsed (value : Nat) | invalidDigits
  deriving Lean.FromJson

def Outcome.value? : Outcome → Option Nat
  | .parsed n => some n
  | .invalidDigits => none

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  python : String
  entry : String
  entrySite : Nat
  endSite : Nat
  parameter : String
  callSite : Nat
  inputSite : Nat
  argument : Argument
  token : String
  outcome : Outcome
  deriving Lean.FromJson

inductive Requirement where | reject | digits (radix : Nat)
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  entry : String
  token : String
  inputBase : Nat
  assumesDecimal : Bool
  required : Requirement
  agreement : Agreement
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentReplay | wrongEntry | wrongInput
  | invalidSite | invalidArgument | invalidBase (n : Nat) | unsupportedToken | nonnumericInput | outcomeMismatch
  deriving DecidableEq

private def base (n : Nat) : Except Error Base :=
  if h : 2 ≤ n ∧ n ≤ 36 then .ok ⟨n, h.1⟩ else .error (.invalidBase n)

private def Report.selection (r : Report) (source : String) : Except Error Handling := do
  match r.argument with
  | .omitted => return .digits Numeral.decimal
  | .explicit n site =>
    let text := toString n
    let stop := site + text.utf8ByteSize
    if !(r.inputSite < site && stop < r.endSite) || (SourceByteSpan.mk site stop).read source != some text then
      throw .invalidArgument
    if n == 0 then return Numeral.automatic r.token
    return .digits (← base n)

def inspect (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-python-radix/2" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if a.sourceRevision != sr || r.source_sha256 != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReplay
  if r.entry != a.entry then throw .wrongEntry
  if r.token != a.token then throw .wrongInput
  if r.token.isEmpty || r.token.length > 64 || !r.token.toList.all (fun c => (Numeral.digit c).isSome) then
    throw .unsupportedToken
  if !(r.entrySite < r.callSite && r.callSite < r.inputSite && r.inputSite < r.endSite) ||
      !SourceByteSpan.identifier source r.entrySite r.entry || !SourceByteSpan.identifier source r.callSite "int" ||
      !SourceByteSpan.identifier source r.inputSite r.parameter ||
      (SourceByteSpan.mk (r.endSite - 1) r.endSite).read source != some ")" then throw .invalidSite
  let inputBase ← base a.inputBase
  let required : Handling ← match a.required with
    | .reject => pure Handling.reject
    | .digits n => Handling.digits <$> base n
  let selected ← r.selection source
  let e : Evidence := ⟨r.token, inputBase, selected, required, a.assumesDecimal, a.agreement⟩
  if (Numeral.read r.token inputBase).isNone then throw .nonnumericInput
  if e.model.outcome () selected != r.outcome.value? then throw .outcomeMismatch
  return e

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.Radix.Source
