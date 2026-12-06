import Vulnology.Theories.Material
import Vulnology.CWE.FloatCastInterpretation
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteSpan

namespace CWE.FloatCast.Source

structure Report where
  format : String
  source_sha256 : String
  compiler_sha256 : String
  runner_sha256 : String
  rounding : String
  function : String
  functionSite : Nat
  parameter : String
  operandSite : Nat
  inputBits : Nat
  resultBits : Nat
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  function : String
  inputBits : Nat
  numerator : Nat
  denominator : Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingTool | wrongRounding | missingApproval | differentSource | differentReplay
  | differentFunction | differentInput | wrongSite | invalidTolerance | representation (reason : BinaryFloat.Error)
  deriving DecidableEq

def inspect (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-c-float-cast/1" then throw .wrongFormat
  if r.compiler_sha256.isEmpty || r.runner_sha256.isEmpty then throw .missingTool
  if r.rounding != "nearest-even" then throw .wrongRounding
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReplay
  if a.function != r.function then throw .differentFunction
  if a.inputBits != r.inputBits then throw .differentInput
  if !SourceByteSpan.identifier source r.functionSite r.function ||
      !SourceByteSpan.identifier source r.operandSite r.parameter then throw .wrongSite
  if h : 0 < a.denominator then
    let (x, y) ← (BinaryFloat.narrowing r.inputBits r.resultBits).mapError Error.representation
    return ⟨x, y, a.numerator, a.denominator, h⟩
  else throw .invalidTolerance

inductive Rule where | fractional | conversion | truncation

def Rule.meaning (q : Rule) (e : Evidence) : Prop := match q with
  | .fractional => ∀ use, InsufficientRealNumberPrecision (e.precision use) ()
  | .conversion => ∀ use, IncorrectNumericConversion (e.conversion use) ()
  | .truncation => ∀ use, NumericTruncation (e.conversion use) ()

def Rule.test (q : Rule) (e : Evidence) : Bool :=
  let outside := e.exceeds e.input e.result
  match q with
  | .fractional => fraction e.result != fraction e.input && outside
  | .conversion | .truncation => outside

theorem Rule.correct (q : Rule) (e : Evidence) : q.test e = true ↔ q.meaning e := by
  cases q <;> simp [test, meaning, precision_iff, conversion_iff, truncation_iff, Evidence.within]

def assess (q : Rule) (r source sr rr a) := (inspect r source sr rr a).map q.test

theorem positive_iff (q r source sr rr a) : assess q r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ q.meaning e := CheckedAssessment.positive_iff _ _ _ q.correct

theorem negative_iff (q r source sr rr a) : assess q r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ q.meaning e := CheckedAssessment.negative_iff _ _ _ q.correct

theorem error_iff (q r source sr rr a reason) : assess q r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.FloatCast.Source
