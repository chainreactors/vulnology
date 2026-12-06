import Vulnology.Theories.Material
import Vulnology.CWE.IntegerCoercionSemantics
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.IntegerCast

inductive Expectation where | mathematical | unsignedField | modular
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  compiler_sha256 : String
  runner_sha256 : String
  function : String
  functionSite : Nat
  parameter : String
  operandSite : Nat
  sourceType : String
  targetType : String
  sourceBits : Nat
  targetBits : Nat
  input : Int
  result : Int
  deriving Lean.FromJson

structure Policy where
  sourceRevision : String
  reportRevision : String
  function : String
  sourceType : String
  targetType : String
  sourceBits : Nat
  targetBits : Nat
  input : Int
  expectation : Expectation
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReplay | invalidTool | differentFunction | wrongSite
  | differentType | unsupportedType | invalidWidth | differentInput | outsideSource | differentResult
  deriving DecidableEq

private def primitive (name : String) (bits : Nat) : Except Error IntegerPrimitive := do
  let (sign, minimum) ← match name with
    | "signed char" => pure (.signed, 8)
    | "unsigned char" => pure (.unsigned, 8)
    | "short" | "int" => pure (.signed, 16)
    | "unsigned short" | "unsigned int" => pure (.unsigned, 16)
    | _ => throw .unsupportedType
  if h : 0 < bits ∧ minimum ≤ bits ∧ bits ≤ 32 then return ⟨bits, h.1, sign⟩ else throw .invalidWidth

local instance (r : IntegerRange) (x : Int) : Decidable (r.Contains x) :=
  inferInstanceAs (Decidable (r.lower ≤ x ∧ x ≤ r.upper))

structure Evidence where
  source : IntegerPrimitive
  target : IntegerPrimitive
  input : Int
  result : Int
  expected : Int
  sourceFits : source.range.Contains input
  resultFits : target.range.Contains result

def inspect (r : Report) (source sr rr : String) (p : Policy) : Except Error Evidence := do
  if r.format != "witness-cpp-integer-cast/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || p.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .differentReplay
  if !SourceDigest.isSha256 r.compiler_sha256 || !SourceDigest.isSha256 r.runner_sha256 then throw .invalidTool
  if p.function != r.function then throw .differentFunction
  if r.functionSite >= r.operandSite || !SourceByteSpan.identifier source r.functionSite r.function ||
      !SourceByteSpan.identifier source r.operandSite r.parameter then throw .wrongSite
  if p.sourceType != r.sourceType || p.targetType != r.targetType ||
      p.sourceBits != r.sourceBits || p.targetBits != r.targetBits then throw .differentType
  let fromType ← primitive r.sourceType r.sourceBits
  let toType ← primitive r.targetType r.targetBits
  if p.input != r.input then throw .differentInput
  if hs : fromType.range.Contains r.input then
    if ht : r.result = toType.range.wrap r.input then
      let expected := match p.expectation with
        | .mathematical => r.input
        | .unsignedField => fromType.unsignedBits r.input
        | .modular => toType.range.wrap r.input
      return ⟨fromType, toType, r.input, r.result, expected, hs, ht ▸ toType.range.wrap_in_range _⟩
    else throw .differentResult
  else throw .outsideSource

/-- The receipt describes one invocation. Later consumers are independent of this observation. -/
def Evidence.conversion (e : Evidence) (use : Int → SensitiveUse → Prop) : PrimitiveConversion Unit where
  numeric := {
    calculation := {
      inScope := fun _ => True
      produced := fun _ value => value = e.result
      correct := fun _ value => value = e.expected
      consumed := fun _ => use }
    sourceValue := fun _ => e.input
    sourceBits := fun _ => e.source.bits
    targetBits := fun _ => e.target.bits
    preservesData := fun _ value => value = e.input }
  sourceType := fun _ => e.source
  targetType := fun _ => e.target
  sourceWidth := fun _ => rfl
  targetWidth := fun _ => rfl
  sourceRepresentable := fun _ _ => e.sourceFits
  targetRepresentable := fun _ _ produced => produced ▸ e.resultFits

inductive Rule where | extension | unsigned | signed

def Rule.meaning (q : Rule) (e : Evidence) : Prop := match q with
  | .extension => ∀ use, UnexpectedSignExtension (e.conversion use) ()
  | .unsigned => ∀ use, SignedToUnsignedError (e.conversion use) ()
  | .signed => ∀ use, UnsignedToSignedError (e.conversion use) ()

local instance (t : IntegerPrimitive) (x : Int) : Decidable (t.highBitSet x) :=
  inferInstanceAs (Decidable (2 ^ (t.bits - 1) ≤ t.unsignedBits x))

def Rule.test (q : Rule) (e : Evidence) : Bool :=
  let wrong := e.result != e.expected
  let direction := fun s t => e.source.signedness == s && e.target.signedness == t &&
    !decide (e.target.range.Contains e.input)
  match q with
  | .extension => e.source.bits < e.target.bits && decide (e.source.highBitSet e.input) &&
      e.result == signExtendedValue e.source e.target e.input && wrong
  | .unsigned => wrong && direction .signed .unsigned
  | .signed => wrong && direction .unsigned .signed

theorem Rule.correct (q : Rule) (e : Evidence) : q.test e = true ↔ q.meaning e := by
  cases q <;> simp [test, meaning, UnexpectedSignExtension, SignedToUnsignedError, UnsignedToSignedError,
    IntegerCoercionError, IncorrectNumericConversion, Evidence.conversion, and_assoc]

def assess (q : Rule) (r source sr rr p) := (inspect r source sr rr p).map q.test

theorem positive_iff (q r source sr rr p) : assess q r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ q.meaning e := CheckedAssessment.positive_iff _ _ _ q.correct

theorem negative_iff (q r source sr rr p) : assess q r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ q.meaning e := CheckedAssessment.negative_iff _ _ _ q.correct

theorem error_iff (q r source sr rr p reason) : assess q r source sr rr p = .error reason ↔
    inspect r source sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.IntegerCast
