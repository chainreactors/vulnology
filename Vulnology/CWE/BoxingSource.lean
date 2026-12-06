import Vulnology.Theories.Material
import Vulnology.CWE.BoxingComparison
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.Boxing.Source

inductive Conversion where | identity | box | unbox
  deriving Lean.FromJson, DecidableEq

structure Step where
  role : String
  site : Nat
  operand : String
  fromType : String
  toType : String
  loadPC : Nat
  invokePC : Option Nat := none
  conversion : Conversion
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  java_sha256 : String
  compiler_driver_sha256 : String
  inspector_sha256 : String
  class_sha256 : String
  jdk : String
  release : Nat
  owner : String
  method : String
  start : Nat
  site : Nat
  «end» : Nat
  parameterType : String
  returnType : String
  descriptor : String
  steps : List Step
  deriving Lean.FromJson

structure MethodReceipt where
  method : String
  revision : String
  deriving Lean.FromJson

inductive Measure where | jvmWrapperInvocations
  deriving Lean.FromJson

inductive Observation where | normallyReturnedPrimitiveValue
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  owner : String
  current : MethodReceipt
  alternative : MethodReceipt
  critical : Bool
  measure : Measure
  observation : Observation
  deriving Lean.FromJson

inductive Error where
  | missingApproval | wrongFormat | missingToolchain | differentSource | differentReplay | differentMethod
  | differentCompilation | wrongDeclaration | incompatibleSignature | unsupportedBody | invalidSite (site : Nat)
  | invalidTransfer (site : Nat)
  deriving DecidableEq

/-- Only compares operations on the same Java primitive, for normal returns.
The checked javac replay binds each named type and javap verifies its actual callee. -/
private def primitiveTypes : List (String × String × String) := [
  ("boolean", "Boolean", "Z"), ("byte", "Byte", "B"), ("char", "Character", "C"), ("short", "Short", "S"),
  ("int", "Integer", "I"), ("long", "Long", "J"), ("float", "Float", "F"), ("double", "Double", "D")]

private def checkStep (r : Report) (source : String) (s : Step) (role : String) (pc : Nat)
    (fromType toType : String) (conversion : Conversion) : Except Error Unit := do
  if !(r.site < s.site && s.site < r.end) || !SourceByteSpan.identifier source s.site s.operand then
    throw (.invalidSite s.site)
  let call := match conversion with | .identity => none | .box | .unbox => some (pc + 1)
  if s.role != role || s.loadPC != pc || s.invokePC != call || s.fromType != fromType ||
      s.toType != toType || s.conversion != conversion then throw (.invalidTransfer s.site)

private def Report.calls (r : Report) (source : String) : Except Error Nat := do
  if !SourceByteSpan.identifier source r.site r.method || !(r.start < r.site && r.site < r.end) ||
      (SourceByteSpan.mk (r.end - 1) r.end).read source != some "}" then throw .wrongDeclaration
  let some (prim, wrapper, code) := primitiveTypes.find? (fun row => row.1 == r.parameterType)
    | throw .incompatibleSignature
  if r.returnType != prim || r.descriptor != "(" ++ code ++ ")" ++ code then throw .incompatibleSignature
  match r.steps with
  | [ret] =>
    checkStep r source ret "return" 0 prim prim .identity
    return 0
  | [init, ret] =>
    if init.site ≥ ret.site then throw (.invalidSite ret.site)
    if init.toType == prim then
      checkStep r source init "initialize" 0 prim prim .identity
      checkStep r source ret "return" 2 prim prim .identity
      return 0
    let boxed := "java.lang." ++ wrapper
    checkStep r source init "initialize" 0 prim boxed .box
    checkStep r source ret "return" 5 boxed prim .unbox
    return 2
  | _ => throw .unsupportedBody

private def checkReceipt (r : Report) (sr rr owner : String) (receipt : MethodReceipt) : Except Error Unit := do
  if r.format != "witness-java-boxed-primitives/1" || r.release != 17 then throw .wrongFormat
  if r.jdk.isEmpty || ![r.java_sha256, r.compiler_driver_sha256, r.inspector_sha256, r.class_sha256].all
      SourceDigest.isSha256 then throw .missingToolchain
  if r.source_sha256 != sr then throw .differentSource
  if receipt.revision != rr then throw .differentReplay
  if r.owner != owner || r.method != receipt.method then throw .differentMethod

def inspect (current alternative : Report) (source sr cr ar : String) (approval : Option Approval) :
    Except Error Comparison := do
  let a ← CheckedInput.require .missingApproval approval
  if a.sourceRevision != sr then throw .differentSource
  checkReceipt current sr cr a.owner a.current
  checkReceipt alternative sr ar a.owner a.alternative
  if current.java_sha256 != alternative.java_sha256 || current.jdk != alternative.jdk ||
      current.compiler_driver_sha256 != alternative.compiler_driver_sha256 ||
      current.inspector_sha256 != alternative.inspector_sha256 || current.class_sha256 != alternative.class_sha256 then
    throw .differentCompilation
  if current.method == alternative.method then
    if cr != ar then throw .differentReplay
  else if current.start < alternative.end && alternative.start < current.end then throw .wrongDeclaration
  if current.descriptor != alternative.descriptor then throw .incompatibleSignature
  let applied ← current.calls source
  let baseline ← alternative.calls source
  match a.measure, a.observation with
  | .jvmWrapperInvocations, .normallyReturnedPrimitiveValue =>
    return ⟨a.critical, applied > 0, applied, baseline⟩

def assess (c b source sr cr ar a) := (inspect c b source sr cr ar a).map Comparison.test

theorem positive_iff (c b source sr cr ar a) : assess c b source sr cr ar a = .ok true ↔
    ∃ e, inspect c b source sr cr ar a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ Comparison.correct

theorem negative_iff (c b source sr cr ar a) : assess c b source sr cr ar a = .ok false ↔
    ∃ e, inspect c b source sr cr ar a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ Comparison.correct

theorem error_iff (c b source sr cr ar a reason) : assess c b source sr cr ar a = .error reason ↔
    inspect c b source sr cr ar a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.Boxing.Source
