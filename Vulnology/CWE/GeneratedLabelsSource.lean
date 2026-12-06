import Vulnology.Theories.Material
import Vulnology.CWE.GeneratedLabels
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.CWE.GeneratedLabelsSyntax

namespace CWE.GeneratedLabels.Source

structure Run where
  available : Bool
  imports : List String
  returned : List String
  missing : List String
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  source_sha256 : String
  generated_sha256 : String
  compiler_sha256 : String
  runtime_sha256 : String
  node_sha256 : String
  compiler : String
  node : String
  target : String
  runs : List Run
  deriving Lean.FromJson

structure Review where
  product : String
  entry : String
  component : String
  sourceRevision : String
  generatedRevision : String
  reportRevision : String
  used : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | invalidTool | differentSource | differentArtifact | differentReport
  | invalidReview | unknownProductUse | unknownEmit | differentTarget | incompleteExecutions
  deriving DecidableEq

private def expectedRun (emit : Emit) (available : Bool) : Run :=
  let imports := if emit = .helper then ["tslib"] else []
  match emit.execute available ⟨"One", "Two"⟩ with
  | some result => ⟨available, imports, [result], []⟩
  | none => ⟨available, imports, [], ["tslib"]⟩

structure Evidence where
  used : Bool
  emit : Emit

abbrev Evidence.meaning (e : Evidence) :=
  RelianceOnRuntimeComponentInGeneratedCode (e.emit.model e.used) () ()

def inspect (r : Report) (source output sr gr rr : String) (review : Review) : Except Error Evidence := do
  if r.format != "witness-generated-labels/1" then throw .wrongFormat
  if r.compiler.isEmpty || r.node.isEmpty ||
      ![r.compiler_sha256, r.runtime_sha256, r.node_sha256].all SourceDigest.isSha256 then throw .invalidTool
  if !SourceDigest.isSha256 sr || sr != r.source_sha256 || sr != review.sourceRevision then
    throw .differentSource
  if !SourceDigest.isSha256 gr || gr != r.generated_sha256 || gr != review.generatedRevision then
    throw .differentArtifact
  if !SourceDigest.isSha256 rr || rr != review.reportRevision then throw .differentReport
  let signature ← CheckedInput.require .differentSource (Signature.read source)
  if review.product.isEmpty || review.entry != signature.entry || review.component != "tslib" then throw .invalidReview
  let used ← CheckedInput.require .unknownProductUse review.used
  let emit ← CheckedInput.require .unknownEmit (signature.readEmit output)
  if r.target != (if emit = .helper then "es2015" else "es2022") then throw .differentTarget
  if r.runs != [expectedRun emit true, expectedRun emit false] then throw .incompleteExecutions
  return ⟨used, emit⟩

def assess (r source output sr gr rr review) :=
  (inspect r source output sr gr rr review).map fun e => e.used && decide (e.emit = .helper)

private theorem correct (e : Evidence) :
    (e.used && decide (e.emit = .helper)) = true ↔ e.meaning := by
  rw [Evidence.meaning, dependency_iff]
  simp

theorem positive_iff (r source output sr gr rr review) : assess r source output sr gr rr review = .ok true ↔
    ∃ e, inspect r source output sr gr rr review = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source output sr gr rr review) : assess r source output sr gr rr review = .ok false ↔
    ∃ e, inspect r source output sr gr rr review = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source output sr gr rr review reason) : assess r source output sr gr rr review = .error reason ↔
    inspect r source output sr gr rr review = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.GeneratedLabels.Source
