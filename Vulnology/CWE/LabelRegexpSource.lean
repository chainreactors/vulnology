import Vulnology.Theories.Material
import Vulnology.CWE.RegexpGrowth
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceInspectionRule

namespace CWE.LabelRegexp

structure Bindings where
  receiver : String
  input : String
  deriving Lean.FromJson

structure Trial where
  input : String
  bytes : Nat
  matched : Bool
  deriving Lean.FromJson, DecidableEq

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : Bindings
  go_sha256 : String
  go : String
  expression : String
  packageRevision : String
  contract : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compilerRevision : Option String
  packageRevision : Option String
  toolchain : String
  operation : String
  requirement : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentScope | unknownCompiler
  | unknownPackage | differentCompiler | differentPackage | differentOperation | missingContract
  | unknownRequirement | unsupportedRequirement | differentPattern | differentTrials
  deriving DecidableEq

inductive Facet where | regex | algorithm

private def expected : List Trial := [
  ⟨"",0,false⟩, ⟨"a",1,true⟩, ⟨"label",5,true⟩, ⟨"Label",5,false⟩, ⟨"猫",3,false⟩]

private def contractText :=
  "// The regexp implementation provided by this package is\n// guaranteed to run in time linear in the size of the input."

/-- This scope is the matching call on a fixed compiled pattern. The package
contract provides the uniform affine bound; the collected results establish
calls, their operands and outcomes. No timing samples enter the premise. -/
def MatchingContract (work : AlgorithmWork String) : Prop :=
  (∀ s, work.size s = s.utf8ByteSize) ∧
  ∃ a b : Nat, ∀ s w, work.incurred s w → w ≤ a*s.utf8ByteSize+b

structure Evidence where
  compiler : String
  expression : String
  trials : List Trial
  checked : trials = expected

def Evidence.model (e : Evidence) (work : AlgorithmWork String) : RegexEvaluation String String String where
  used engine pattern := engine = e.compiler ∧ pattern = e.expression ∧ ∃ t ∈ e.trials, t.matched = true
  matchingWork _ _ := work

def Evidence.guarantee (e : Evidence) (facet : Facet) : Prop :=
  ∀ work, MatchingContract work →
    (e.model work).used e.compiler e.expression ∧
    match facet with
    | .regex => ¬ InefficientRegularExpressionComplexity (e.model work) e.compiler e.expression .linear
    | .algorithm => ∀ exposure, ¬ InefficientAlgorithmicComplexity work .linear exposure

theorem Evidence.verified (e : Evidence) (facet : Facet) : e.guarantee facet := by
  rintro work ⟨size,a,b,upper⟩
  have bound : ∀ i w, work.incurred i w → w ≤ a*work.size i+b := by
    intro i w ran
    rw [size]
    exact upper i w ran
  refine ⟨⟨rfl,rfl,⟨⟨"a",1,true⟩,by rw [e.checked]; decide,rfl⟩⟩, ?_⟩
  cases facet with
  | regex => exact RegexEvaluation.affine_bound bound
  | algorithm =>
    intro exposure bad
    exact work.bounded (p := .linear) ⟨a,b,rfl⟩ (fun i w ran _ => bound i w ran) bad.1

private def Report.sourceText (r : Report) : String :=
  "package labels\n\nimport \"regexp\"\n\nvar " ++ r.bindings.receiver ++
  " = regexp.MustCompile(\"^[a-z]+$\")\n\nfunc " ++ r.entry ++ "(" ++ r.bindings.input ++
  " string) bool {\n\treturn " ++ r.bindings.receiver ++ ".MatchString(" ++ r.bindings.input ++ ")\n}\n"

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-go-label-regexp/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || sr != a.scope.revision || r.sourceRevision != sr ||
      r.sourceText != source then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  let names := [r.entry,r.bindings.receiver,r.bindings.input]
  if !names.Nodup || !names.all (fun n => SourceByteSpan.identifier n 0 n) ||
      a.scope.language != "go" || r.entry != a.scope.callable then throw .differentScope
  let compiler ← CheckedInput.require .unknownCompiler a.compilerRevision
  if !SourceDigest.isSha256 compiler || r.go_sha256 != compiler || r.go.isEmpty || a.toolchain != r.go then
    throw .differentCompiler
  let packageRev ← CheckedInput.require .unknownPackage a.packageRevision
  if !SourceDigest.isSha256 packageRev || packageRev != r.packageRevision then throw .differentPackage
  if a.operation != "fixed compiled Regexp.MatchString" then throw .differentOperation
  if r.contract != contractText then throw .missingContract
  let requirement ← CheckedInput.require .unknownRequirement a.requirement
  if requirement != "affine matching work in input bytes" then throw .unsupportedRequirement
  if r.expression != "^[a-z]+$" then throw .differentPattern
  if h : r.trials = expected then return ⟨compiler,r.expression,r.trials,h⟩
  throw .differentTrials

def rule (facet : Facet) : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.guarantee facet
  decideMeaning e := isTrue (e.verified facet)

end CWE.LabelRegexp
