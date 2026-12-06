import Vulnology.Theories.Material
import Vulnology.CWE.PrngAlgorithm
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SampleSelection

structure Trial where
  seed : Nat
  active : Bool
  reference : Nat
  published : List Nat
  deriving Lean.FromJson

structure Report where
  format : String
  entry : String
  bindings : List String
  sourceRevision : String
  go : String
  go_sha256 : String
  packageRevision : String
  contract : String
  sourceType : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compilerRevision : String
  go : String
  packageRevision : String
  references : List (Nat × Nat)
  consumer : Option String
  active : Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReceipt | differentRuntime | differentPackage
  | differentCallable | differentProducer | unknownStrength | unknownConsumer | incompleteTrials | differentReference | differentCallback
  deriving DecidableEq

def sourceBody := r#"package sampling

import "math/rand"

func choose(active bool, seed int64, publish func(int)) {
	if active {
		generator := rand.New(rand.NewSource(seed))
		publish(generator.Intn(8))
	}
}
"#

def suitability := "// Package rand implements pseudo-random number generators suitable for tasks\n// such as simulation, but it should not be used for security-sensitive work."

structure Evidence where
  active : Bool
  security : Bool

/-- Only an activated call constructs and uses this reviewed generator. -/
def Evidence.scheme (e : Evidence) : RandomScheme Unit Unit := ⟨fun _ _ => e.active = true⟩

def Evidence.context (e : Evidence) : PrngContext Unit Unit :=
  ⟨fun _ _ => e.security = true, fun _ => True, fun _ => True⟩

def Evidence.meaning (e : Evidence) := UseOfCryptographicallyWeakPrng e.scheme () e.context

theorem Evidence.iff_active_security (e : Evidence) : e.meaning ↔ e.active = true ∧ e.security = true := by
  simp [meaning, UseOfCryptographicallyWeakPrng, RandomScheme.Failure, scheme, PrngContext.weakUse, context]

instance (e : Evidence) : Decidable e.meaning := decidable_of_iff _ e.iff_active_security.symm

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-go-sample-selection/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope.revision != sr || source != sourceBody then
    throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReceipt
  if !SourceDigest.isSha256 r.go_sha256 || r.go_sha256 != a.compilerRevision || r.go.isEmpty || r.go != a.go then
    throw .differentRuntime
  if !SourceDigest.isSha256 r.packageRevision || r.packageRevision != a.packageRevision then throw .differentPackage
  if a.scope.language != "go" || a.scope.callable != "choose" || r.entry != a.scope.callable then throw .differentCallable
  if r.bindings != ["math/rand.NewSource","math/rand.New","(*math/rand.Rand).Intn"] ||
      r.sourceType != "math/rand.rngSource" then throw .differentProducer
  if r.contract != suitability then throw .unknownStrength
  if r.trials.map (fun t => (t.seed,t.active)) != [(1,false),(1,true),(19,false),(19,true)] then throw .incompleteTrials
  if a.references.map Prod.fst != [1,19] then throw .differentReference
  for t in r.trials do
    if t.reference >= 8 || (t.seed,t.reference) ∉ a.references then throw .differentReference
    if t.published != (if t.active then [t.reference] else []) then throw .differentCallback
  let security ← match a.consumer with
    | some "integrity audit sampling decision" => pure true
    | some "visual sampling preview" => pure false
    | _ => throw .unknownConsumer
  return ⟨a.active, security⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.meaning
  decideMeaning _ := inferInstance

end CWE.SampleSelection
