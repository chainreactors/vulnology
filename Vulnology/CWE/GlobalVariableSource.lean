import Vulnology.Theories.Material
import Vulnology.CWE.GlobalVariableReliance
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.GlobalReliance.Python

structure NamedSite where
  name : String
  site : Nat
  deriving Lean.FromJson

structure Occurrence extends NamedSite where
  mode : Mode
  isGlobal : Bool
  deriving Lean.FromJson

structure Function extends NamedSite, SourceByteSpan where
  uses : List Occurrence
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  bindings : List NamedSite
  functions : List Function
  deriving Lean.FromJson

inductive Metric where
  | occurrences | functions
  deriving Lean.FromJson

structure Binding where
  name : String
  contexts : List String
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  metric : Metric
  maximum : Nat
  bindings : List Binding
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unknownCompiler | differentSource | differentReport
  | badDeclaration | invalidUse (site : Nat) | invalidFunction (site : Nat)
  | missingContext (name : String) | duplicateContext (name : String)
  | invalidContext (name : String)
  deriving DecidableEq

structure Evidence where
  uses : List (Access Binding Nat Nat)
  metric : Metric
  maximum : Nat

def Metric.measure : Metric → List (Access Binding Nat Nat) → Nat
  | .occurrences, uses => uses.length
  | .functions, uses => (uses.map (·.region)).eraseDups.length

abbrev Evidence.violation (e : Evidence) :=
  ExcessiveRelianceOnGlobalVariables ⟨e.uses, Binding.contexts⟩ e.metric.measure e.maximum

def inspect (r : Report) (source sr rr : String) (review : Review) : Except Error Evidence := do
  if r.format != "witness-python-global-variables/1" then throw .wrongFormat
  if !SourceDigest.isSha256 r.python_sha256 then throw .unknownCompiler
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || review.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || review.reportRevision != rr then throw .differentReport
  let names := r.bindings.map NamedSite.name
  if !(names ++ r.functions.map (·.name)).Nodup then throw .badDeclaration
  let entries := review.bindings.map (fun b => (b.name, b))
  for b in review.bindings do
    if !names.contains b.name || b.contexts.any String.isEmpty || !b.contexts.Nodup then
      throw (.invalidContext b.name)
  for b in r.bindings do
    if !SourceByteSpan.identifier source b.site b.name then throw .badDeclaration
    let _ ← CheckedInput.lookupUnique (.missingContext b.name) (.duplicateContext b.name) b.name entries
  let mut result := []
  let mut previousEnd := 0
  for f in r.functions do
    if f.start_byte < previousEnd || !f.toSourceByteSpan.containsSite f.site ||
        f.end_byte > source.utf8ByteSize || !SourceByteSpan.identifier source f.site f.name then
      throw (.invalidFunction f.site)
    previousEnd := f.end_byte
    let mut previousSite := f.site
    for u in f.uses do
      if u.site ≤ previousSite || u.site + u.name.utf8ByteSize > f.end_byte ||
          !SourceByteSpan.identifier source u.site u.name then throw (.invalidUse u.site)
      previousSite := u.site
      if u.isGlobal then
        let b ← CheckedInput.lookupUnique (.missingContext u.name) (.duplicateContext u.name) u.name entries
        result := ⟨b, u.site, f.site, u.mode⟩ :: result
  return ⟨result.reverse, review.metric, review.maximum⟩

def assess (r source sr rr review) := (inspect r source sr rr review).map fun e => decide e.violation

theorem positive_iff (r source sr rr review) : assess r source sr rr review = .ok true ↔
    ∃ e, inspect r source sr rr review = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr review) : assess r source sr rr review = .ok false ↔
    ∃ e, inspect r source sr rr review = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr review reason) : assess r source sr rr review = .error reason ↔
    inspect r source sr rr review = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.GlobalReliance.Python
