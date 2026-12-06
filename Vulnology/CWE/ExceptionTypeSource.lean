import Vulnology.Theories.Material
import Vulnology.CWE.ExceptionTypeBreadth
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.ExceptionType.Source

structure Occurrence where
  role : String
  site : Nat
  spelling : String
  typeName : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  java_sha256 : String
  jdk : String
  release : Nat
  owner : String
  method : String
  classes : List (List String)
  sites : List Occurrence
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  owner : String
  method : String
  site : Nat
  role : String
  bounds : List String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingCompiler | missingApproval | differentSource | differentReport | differentMethod
  | unknownSite | ambiguousSite | wrongSite | wrongRole | unknownRaisedType | missingBounds
  | unknownClass (name : String) | ambiguousClass (name : String) | invalidAncestry
  deriving DecidableEq

structure Nominal where
  name : String
  lineage : List String

def Nominal.subtype (a b : Nominal) : Prop := b.name ∈ a.lineage
instance : DecidableRel Nominal.subtype := fun a b => inferInstanceAs (Decidable (b.name ∈ a.lineage))

private def classTable (rows : List (List String)) : Except Error (List (String × List String)) :=
  rows.mapM fun chain => do
    let name ← CheckedInput.require .invalidAncestry chain.head?
    if name.isEmpty then throw .invalidAncestry
    return (name, chain)

private def resolve (classes : List (String × List String)) (name : String) : Except Error Nominal := do
  let chain ← CheckedInput.lookupUnique (.unknownClass name) (.ambiguousClass name) name classes
  if !chain.Nodup || chain.getLast? != some "java.lang.Throwable" then throw .invalidAncestry
  for (ancestor, i) in chain.zipIdx do
    let tail ← CheckedInput.lookupUnique (.unknownClass ancestor) (.ambiguousClass ancestor) ancestor classes
    if tail != chain.drop i then throw .invalidAncestry
  return ⟨name, chain⟩

def inspect (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error (Site Nominal) := do
  if r.format != "witness-java-exceptions/1" then throw .wrongFormat
  if r.release != 17 || r.java_sha256.isEmpty || r.jdk.isEmpty then throw .missingCompiler
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReport
  if a.owner != r.owner || a.method != r.method then throw .differentMethod
  let row ← CheckedInput.lookupUnique .unknownSite .ambiguousSite a.site (r.sites.map fun s => (s.site, s))
  if !SourceByteSpan.identifier source row.site row.spelling then throw .wrongSite
  if row.role != a.role then throw .wrongRole
  let role ← match row.role with
    | "catch" => pure Role.handler
    | "throws" => pure Role.throwsClause
    | "construct" => pure Role.raiseOperand
    | "indirect" => throw .unknownRaisedType
    | _ => throw .wrongRole
  if (row.typeName.toList.reverse.takeWhile (· != '.')) != row.spelling.toList.reverse then throw .wrongSite
  if a.bounds.isEmpty then throw .missingBounds
  let classes ← classTable r.classes
  return ⟨role, ← resolve classes row.typeName, ← a.bounds.mapM (resolve classes)⟩

inductive Rule where | catching | signaling

def Rule.meaning (q : Rule) (s : Site Nominal) : Prop := match q with
  | .catching => CatchForGenericException Nominal.subtype s
  | .signaling => ThrowsForGenericException Nominal.subtype s

instance (q : Rule) (s : Site Nominal) : Decidable (q.meaning s) := by
  cases q <;> unfold Rule.meaning <;> infer_instance

def assess (q : Rule) (r source sr rr a) := (inspect r source sr rr a).map fun s => decide (q.meaning s)

theorem positive_iff (q r source sr rr a) : assess q r source sr rr a = .ok true ↔
    ∃ s, inspect r source sr rr a = .ok s ∧ q.meaning s :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (q r source sr rr a) : assess q r source sr rr a = .ok false ↔
    ∃ s, inspect r source sr rr a = .ok s ∧ ¬ q.meaning s :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (q r source sr rr a reason) : assess q r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ExceptionType.Source
