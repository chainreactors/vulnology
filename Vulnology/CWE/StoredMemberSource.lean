import Vulnology.Theories.Material
import Vulnology.CWE.StoredMembers
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.StoredMembers.Source

inductive WriteResult where | written | rejected (className : String)
  deriving Lean.FromJson, DecidableEq

def WriteResult.succeeded : WriteResult → Bool
  | .written => true
  | .rejected _ => false

structure Field where
  name : String
  site : Nat
  typeName : String
  instanceField : Bool
  transientField : Bool
  streamField : Bool
  typeWritable : Bool
  present : Bool
  writeResult : WriteResult
  deriving Lean.FromJson

def Field.member (f : Field) : Member :=
  ⟨f.site, f.instanceField, f.streamField, f.typeWritable, f.present, f.writeResult.succeeded⟩

structure Report where
  format : String
  source_sha256 : String
  java_sha256 : String
  compiler_driver_sha256 : String
  inspector_sha256 : String
  jdk : String
  release : Nat
  owner : String
  ownerSite : Nat
  ownerEnd : Nat
  serializable : Bool
  writeResult : WriteResult
  fieldCount : Nat
  fields : List Field
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  owner : String
  fields : List String
  policy : Policy
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingToolchain | missingApproval | differentSource | differentReplay | differentOwner
  | wrongDeclaration | incompleteFields | duplicateField | invalidField (site : Nat)
  | descriptorMismatch (site : Nat) | fieldWriteMismatch (site : Nat) | ownerWriteMismatch
  deriving DecidableEq

def Report.evidence (r : Report) (p : Policy) : Evidence :=
  ⟨r.serializable, r.fields.map Field.member, p⟩

abbrev storedValues := defaultStreamValues

/-- The protocol is default serialization of the supported final, data-only classes.
When an eligible root fails, the exact named failure must come from a persisted member. -/
def Report.writeConsistent (r : Report) : Bool :=
  if r.serializable then
    (r.writeResult.succeeded == !(r.evidence storedValues).test) &&
      match r.writeResult with
      | .written => true
      | .rejected n => r.fields.any fun f => f.streamField && f.present && f.writeResult == .rejected n
  else r.writeResult == .rejected r.owner

theorem stored_values_iff_write_rejected (r : Report) (eligible : r.serializable = true)
    (checked : r.writeConsistent = true) :
    (r.evidence storedValues).meaning ↔ r.writeResult.succeeded = false := by
  rw [← Evidence.correct]
  cases h : (r.evidence storedValues).test <;> cases w : r.writeResult.succeeded <;>
    simp_all [Report.writeConsistent]

private def checkField (r : Report) (source : String) (f : Field) : Except Error Unit := do
  if !(r.ownerSite < f.site && f.site < r.ownerEnd) || f.typeName.isEmpty ||
      !SourceByteSpan.identifier source f.site f.name then throw (.invalidField f.site)
  if f.streamField != (r.serializable && f.instanceField && !f.transientField) then
    throw (.descriptorMismatch f.site)
  let expected := if f.present && !f.typeWritable then WriteResult.rejected f.typeName else .written
  if f.writeResult != expected then throw (.fieldWriteMismatch f.site)

def inspect (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-java-serialized-members/1" || r.release != 17 then throw .wrongFormat
  if r.jdk.isEmpty || ![r.java_sha256, r.compiler_driver_sha256, r.inspector_sha256].all SourceDigest.isSha256 then
    throw .missingToolchain
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReplay
  if a.owner != r.owner then throw .differentOwner
  if !SourceByteSpan.identifier source r.ownerSite r.owner || r.ownerSite ≥ r.ownerEnd ||
      (SourceByteSpan.mk (r.ownerEnd - 1) r.ownerEnd).read source != some "}" then throw .wrongDeclaration
  let names := r.fields.map (·.name)
  if !names.Nodup || !(r.fields.map (·.site)).Nodup || !a.fields.Nodup then throw .duplicateField
  if names.length != r.fieldCount || a.fields.length != names.length || !names.all a.fields.contains then
    throw .incompleteFields
  r.fields.forM (checkField r source)
  if !r.writeConsistent then throw .ownerWriteMismatch
  return r.evidence a.policy

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.StoredMembers.Source
