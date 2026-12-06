import Vulnology.Theories.Material
import Vulnology.CWE.PackageScope
import Vulnology.CWE.JavaObjectMethod
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourceTextFields

namespace CWE.PackageRead

open JavaObjectMethod

structure Report extends Header where
  packageName : String
  packageSpan : SourceByteSpan
  ownerHeader : SourceByteSpan
  ownerBody : SourceByteSpan
  fieldOwner : String
  field : String
  fieldStart : Nat
  fieldSite : Nat
  packageAccess : Bool
  staticField : Bool
  receiver : String
  readSite : Nat
  deriving Lean.FromJson

/-- Ordinary use and security enforced on another basis are distinct reviews. -/
inductive Purpose where | ordinary | otherControl | packageMembership
  deriving DecidableEq, Lean.FromJson

structure Review extends Approval where
  packageName : String
  declaringType : String
  field : String
  goal : String
  purpose : Option Purpose
  confined : Option Bool
  independent : Option Bool
  deriving Lean.FromJson

inductive Error where
  | source (reason : JavaObjectMethod.Error) | missingReview | wrongPackage | wrongResource
  | invalidDeclaration | invalidRead | missingGoal | unknownPurpose | unknownMembership | unknownControl
  | inconsistentReliance
  deriving DecidableEq

structure Evidence where
  packageAccess : Bool
  purpose : Purpose
  confined : Bool
  independent : Bool

def Evidence.model (e : Evidence) : PackageBoundary Unit Unit Unit where
  requires _ _ := e.purpose ≠ .ordinary
  packageScope _ _ := e.packageAccess = true
  reliesOnMembership _ _ _ := e.purpose = .packageMembership
  confinesMembership _ _ := e.confined = true
  independentControl _ _ := e.independent = true

abbrev Evidence.meaning (e : Evidence) := RelianceOnPackageLevelScope e.model () () ()

private def identifier (name : String) := SourceByteSpan.identifier name 0 name

private def slice (source : String) (first last : Nat) := (SourceByteSpan.mk first last).read source

private def words (text : String) : List String :=
  ((SourceTextFields.split Char.isWhitespace text.toList).filter (!·.isEmpty)).map String.mk

private def qualifiedParts (text : String) := (SourceTextFields.split (· == '.') text.toList).map String.mk

private def Report.checkDeclaration (r : Report) (source : String) : Bool := Id.run do
  let some prefixText := slice source 0 r.fieldStart | return false
  let some headerText := slice source r.fieldStart r.fieldSite | return false
  let some preceding := (prefixText.toList.reverse.dropWhile Char.isWhitespace).head? | return false
  if !['{', ';', '}'].contains preceding then return false
  let some owner := r.ownerHeader.read source | return false
  if r.ownerHeader.end_byte + 1 != r.ownerBody.start_byte || !r.ownerBody.bracedBody source ||
      !r.ownerBody.containsSpan ⟨r.fieldStart, r.fieldSite + r.field.utf8ByteSize⟩ ||
      ![["public", "class", r.fieldOwner], ["public", "final", "class", r.fieldOwner],
        ["final", "public", "class", r.fieldOwner]].contains (words owner) then return false
  let modifiers := match r.packageAccess, r.staticField with
    | true, false => [["int"]]
    | true, true => [["static", "int"]]
    | false, false => [["public", "int"]]
    | false, true => [["public", "static", "int"], ["static", "public", "int"]]
  return modifiers.contains (words headerText) && SourceByteSpan.identifier source r.fieldSite r.field

private def Report.checkRead (r : Report) (source : String) : Bool := Id.run do
  let some prefixText := slice source r.body.start_byte r.readSite | return false
  let some suffixText := slice source (r.readSite + r.field.utf8ByteSize) r.body.end_byte | return false
  let [beforeDot, afterDot] := qualifiedParts prefixText | return false
  return words beforeDot == ["return", r.receiver] && afterDot.toList.all Char.isWhitespace &&
    words suffixText == [";"] && identifier r.receiver && (!r.staticField || r.receiver == r.fieldOwner)

def inspect (r : Report) (source sr rr : String) (a : Option Review) : Except Error Evidence := do
  let review ← CheckedInput.require .missingReview a
  (r.check "witness-java-package-read/1" source sr rr (some review.toApproval)).mapError Error.source
  let parts := qualifiedParts r.method.owner
  if r.packageName != review.packageName || r.packageSpan.read source != some r.packageName ||
      !(qualifiedParts r.packageName).all identifier || parts.dropLast != qualifiedParts r.packageName then
    throw .wrongPackage
  if !identifier r.fieldOwner || parts.getLast? == some r.fieldOwner || r.field != review.field ||
      review.declaringType != r.packageName ++ "." ++ r.fieldOwner then throw .wrongResource
  if !r.checkDeclaration source then throw .invalidDeclaration
  (r.token source r.methodSite r.readSite r.field).mapError Error.source
  if !r.checkRead source then throw .invalidRead
  if review.goal.toList.all Char.isWhitespace then throw .missingGoal
  let purpose ← CheckedInput.require .unknownPurpose review.purpose
  let confined ← CheckedInput.require .unknownMembership review.confined
  let independent ← CheckedInput.require .unknownControl review.independent
  if purpose == .packageMembership && !r.packageAccess then throw .inconsistentReliance
  return ⟨r.packageAccess, purpose, confined, independent⟩

def Evidence.test (e : Evidence) := e.packageAccess && decide (e.purpose = .packageMembership) &&
  !e.confined && !e.independent

theorem correct (e : Evidence) : e.test = true ↔ e.meaning := by
  obtain ⟨scope, purpose, confined, independent⟩ := e
  cases purpose <;> simp [Evidence.test, Evidence.meaning, RelianceOnPackageLevelScope, Evidence.model, and_assoc]

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.PackageRead
