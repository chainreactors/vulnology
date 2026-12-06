import Vulnology.Theories.Material
import Vulnology.CWE.PasswordEntry
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

namespace CWE.PasswordEntrySource

structure Input where
  id : String
  type : String
  style : Option String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  browser : String
  inputs : List Input
  control : String
  security : String
  empty : String
  narrow : List String
  wide : List String
  deriving Lean.FromJson

structure FieldPurpose where
  control : String
  password : Bool
  reportRevision : String
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  purposes : List FieldPurpose
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingBrowser | differentSource | invalidDocument | differentControl
  | missingApproval | missingPurpose | ambiguousPurpose | differentReport
  | invalidFrames | inconsistentRendering | unsupportedRendering | unknownPrefix
  deriving DecidableEq

private def Input.line (input : Input) : String :=
  let style := input.style.elim "" (fun value => " style=\"-webkit-text-security:" ++ value ++ "\"")
  "<input id=\"" ++ input.id ++ "\" type=\"" ++ input.type ++ "\"" ++ style ++ ">\n"

private def Input.supported (input : Input) : Bool :=
  !input.id.isEmpty && input.id.length ≤ 24 && input.id.toList.all (fun c => 'a' ≤ c && c ≤ 'z') &&
    ["text", "password"].contains input.type && [none, some "disc", some "none"].contains input.style

private def Report.checkDocument (r : Report) (html : String) : Except Error Unit := do
  if r.inputs.isEmpty || r.inputs.length > 12 || !(r.inputs.map (·.id)).Nodup || !r.inputs.all Input.supported then
    throw .invalidDocument
  let document := "<!doctype html>\n<meta charset=\"utf-8\">\n" ++ String.join (r.inputs.map Input.line)
  if html != document then throw .invalidDocument

private def Report.echo (r : Report) : Except Error EntryEcho := do
  let valid := fun frames : List String =>
    frames.length == 4 && (r.empty :: frames).all SourceDigest.isSha256 && decide (r.empty :: frames).Nodup
  if !valid r.narrow || !valid r.wide then throw .invalidFrames
  match r.security with
  | "none" =>
    if !(r.narrow.zip r.wide).all (fun (a, b) => a != b) then throw .inconsistentRendering
    return .literal
  | "disc" =>
    if r.narrow != r.wide then throw .inconsistentRendering
    return .substituted
  | _ => throw .unsupportedRendering

/-- The information identity denotes the selected synthetic narrow-character
prefix in this source control. Its carrier is the actual focus-time raster. -/
structure Sample where
  revision : String
  control : String
  length : Nat

abbrev Evidence := PasswordEntry Sample String

def inspect (r : Report) (html sr rr control : String) (length : Nat) (approval : Option Approval) :
    Except Error Evidence := do
  if r.format != "witness-password-entry/1" then throw .wrongFormat
  if r.browser.isEmpty then throw .missingBrowser
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  r.checkDocument html
  if r.control != control || !(r.inputs.any (fun input => input.id == control)) then throw .differentControl
  let purpose ← CheckedInput.lookupUnique .missingPurpose .ambiguousPurpose control (a.purposes.map fun f => (f.control, f))
  if purpose.reportRevision != rr then throw .differentReport
  let echo ← r.echo
  if length == 0 then throw .unknownPrefix
  let frame ← CheckedInput.require .unknownPrefix r.narrow[length - 1]?
  return ⟨⟨sr, control, length⟩, frame, purpose.password, some echo⟩

def assess (r html sr rr control length a) :=
  (inspect r html sr rr control length a).map PasswordEntry.unmasked

theorem positive_iff (r html sr rr control length a) : assess r html sr rr control length a = .ok true ↔
    ∃ e, inspect r html sr rr control length a = .ok e ∧ MissingPasswordFieldMasking e :=
  CheckedAssessment.positive_iff _ _ _ PasswordEntry.visible_iff

theorem negative_iff (r html sr rr control length a) : assess r html sr rr control length a = .ok false ↔
    ∃ e, inspect r html sr rr control length a = .ok e ∧ ¬ MissingPasswordFieldMasking e :=
  CheckedAssessment.negative_iff _ _ _ PasswordEntry.visible_iff

theorem error_iff (r html sr rr control length a err) : assess r html sr rr control length a = .error err ↔
    inspect r html sr rr control length a = .error err := CheckedAssessment.error_iff _ _ _

end CWE.PasswordEntrySource
