import Vulnology.Theories.Material
import Vulnology.Theories.Decimal
import Vulnology.CWE.PlatformMeasurement
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

namespace CWE.PlatformLayout.Source

structure Row where
  target : Target
  pointerBytes : Nat
  elementBytes : Nat
  resultBytes : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  provider_sha256 : String
  client_sha256 : String
  compiler_sha256 : String
  linker_sha256 : String
  runtime_sha256 : String
  probe_sha256 : String
  runner_sha256 : String
  function : String
  entry : String
  providerSite : Nat
  sizeofSite : Nat
  elementSite : Nat
  extentSite : Nat
  prototypeSite : Nat
  entrySite : Nat
  callSite : Nat
  element : String
  extent : Nat
  layouts : List Row
  deriving Lean.FromJson

structure Receipt where
  providerRevision : String
  clientRevision : String
  reportRevision : String
  function : String
  entry : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | invalidToolDigest | missingApproval | differentSource | differentReplay | differentEntry
  | wrongSite | wrongExtent | unsupportedElement | targetSet | inconsistentLayout | missingContract
  deriving DecidableEq

abbrev validDigest := SourceDigest.isSha256

private def extentAt (source : String) (site extent : Nat) : Bool :=
  match SourceByteCursor.advance true source.toList site [] with
  | none => false
  | some (preceding, rest) =>
    !(preceding.getLast?.any Char.isDigit) && Decimal.parseNatural (rest.takeWhile Char.isDigit) == some extent

def Row.consistent (row : Row) (extent : Nat) : Bool :=
  row.pointerBytes == (match row.target with | .wasm32 => 4 | .wasm64 => 8) &&
    0 < row.elementBytes && row.resultBytes == extent * row.elementBytes

private def sizes (r : Report) : Except Error Sizes := do
  let (left, right) ← CheckedInput.require .targetSet (Target.pair (·.target) r.layouts)
  if !left.consistent r.extent || !right.consistent r.extent then throw .inconsistentLayout
  return ⟨left.elementBytes, right.elementBytes, left.resultBytes, right.resultBytes⟩

def read (r : Report) (provider client pr cr rr : String) (approval : Option Receipt) : Except Error Sizes := do
  if r.format != "witness-c-array-layout/1" then throw .wrongFormat
  if ![r.compiler_sha256, r.linker_sha256, r.runtime_sha256, r.probe_sha256, r.runner_sha256].all validDigest then
    throw .invalidToolDigest
  let a ← CheckedInput.require .missingApproval approval
  if r.provider_sha256 != pr || a.providerRevision != pr || r.client_sha256 != cr || a.clientRevision != cr then
    throw .differentSource
  if a.reportRevision != rr then throw .differentReplay
  if r.function == r.entry || a.function != r.function || a.entry != r.entry then throw .differentEntry
  let element ← CheckedInput.require .unsupportedElement
    (["char", "short", "int", "long"].find? fun name => r.element == "unsigned " ++ name)
  if !SourceByteSpan.identifier provider r.providerSite r.function ||
      !SourceByteSpan.identifier provider r.sizeofSite "sizeof" || !SourceByteSpan.identifier provider r.elementSite element ||
      !SourceByteSpan.identifier client r.prototypeSite r.function || !SourceByteSpan.identifier client r.entrySite r.entry ||
      !SourceByteSpan.identifier client r.callSite r.function ||
      !(r.providerSite < r.sizeofSite && r.sizeofSite < r.elementSite && r.elementSite < r.extentSite &&
        r.prototypeSite < r.entrySite && r.entrySite < r.callSite) then throw .wrongSite
  if r.extent == 0 || 9999 < r.extent || !extentAt provider r.extentSite r.extent then throw .wrongExtent
  sizes r

end CWE.PlatformLayout.Source
