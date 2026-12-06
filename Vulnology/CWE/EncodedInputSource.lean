import Vulnology.Theories.Material
import Vulnology.CWE.EncodedInput
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.EncodedInput.Source

structure Policy where
  scope : SourcePolicy.Scope
  reportRevision : String
  pythonRevision : String
  sphere : String
  primary : Option Scheme
  valid : Option (List Scheme)
  original : String
  requirement : Option Requirement
  equivalent : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentReceiver | differentSource | differentReport | differentRuntime | differentSphere | differentOriginal
  | unknownSphereCodecs | invalidSphereCodecs | unknownHandling | unknownMeaning | ambiguousMeaning
  | codecIdentity | differentBytes | unsupportedText | unsupportedConversion | differentOutput
  | differentSites | differentFragments | differentBoundary | differentRejection | unknownNormalization
  deriving DecidableEq

def scheme : String → Except Error Scheme
  | "utf8" | "utf-8" => .ok .utf8
  | "iso8859-1" | "latin-1" | "latin_1" => .ok .latin1
  | "ascii" => .ok .ascii
  | _ => .error .codecIdentity

def canonical : Scheme → String
  | .utf8 => "utf-8" | .latin1 => "iso8859-1" | .ascii => "ascii"

structure Part where
  text : String
  argument : String
  selected : String
  bytes : List Nat
  deriving Lean.FromJson

def encoded (s : Scheme) (text : String) : Except Error (List Nat) := do
  if s = .utf8 then return (text.toList.flatMap String.utf8EncodeChar).map UInt8.toNat
  let bytes := text.toList.map Char.toNat
  let limit := if s = .ascii then 128 else 256
  if bytes.any (· ≥ limit) then throw .unsupportedText
  return bytes

def Part.check (p : Part) : Except Error Scheme := do
  let s ← scheme p.argument
  if canonical s != p.selected then throw .codecIdentity
  if p.bytes != (← encoded s p.text) then throw .differentBytes
  return s

/-- The admitted frames cover Latin-1, ASCII and UTF-8 using the original
UTF-8 text or its ASCII subset. Other cross-codec UTF-8 inputs need a decoder. -/
def decoded (p : Part) (sent target : Scheme) : Except Error (Option String) := do
  if target = sent then return some p.text
  match target with
  | .latin1 => return some (String.mk (p.bytes.map Char.ofNat))
  | .ascii =>
    if p.bytes.any (· ≥ 128) then return none
    return some (String.mk (p.bytes.map Char.ofNat))
  | .utf8 =>
    if p.bytes.any (· ≥ 128) then throw .unsupportedConversion
    return some (String.mk (p.bytes.map Char.ofNat))

def rule (facet : Aspect) (policy : Approval → Policy)
    (read : Report → String → String → Approval → Except Error Contents) :
    SourceInspection.Rule Report Approval Error Observation where
  inspect r source sr rr a := do
    let p := policy a
    if !SourceDigest.isSha256 sr || p.scope != ⟨"python",sr,"receive"⟩ then throw .differentSource
    if !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .differentReport
    if p.sphere != "palette-display" then throw .differentSphere
    let payload ← read r source sr a
    if p.original != payload.original then throw .differentOriginal
    if facet = .alternate then
      let primary ← CheckedInput.require .unknownSphereCodecs p.primary
      let valid ← CheckedInput.require .unknownSphereCodecs p.valid
      if !valid.Nodup || !valid.contains primary then throw .invalidSphereCodecs
    let equivalent ← CheckedInput.require .unknownMeaning p.equivalent
    if !equivalent.Nodup then throw .ambiguousMeaning
    return ⟨payload,p.primary,p.valid,← CheckedInput.require .unknownHandling p.requirement,equivalent⟩
  meaning e := e.meaning facet
  decideMeaning _ := inferInstance

end CWE.EncodedInput.Source
