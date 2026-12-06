import Vulnology.Theories.Material
import Vulnology.CWE.IoControlContract
import Vulnology.CWE.Win64Data
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.IOControl.Catalog
open Win64Data

structure Row where
  key : Nat
  code : Nat
  deviceType : Nat
  function : Nat
  method : Nat
  access : Nat
  deriving Lean.FromJson, DecidableEq

structure Report extends Toolchain where
  format : String
  source_sha256 : String
  «section» : String
  site : Nat
  records : List Row
  deriving Lean.FromJson

structure Permission where
  key : Nat
  code : Nat
  restricted : Option Bool
  requiredAccess : Option Nat
  deriving Lean.FromJson

structure Review extends Toolchain where
  scope : SourcePolicy.Scope
  reportRevision : String
  «section» : String
  selected : Nat
  policy : Option Permission
  deriving Lean.FromJson

inductive Error where
  | source | report | toolchain | section | site | bits | catalog | unknownKey | unknownPolicy
  | otherControl | unknownRestriction | unknownRights | unsupportedRights | unobservedEnforcement
  deriving DecidableEq

structure Declaration where
  code : Nat
  access : Nat
  transfer : Transfer

/-- The sole admitted transfer method is buffered. An abstract implementation
with the same method cannot have a CWE-781 occurrence for this declaration. -/
def CompatibleAddressFault (d : Declaration) : Prop :=
  ∃ m : Addresses Unit, m.transfer () = d.transfer ∧ ImproperIOCTLAddressValidation m ()

theorem address_iff (d : Declaration) : CompatibleAddressFault d ↔ d.transfer = .neither := by
  constructor
  · rintro ⟨m,method,h⟩
    exact method.symm.trans h.2.1
  · intro neither
    exact ⟨missing.model,neither.symm,by decide⟩

structure Contract where
  declaration : Declaration
  required : Nat
  restricted : Bool

/-- A compatible implementation has the same independently reviewed purpose.
The access inspector returns an error where effective enforcement is unknown. -/
def CompatibleAccessFault (c : Contract) : Prop :=
  ∃ m : Interfaces Unit Unit Unit Unit, (m.restricted () () () ↔ c.restricted = true) ∧
    InsufficientIOCTLAccessControl m APICapability.request

theorem access_iff (c : Contract) : CompatibleAccessFault c ↔ c.restricted = true := by
  constructor
  · rintro ⟨m,reviewed,h⟩
    exact reviewed.mp h.2.1
  · intro restricted
    exact ⟨exposed.model,⟨fun _ => restricted,fun _ => rfl⟩,by decide⟩

def Contract.missing (c : Contract) : Prop := (c.declaration.access &&& c.required) ≠ c.required

private def expected (key access : Nat) : Row :=
  let function := 2303 + key
  ⟨key,(32864 <<< 16) ||| (access <<< 14) ||| (function <<< 2),32864,function,0,access⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Declaration := do
  if r.format != "witness-io-control-types/1" || sr != "21b057c0855732243e0efb15e28ad1f7fd9731d8276854e0636339b77f00d348" ||
      r.source_sha256 != sr || a.scope.revision != sr || a.scope.language != "c" || a.scope.callable != "edition_control_types" then throw .source
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
  if !r.toToolchain.reviewed a.toToolchain "45d5189fc6ece95e786cbf20b641821a604d6e62be5e211fbbc611e65074770c" then throw .toolchain
  if !SourceDigest.isSha256 r.«section» || a.«section» != r.«section» then throw .section
  if !SourceByteSpan.identifier source r.site a.scope.callable then throw .site
  if !(r.records.all fun row => (row.code >>> 16,(row.code >>> 2) &&& 4095,row.code &&& 3,(row.code >>> 14) &&& 3)
      == (row.deviceType,row.function,row.method,row.access)) then throw .bits
  if r.records != [expected 1 1,expected 2 1,expected 3 3,expected 4 3] then throw .catalog
  let row ← CheckedInput.require .unknownKey (r.records.find? (fun v => v.key == a.selected))
  let transfer ← match row.method with
    | 0 => pure Transfer.buffered | 1 => pure Transfer.directInput
    | 2 => pure Transfer.directOutput | 3 => pure Transfer.neither | _ => throw Error.bits
  return ⟨row.code,row.access,transfer⟩

def contract (r : Report) (source sr rr : String) (a : Review) : Except Error Contract := do
  let d ← inspect r source sr rr a
  let p ← CheckedInput.require .unknownPolicy a.policy
  if (a.selected,d.code) != (p.key,p.code) then throw .otherControl
  let restricted ← CheckedInput.require .unknownRestriction p.restricted
  let mask ← CheckedInput.require .unknownRights p.requiredAccess
  if mask < 1 || mask > 3 then throw .unsupportedRights
  return ⟨d,mask,restricted⟩

def publicDeclaration (r : Report) (source sr rr : String) (a : Review) : Except Error Contract := do
  let c ← contract r source sr rr a
  if c.restricted then throw .unobservedEnforcement
  return c

def addressRule : SourceInspection.Rule Report Review Error Declaration where
  inspect := inspect
  meaning := CompatibleAddressFault
  decideMeaning d := decidable_of_iff _ (address_iff d).symm

def accessRule : SourceInspection.Rule Report Review Error Contract where
  inspect := publicDeclaration
  meaning := CompatibleAccessFault
  decideMeaning c := decidable_of_iff _ (access_iff c).symm

def maskRule : SourceInspection.Rule Report Review Error Contract where
  inspect := contract
  meaning := Contract.missing
  decideMeaning c := inferInstanceAs (Decidable ((c.declaration.access &&& c.required) ≠ c.required))

end CWE.IOControl.Catalog
