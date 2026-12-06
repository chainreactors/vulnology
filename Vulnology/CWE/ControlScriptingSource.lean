import Vulnology.Theories.Material
import Vulnology.CWE.ControlScripting
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.Win64Data

namespace CWE.ControlScripting.Static

open Win64Data

structure Record where
  profile : Nat
  classId : String
  interfaceId : String
  status : Int
  supported : Nat
  enabled : Nat
  deriving Lean.FromJson, DecidableEq

structure Library where
  typelib : String
  classId : String
  interfaceId : String
  controlFlag : Bool
  dispatchable : Bool
  deriving Lean.FromJson, DecidableEq

structure Report extends Toolchain, Library where
  format : String
  source_sha256 : String
  «section» : String
  sourceSite : Nat
  records : List Record
  callerBit : Nat
  dataBit : Nat
  deriving Lean.FromJson

inductive Use where
  | publicPreview | restrictedCatalog
  deriving Lean.FromJson, DecidableEq

structure Occurrence where
  profile : Nat
  classId : String
  interfaceId : String
  included : Option Bool
  purpose : Option Use
  deriving Lean.FromJson

structure Review extends Toolchain, Library where
  scope : SourcePolicy.Scope
  «section» : String
  reportRevision : String
  selected : Nat
  occurrence : Option Occurrence
  deriving Lean.FromJson

inductive Error where
  | source | revision | toolchain | library | section | site | flagDefinitions | inventory | unsupportedEnabled
  | profile | unknownReview | differentOccurrence | differentInterface | failedQuery | unknownInclusion | unknownPurpose
  deriving DecidableEq

private def expected (r : Library) : List Record :=
  let atDefault := fun p status supported enabled => Record.mk p r.classId r.interfaceId status supported enabled
  [atDefault 1 0 3 2,atDefault 2 0 3 1,atDefault 3 0 1 0,atDefault 4 0 0 0,atDefault 5 (-2147467262) 0 0,
   ⟨6,r.classId,"586cfca2-52cf-4d6b-93c8-63cc55bb0304",0,3,2⟩]

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-control-scripting/1" || sr != "4488330defe4803675f73688e193e2097d35af03a2ed5c1475bbad40c3a3faea" ||
      r.source_sha256 != sr || a.scope.revision != sr || a.scope.language != "c" || a.scope.callable != "edition_options" then throw .source
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .revision
  if !r.toToolchain.reviewed a.toToolchain "f180183640888574ff5e5443b4a30a9c474336be5c54a5ba8285106eaccc4af6" then throw .toolchain
  if r.toLibrary != a.toLibrary || !SourceDigest.isSha256 r.typelib || !r.controlFlag || !r.dispatchable ||
      r.classId.isEmpty || r.interfaceId.isEmpty then throw .library
  if !SourceDigest.isSha256 r.section || r.section != a.section then throw .section
  if !SourceByteSpan.identifier source r.sourceSite a.scope.callable then throw .site
  if (r.callerBit,r.dataBit) != (1,2) then throw .flagDefinitions
  if !(r.records.all fun t => (t.enabled &&& t.supported) == t.enabled) then throw .unsupportedEnabled
  if r.records != expected r.toLibrary then throw .inventory
  let row ← CheckedInput.require .profile (r.records.find? (fun t => t.profile == a.selected))
  let c ← CheckedInput.require .unknownReview a.occurrence
  if c.profile != row.profile || c.classId != row.classId || c.classId != r.classId then throw .differentOccurrence
  if c.interfaceId != r.interfaceId || row.interfaceId != c.interfaceId then throw .differentInterface
  if row.status != 0 then throw .failedQuery
  let included ← CheckedInput.require .unknownInclusion c.included
  let purpose ← CheckedInput.require .unknownPurpose c.purpose
  let iid := Target.interface c.interfaceId
  let enabled := (row.supported &&& r.callerBit) != 0 && (row.enabled &&& r.callerBit) != 0
  return ⟨included,r.controlFlag,purpose == .restrictedCatalog,iid,if enabled then some iid else none⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := UnsafeActiveXControlMarkedSafeForScripting a.model () ()
  decideMeaning _ := inferInstance

end CWE.ControlScripting.Static
