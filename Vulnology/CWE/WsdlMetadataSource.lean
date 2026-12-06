import Vulnology.Theories.Material
import Vulnology.CWE.WsdlMetadata
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.WSDL.Gallery

structure Field where
  service : String
  port : String
  operation : String
  kind : String
  part : String
  value : String
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  source_sha256 : String
  parserRevision : String
  canonicalRevision : String
  targetNamespace : String
  contract : String
  portType : String
  binding : String
  fields : List Field
  deriving Lean.FromJson

structure Authority where
  actor : String
  field : Field
  sensitive : Option Bool
  permitted : Option Bool
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  parserRevision : String
  canonicalRevision : String
  scope : String
  actor : String
  selected : Option Field
  authority : Option Authority
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongParser | wrongCanonical | wrongContract | invalidFields
  | remoteUnobserved | unknownActor | unknownField | ambiguousField | unknownAuthority
  | differentActor | differentField | unknownSensitivity | unknownPermission | unknownKind
  deriving DecidableEq, Repr

def service := "Gallery"
def port := "LocalGallery"
def operation := "PublicLabel"
def stringType := "http://www.w3.org/2001/XMLSchema#string"

def fields : List Field := [
  ⟨service,port,"","service","",service⟩,⟨service,port,"","port","",port⟩,
  ⟨service,port,"","address","","urn:example:gallery:local"⟩,⟨service,port,operation,"operation","",operation⟩,
  ⟨service,port,operation,"inputPart","color","color"⟩,⟨service,port,operation,"inputType","color",stringType⟩,
  ⟨service,port,operation,"outputPart","caption","caption"⟩,⟨service,port,operation,"outputType","caption",stringType⟩]

def kind : String → Except Error MetadataKind
  | "service" => .ok .service | "port" => .ok .port | "address" => .ok .address | "operation" => .ok .operation
  | "inputPart" => .ok .inputPart | "inputType" => .ok .inputType
  | "outputPart" => .ok .outputPart | "outputType" => .ok .outputType | _ => .error .unknownKind

structure Evidence where
  kind : MetadataKind
  sensitive : Bool
  permitted : Bool

def Evidence.model (e : Evidence) := observed e.kind true e.sensitive (some e.permitted)

def reading : SourceInspection.Rule Report Review Error Evidence where
  inspect r source sr rr a := do
    if sr != "aaff09089b313c6cfd3f4b2ae7f5fedba961bd33e634d5ac6a8e4498930f6b49" ||
        sr != r.source_sha256 || sr != a.sourceRevision || source.isEmpty || source.utf8ByteSize > 32768 then throw .wrongSource
    if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
    if !SourceDigest.isSha256 r.parserRevision || r.parserRevision != a.parserRevision then throw .wrongParser
    if !SourceDigest.isSha256 r.canonicalRevision || r.canonicalRevision != a.canonicalRevision then throw .wrongCanonical
    if r.format != "witness-wsdl-metadata/1" || r.targetNamespace != "urn:example:gallery:contract" ||
        r.contract != service || r.portType != "GalleryPort" || r.binding != "GalleryBinding" then throw .wrongContract
    if r.fields != fields then throw .invalidFields
    if a.scope != "local-read" then throw .remoteUnobserved
    if a.actor != "local-xml-reader" then throw .unknownActor
    let f ← CheckedInput.require .unknownField a.selected
    let item ← CheckedInput.lookupUnique .unknownField .ambiguousField f (r.fields.map fun row => (row,row))
    let auth ← CheckedInput.require .unknownAuthority a.authority
    if auth.actor != a.actor then throw .differentActor
    if auth.field != item then throw .differentField
    let k ← kind item.kind
    let sensitive ← CheckedInput.require .unknownSensitivity auth.sensitive
    let permitted ← CheckedInput.require .unknownPermission auth.permitted
    return ⟨k,sensitive,permitted⟩
  meaning e := ExposureOfWSDLFileContainingSensitiveInformation e.model () () () () e.kind
  decideMeaning e := decidable_of_iff _ (observed_decision e.kind true e.sensitive (some e.permitted)).symm

end CWE.WSDL.Gallery
