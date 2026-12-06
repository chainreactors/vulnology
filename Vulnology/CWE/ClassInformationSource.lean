import Vulnology.Theories.Material
import Vulnology.CWE.ClassInformationObservation
import Vulnology.CWE.JavaObjectMethod
import Vulnology.Theories.JavaIdentifier
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ClassInformation.Source

open JavaObjectMethod

structure Field where
  name : String
  site : Nat
  instanceField : Bool
  transientField : Bool
  deriving Lean.FromJson

structure Report extends Header where
  parent : String
  baseMarkers : List String
  markers : List String
  fields : List Field
  hook : String
  cloneable : Bool
  serializable : Bool
  deriving Lean.FromJson

structure Classification where
  name : String
  site : Nat
  sensitive : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  scope : SourcePolicy.Scope
  owner : String
  classification : List Classification
  deriving Lean.FromJson

inductive Error where
  | compiler (cause : JavaObjectMethod.Error)
  | differentScope | differentOwner | differentMethod | invalidMarkers | differentEligibility
  | invalidFields | differentFieldSite | unsupportedHook | differentSource
  | missingClassification | duplicateClassification | unknownSensitivity | extraClassification
  deriving DecidableEq

private def cloneMarker := "java.lang.Cloneable"
private def serialMarker := "java.io.Serializable"

private def interfaces (names : List String) : Except Error String := do
  if !names.Nodup || !names.all (fun n => n == cloneMarker || n == serialMarker) then throw .invalidMarkers
  return if names.isEmpty then "" else " implements " ++ String.intercalate ", " names

private def classHeader (r : Report) : Except Error String := do
  if !JavaSource.identifier r.method.owner.toList true then throw .differentOwner
  let base ← interfaces r.baseMarkers
  let direct ← interfaces r.markers
  let inherited := !r.parent.isEmpty
  if inherited then
    if !JavaSource.identifier r.parent.toList true || r.parent == r.method.owner then throw .differentOwner
  else if !r.baseMarkers.isEmpty then throw .invalidMarkers
  let has := fun n => r.markers.contains n || r.baseMarkers.contains n
  if r.cloneable != has cloneMarker || r.serializable != has serialMarker then throw .differentEligibility
  let parent := if inherited then "class " ++ r.parent ++ base ++ " {}\n" else ""
  let extension := if inherited then " extends " ++ r.parent else ""
  return parent ++ "final class " ++ r.method.owner ++ extension ++ direct ++ " {\n"

private def fieldLine (prior : String) (f : Field) (label : String) : Except Error String := do
  if !JavaSource.identifier f.name.toList false || (!f.instanceField && f.transientField) then throw .invalidFields
  let modifier := if !f.instanceField then "static " else if f.transientField then "transient " else ""
  let start := prior ++ "    private " ++ modifier ++ "String "
  if start.utf8ByteSize != f.site then throw .differentFieldSite
  return start ++ f.name ++ " = \"" ++ label ++ "\";\n"

private def hookSource : String → Except Error (String × Bool)
  | "absent" => .ok ("",false)
  | "otherSignature" => .ok ("    private void writeObject() {}\n",false)
  | "refuses" => .ok ("    private void writeObject(java.io.ObjectOutputStream output) throws java.io.IOException {\n" ++
                      "        throw new java.io.NotSerializableException();\n    }\n",true)
  | _ => .error .unsupportedHook

private def classified (rows : List Classification) (stream : Bool) (f : Field) : Except Error Item := do
  let entry ← CheckedInput.lookupUnique .missingClassification .duplicateClassification (f.name,f.site)
    (rows.map fun r => ((r.name,r.site),r.sensitive))
  let sensitive ← CheckedInput.require .unknownSensitivity entry
  return ⟨⟨f.site,f.instanceField,stream && f.instanceField && !f.transientField,true,true,true⟩,sensitive⟩

private def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-java-class-information/1" src sr rr (some a.toApproval)).mapError Error.compiler
  if a.owner != r.method.owner then throw .differentOwner
  if a.scope.language != "java" || a.scope.revision != sr || a.scope.callable != a.owner ++ ".edition" then throw .differentScope
  if r.method.name != "edition" || r.method.arity != 0 || r.method.role != .ordinary then throw .differentMethod
  let header ← classHeader r
  let [first,second] := r.fields | throw .invalidFields
  if first.name == second.name then throw .invalidFields
  let firstLine ← fieldLine header first "red"
  let fields ← fieldLine firstLine second "blue"
  let (hook,denied) ← hookSource r.hook
  let method := fields ++ hook ++ "    public int "
  let body := method ++ "edition() {"
  let last := body ++ " return 1; "
  if src != last ++ "}\n}\n" || r.methodSite != method.utf8ByteSize || r.body.start_byte != body.utf8ByteSize ||
      r.body.end_byte != last.utf8ByteSize then throw .differentSource
  let items ← r.fields.mapM (classified a.classification (r.serializable && !denied))
  if a.classification.length != items.length then throw .extraClassification
  return ⟨r.cloneable,r.serializable,some denied,items⟩

def rule (k : Transfer) : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.finding k
  decideMeaning _ := inferInstance

def cloneRule := rule .cloning
def serializationRule := rule .serialization

/-- Eligibility of a classified field for default serialization is a source
property. An actual later output needs separate evidence. -/
def defaultStreamRule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning e := e.sensitiveStreamField = true
  decideMeaning _ := inferInstance

end CWE.ClassInformation.Source
