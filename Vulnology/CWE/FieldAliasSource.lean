import Vulnology.Theories.Material
import Vulnology.CWE.FieldAliasObservation
import Vulnology.CWE.JavaObjectMethod
import Vulnology.Theories.JavaIdentifier
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceJsonObservation

namespace CWE.FieldAlias.Source

open JavaObjectMethod

structure Field where
  name : String
  visibility : String
  fixed : Bool
  site : Nat
  deriving Lean.FromJson

structure CallFields extends Header where
  «type» : String
  fields : List Field
  access : String
  assignment : Bool
  origin : String
  target : String
  copy : Bool
  operandSite : Nat
  before : List Nat
  input : Nat
  after : List Nat
  deriving Lean.FromJson

structure Report extends CallFields where
  returned : Option (Option Nat)

instance : Lean.FromJson Report where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← SourceJson.observedField json "returned"⟩

structure Review extends Approval where
  scope : SourcePolicy.Scope
  field : String
  fieldSite : Nat
  publicRetains : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (cause : JavaObjectMethod.Error)
  | differentScope | unsupportedDeclaration | unknownVisibility | unknownField | differentField
  | differentBody | differentSite | differentIdentity | missingReturnObservation | missingPublicOrigin
  deriving DecidableEq

private def visibility : String → Except Error Encapsulation.Visibility
  | "public" => .ok .publicAccess
  | "private" => .ok .privateAccess
  | _ => .error .unknownVisibility

private def appendField (f : Field) (start typ init : String) : Except Error String := do
  let _ ← visibility f.visibility
  if !JavaSource.identifier f.name.toList false then throw .unsupportedDeclaration
  let prefixText := start ++ "    " ++ f.visibility ++ (if f.fixed then " final " else " ") ++ typ ++ " "
  if f.site != prefixText.utf8ByteSize then throw .differentSite
  return prefixText ++ f.name ++ " = " ++ init ++ ";\n"

private def locate (one two : Field) (name : String) : Except Error (Nat × Field) :=
  if name = one.name then .ok (0,one) else if name = two.name then .ok (1,two) else .error .unknownField

private def inspect (checkPublicOrigin : Bool) (r : Report) (src sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-java-field-alias/1" src sr rr (some a.toApproval)).mapError Error.header
  if a.scope.language != "java" || a.scope.revision != sr || a.scope.callable != r.method.owner ++ "." ++ r.method.name
    then throw .differentScope
  let [one,two] := r.fields | throw .unsupportedDeclaration
  let array := r.type == "int[]"
  if (!array && r.type != "java.lang.String") || (r.copy && !array) ||
      !JavaSource.identifier r.method.owner.toList true || !JavaSource.identifier r.method.name.toList false ||
      one.name = two.name || r.method.role != .ordinary then throw .unsupportedDeclaration
  let (ordinal,selected) ← locate one two a.field
  if a.fieldSite != selected.site then throw .differentField
  let fieldVisibility ← visibility selected.visibility
  let methodVisibility ← visibility r.access
  let start := "public class " ++ r.method.owner ++ " {\n"
  let first ← appendField one start r.type (if array then "new int[]{2}" else "\"red\"")
  let declarations ← appendField two first r.type (if array then "new int[]{3}" else "\"blue\"")
  let methodPrefix := declarations ++ "    " ++ r.access ++ " " ++ (if r.assignment then "void" else r.type) ++ " "
  if r.methodSite != methodPrefix.utf8ByteSize then throw .differentSite
  let args := if r.assignment then r.type ++ " " ++ r.origin else ""
  let body := methodPrefix ++ r.method.name ++ "(" ++ args ++ ") {"
  let (slot,statement,expression) ← if r.assignment then do
    let (pos,field) ← locate one two r.target
    if r.method.arity != 1 || field.fixed || !JavaSource.identifier r.origin.toList false then throw .unsupportedDeclaration
    pure (pos,"this." ++ field.name ++ " = ",r.origin)
   else do
    let (pos,field) ← locate one two r.origin
    if r.method.arity != 0 || !r.target.isEmpty then throw .unsupportedDeclaration
    pure (pos,"return ","this." ++ field.name)
  let prefixText := body ++ "\n        " ++ statement
  let endText := prefixText ++ expression ++ (if r.copy then ".clone()" else "") ++ ";\n    "
  if r.body != ⟨body.utf8ByteSize,endText.utf8ByteSize⟩ || r.operandSite != prefixText.utf8ByteSize then throw .differentSite
  if src != endText ++ "}\n}\n" then throw .differentBody
  if r.before != [0,1] || r.input != 2 then throw .differentIdentity
  let returned ← CheckedInput.require .missingReturnObservation r.returned
  if r.assignment then
    let stored := if r.copy then 3 else r.input
    if returned.isSome || r.after != (if slot = 0 then [stored,1] else [0,stored]) then throw .differentIdentity
    let publicInput ← if checkPublicOrigin && array && fieldVisibility == .privateAccess && ordinal == slot && !r.copy then do
      let held ← CheckedInput.require .missingPublicOrigin a.publicRetains
      pure (if held then some r.input else none)
     else pure none
    return ⟨methodVisibility,fieldVisibility,array,ordinal,none,
      if ordinal = slot then some stored else none,publicInput⟩
  if r.after != r.before || returned != some (if r.copy then 3 else slot) then throw .differentIdentity
  return ⟨methodVisibility,fieldVisibility,array,ordinal,returned,none,none⟩

def returnRule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect false
  meaning e := PrivateDataStructureReturnedFromPublicMethod e.model
  decideMeaning _ := inferInstance

def assignmentRule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect true
  meaning e := PublicDataAssignedToPrivateArrayTypedField e.model
  decideMeaning _ := inferInstance

end CWE.FieldAlias.Source
