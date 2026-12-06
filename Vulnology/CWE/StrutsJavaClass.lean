import Vulnology.Theories.Material
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.JavaIdentifier
import Vulnology.Theories.SourcePolicy

namespace CWE.Struts.JavaClass

structure Field where
  site : Nat
  name : String
  access : String
  staticFlag : Bool
  finalFlag : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  compiler : JavaObjectMethod.Compiler
  «package» : String
  owner : String
  parent : String
  lineage : List String
  isActionForm : Bool
  isValidatorForm : Bool
  fields : List Field
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentCompiler | invalidClass
  | invalidField | differentHierarchy | differentClassification
  deriving DecidableEq

def actionForm := "org.apache.struts.action.ActionForm"
def validatorForm := "org.apache.struts.validator.ValidatorForm"
def dynaValidatorForm := "org.apache.struts.validator.DynaValidatorForm"
def validatorRoots := [validatorForm,dynaValidatorForm]
def Report.qualified (r : Report) := r.package ++ "." ++ r.owner

def parents (s : String) : Option (List String) :=
  if s == "java.lang.Object" then some [s]
  else if s == actionForm then some [s,"java.lang.Object"]
  else if s == validatorForm then some [s,actionForm,"java.lang.Object"]
  else if s == dynaValidatorForm then some [s,"org.apache.struts.action.DynaActionForm",actionForm,"java.lang.Object"]
  else none

def inspect (r : Report) (source sr rr expectedReport : String) (approved : JavaObjectMethod.Compiler) :
    Except Error Unit := do
  if r.format != "witness-struts-class/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != expectedReport then throw .differentReport
  if !r.compiler.matches approved 11 then throw .differentCompiler
  if !r.package.toList.head?.any Char.isLower || r.package.length > 24 ||
      !r.package.toList.all (fun c => c.isLower || c.isDigit) || !JavaSource.identifier r.package.toList false ||
      !JavaSource.identifier r.owner.toList true || source.utf8ByteSize > 32768 || r.fields.length > 64 then
    throw .invalidClass
  let some bases := parents r.parent | throw .differentHierarchy
  if r.lineage != r.qualified :: bases then throw .differentHierarchy
  if r.isActionForm != bases.contains actionForm ||
      r.isValidatorForm != (validatorRoots.any bases.contains) then
    throw .differentClassification
  if !(r.fields.map (·.name)).Nodup then throw .invalidField
  let mut text := "package " ++ r.package ++ ";\n\npublic class " ++ r.owner ++ " extends " ++ r.parent ++ " {\n"
  for f in r.fields do
    if !JavaSource.identifier f.name.toList false || !["","private","protected","public"].contains f.access then
      throw .invalidField
    text := text ++ "    " ++ (if f.access == "" then "" else f.access ++ " ") ++
      (if f.staticFlag then "static " else "") ++ (if f.finalFlag then "final " else "") ++ "int "
    if f.site != text.utf8ByteSize then throw .invalidField
    text := text ++ f.name ++ " = 0;\n"
  if source != text ++ "}\n" then throw .differentSource

end CWE.Struts.JavaClass
