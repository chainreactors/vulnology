import Vulnology.Theories.Material
import Vulnology.CWE.CloneDeclaration
import Vulnology.CWE.JavaCloneOrigins
import Vulnology.Theories.JavaIdentifier
import Vulnology.Theories.SourceTextFields
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CloneDeclaration.Source

open JavaObjectMethod

structure Review extends Approval where
  scope : SourcePolicy.Scope
  deriving Lean.FromJson

inductive Error where
  | compiler (cause : JavaObjectMethod.Error)
  | differentScope | unsupportedOwner | unsupportedMethod | differentHeader | differentSymbol
  deriving DecidableEq

private def ownerHeader (line owner : String) : Except Error Bool := do
  let plain := "class " ++ owner
  let marked := plain ++ " implements Cloneable"
  if line = plain ++ " {" || line = marked ++ " {" then return false
  if line = "final " ++ plain ++ " {" || line = "final " ++ marked ++ " {" then return true
  throw .unsupportedOwner

private def modifiers : List (String × Encapsulation.Visibility × Bool) :=
  [("public ",.publicAccess,false),("public final ",.publicAccess,true),
   ("protected ",.protectedAccess,false),("protected final ",.protectedAccess,true)]

private def inspect (r : Clones.Report) (src sr rr : String) (a : Review) :
    Except Error (CloneDeclaration Signature) := do
  let clone ← (Clones.inspect r src sr rr (some a.toApproval)).mapError Error.compiler
  if a.scope.language != "java" || a.scope.revision != sr || a.scope.callable != r.method.owner ++ "." ++ r.method.name then
    throw .differentScope
  let lines := (SourceTextFields.split (· == '\n') src.toList).map String.mk
  let warning := "@SuppressWarnings({\"deprecation\", \"removal\"})"
  let (preamble,rest) := if lines.head? = some warning then (warning ++ "\n",lines.drop 1) else ("",lines)
  let ownerLine :: methodLine :: _ := rest | throw .unsupportedOwner
  if !JavaSource.identifier r.method.owner.toList true || !JavaSource.identifier r.method.name.toList false then throw .unsupportedOwner
  let ownerFinal ← ownerHeader ownerLine r.method.owner
  let args ← match r.method.arity with
    | 0 => pure ""
    | 1 => pure "int shade"
    | _ => throw .unsupportedMethod
  let declaredOverride := ("    @Override ".toList).isPrefixOf methodLine.toList
  let start := "    " ++ (if declaredOverride then "@Override " else "")
  let suffix := r.method.name ++ "(" ++ args ++ ")"
  let some (prefixText,visible,fixed) := modifiers.find? (fun (words,_,_) =>
    let head := start ++ words ++ r.method.owner ++ " " ++ suffix
    methodLine = head ++ " {" || methodLine = head ++ " throws CloneNotSupportedException {") | throw .unsupportedMethod
  let prefixLine := preamble ++ ownerLine ++ "\n"
  if r.methodSite != (prefixLine ++ start ++ prefixText ++ r.method.owner ++ " ").utf8ByteSize ||
      r.body.start_byte != (prefixLine ++ methodLine).utf8ByteSize then throw .differentHeader
  -- The admitted owner extends Object directly. Only its zero-argument clone
  -- can override Object.clone; the marker is independent of method resolution.
  let isClone := r.method.name == "clone" && r.method.arity == 0
  if clone.overridesClone != isClone || (declaredOverride && !isClone) then throw .differentSymbol
  return ⟨r.method.toSignature,clone.overridesClone,visible,fixed,!ownerFinal⟩

def rule : SourceInspection.Rule Clones.Report Review Error (CloneDeclaration Signature) where
  inspect := inspect
  meaning := PublicCloneableMethodWithoutFinal
  decideMeaning _ := inferInstance

def effectiveRule : SourceInspection.Rule Clones.Report Review Error (CloneDeclaration Signature) where
  inspect := inspect
  meaning := overridablePublicClone
  decideMeaning _ := inferInstance

end CWE.CloneDeclaration.Source
