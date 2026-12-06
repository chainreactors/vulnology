import Vulnology.Theories.Material
import Vulnology.CWE.ReferenceField
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.JavaIdentifier
import Vulnology.Theories.SourcePolicy

namespace CWE.ReferenceFieldSource

structure Report where
  format : String
  source_sha256 : String
  compiler : JavaObjectMethod.Compiler
  «package» : String
  owner : String
  field : String
  site : Nat
  «type» : String
  modifiers : List String
  initializer : String
  ordinary : String
  subclass : String
  rebind : String
  present : Bool
  same : Bool
  before : List Nat
  after : List Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : JavaObjectMethod.Compiler
  site : Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentCompiler | differentField
  | invalidDeclaration | invalidModifiers | unknownType | differentAccess | invalidInitializer
  | wrongBinding | wrongContents
  deriving DecidableEq

private def access (words : List String) : Except Error (Option Encapsulation.Visibility) := do
  if !words.Nodup || !words.all (["public","protected","private","static","final"].contains ·) then
    throw .invalidModifiers
  match words.filter (["public","protected","private"].contains ·) with
  | [] => return none
  | ["public"] => return some .publicAccess
  | ["protected"] => return some .protectedAccess
  | ["private"] => return some .privateAccess
  | _ => throw .invalidModifiers

private def foreignAccess : Option Encapsulation.Visibility → String × String
  | some .publicAccess => ("allowed","allowed")
  | some .protectedAccess => ("compiler.err.report.access","allowed")
  | some .privateAccess => ("compiler.err.report.access","compiler.err.report.access")
  | none => ("compiler.err.not.def.public.cant.access","compiler.err.not.def.public.cant.access")

private def name (s : String) (className : Bool) : Bool :=
  JavaSource.identifier s.toList className && s.length ≤ 32 &&
    s.toList.head?.any Char.isAlpha && s.toList.all Char.isAlphanum

private def Report.checkSource (r : Report) (source : String) : Except Error Unit := do
  if !name r.package false || r.package.length > 24 || !r.package.toList.all (fun c => c.isLower || c.isDigit) ||
      !name r.owner true || !name r.field false then throw .invalidDeclaration
  let flags := String.join (r.modifiers.map (· ++ " "))
  let head := "package " ++ r.package ++ ";\n\npublic class " ++ r.owner ++ " {\n    " ++ flags ++ r.type ++ " "
  if r.site != head.utf8ByteSize || source != head ++ r.field ++ " = " ++ r.initializer ++ ";\n}\n" then
    throw .invalidDeclaration

private def Report.checkContents (r : Report) : Except Error Unit := do
  if !["int[]","java.lang.String","java.lang.StringBuilder"].contains r.type then throw .unknownType
  if !r.same || r.present != (r.initializer != "null") then throw .wrongBinding
  if !r.present then
    if r.before != [] || r.after != [] then throw .wrongContents
    return
  let (init,after) ← match r.type, r.before with
    | "int[]", [] => pure ("new int[]{}", [])
    | "int[]", n :: ns => do
      if ns.length ≥ 8 || !(n :: ns).all (· ≤ 99) then throw .invalidInitializer
      pure ("new int[]{" ++ String.intercalate ", " ((n :: ns).map toString) ++ "}", (n + 1) :: ns)
    | "java.lang.String", [n] | "java.lang.StringBuilder", [n] => do
      if n < 97 || n > 122 then throw .invalidInitializer
      let literal := "\"" ++ String.singleton (Char.ofNat n) ++ "\""
      if r.type == "java.lang.String" then pure (literal,[n])
      else pure ("new java.lang.StringBuilder(" ++ literal ++ ")",[n,33])
    | _, _ => throw .invalidInitializer
  if r.initializer != init then throw .invalidInitializer
  if r.after != after then throw .wrongContents

structure Observation where
  field : MemberField String
  visibility : Option Encapsulation.Visibility
  array : Bool
  present : Bool
  before : List Nat
  after : List Nat

def Observation.model (o : Observation) : ReferenceField String Unit Unit (List Nat) :=
  ⟨o.field,o.visibility,o.array,if o.present then some () else none,fun _ => o.before,fun _ _ => some o.after⟩

theorem Observation.contents_iff (e : Observation) : (∃ o, e.model.referent = some o ∧ e.model.change o) ↔
    e.present = true ∧ e.after ≠ e.before := by
  cases h : e.present <;> simp [Observation.model,ReferenceField.change,h]

def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-java-field-reference/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || a.scope.revision != sr || r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !r.compiler.matches a.compiler 3 then throw .differentCompiler
  if a.scope.language != "java" || a.scope.callable != r.package ++ "." ++ r.owner ++ "." ++ r.field ||
      a.site != r.site then throw .differentField
  let visibility ← access r.modifiers
  r.checkSource src
  if (r.ordinary,r.subclass) != foreignAccess visibility then throw .differentAccess
  let assignment := if r.subclass != "allowed" then [r.subclass]
    else if r.modifiers.contains "final" then ["compiler.err.cant.assign.val.to.final.var","compiler.err.cant.assign.val.to.var"]
    else ["allowed"]
  if !assignment.contains r.rebind then throw .differentAccess
  r.checkContents
  return ⟨⟨r.package ++ "." ++ r.owner,r.modifiers.contains "static",r.modifiers.contains "final"⟩,
    visibility,r.type == "int[]",r.present,r.before,r.after⟩

end CWE.ReferenceFieldSource
