import Vulnology.Theories.Material
import Vulnology.Theories.SourceOperands

namespace GoInterfaceAssertion

structure NameSite where
  name : String
  site : Nat
  deriving DecidableEq, Lean.FromJson

structure Method where
  required : NameSite
  method : Option NameSite
  status : String
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : SourceDeclaration.Function
  element : NameSite
  pointer : Bool
  protocol : NameSite
  operand : Nat
  asserted : Nat
  methods : List Method
  implements : Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | wrongRevision | differentFunction | declaration (reason : SourceOperands.Error)
  | invalidOperand | invalidProtocol | invalidReceiver | duplicateRequirement | excessiveMethods
  | invalidMethod (site : Nat) | inconsistentMembership
  deriving DecidableEq

def NameSite.bound (ref : NameSite) (text : String) := SourceByteSpan.identifier text ref.site ref.name

private def receiverMatches (spelling : String) (element : NameSite) (pointer : Bool) : Bool :=
  let (isPointer, qualified) := match spelling.toList with
    | '*' :: tail => (true, tail)
    | chars => (false, chars)
  let package := qualified.takeWhile (· != '.')
  isPointer == pointer && !package.isEmpty &&
    qualified == package ++ '.' :: element.name.toList

/-- Both an absent method and an incompatible signature lack a usable
implementation. The original inventory retains the exact compiler status. -/
def Method.read (m : Method) (source : String) : Except Error (Option (Nat × Nat)) := do
  let invalid := Error.invalidMethod m.required.site
  if !m.required.bound source then throw invalid
  match m.status, m.method with
  | "absent", none => return none
  | status, some actual =>
    if !actual.bound source || actual.name != m.required.name then throw invalid
    match status with
    | "implemented" => return some (m.required.site, actual.site)
    | "incompatible" => return none
    | _ => throw invalid
  | _, _ => throw invalid

private def Report.readMethods (r : Report) (source revision : String) : Except Error (List (Nat × Nat)) := do
  if r.format != "witness-interface-assertion-source/1" || r.language != "go" then throw .wrongFormat
  if r.source_sha256 != revision then throw .wrongRevision
  if r.function != r.caller.name then throw .differentFunction
  (SourceOperands.readDeclarationHeader source r.caller).mapError Error.declaration
  let endParams ← (SourceOperands.readParameterSites source r.caller).mapError Error.declaration
  let [p] := r.caller.parameters | throw .invalidOperand
  if !r.element.bound source || !receiverMatches p.type r.element r.pointer then throw .invalidReceiver
  if endParams > r.operand || !SourceByteSpan.identifier source r.operand p.name then throw .invalidOperand
  if r.operand ≥ r.asserted || !r.caller.declaration.containsSite r.asserted || !r.protocol.bound source ||
      !SourceByteSpan.identifier source r.asserted r.protocol.name then throw .invalidProtocol
  if r.methods.length > 64 then throw .excessiveMethods
  if !(r.methods.map (·.required.name)).Nodup || !(r.methods.map (·.required.site)).Nodup then throw .duplicateRequirement
  return (← r.methods.mapM (·.read source)).reduceOption

def Report.read (r : Report) (source revision : String) : Except Error (List (Nat × Nat)) := do
  let implementations ← r.readMethods source revision
  if r.implements != (implementations.length == r.methods.length) then throw .inconsistentMembership
  else return implementations

theorem Report.accepted_membership {r : Report} {source revision methods}
    (ok : r.read source revision = .ok methods) :
    r.implements = true ↔ methods.length = r.methods.length := by
  cases read : r.readMethods source revision with
  | error => simp [Report.read, read, Bind.bind, Except.bind] at ok
  | ok rows =>
    simp only [Report.read, read, Bind.bind, Except.bind] at ok
    split at ok
    · contradiction
    rename_i agrees
    have same : r.implements = (rows.length == r.methods.length) := by simpa using agrees
    cases ok
    simp [same]

end GoInterfaceAssertion
