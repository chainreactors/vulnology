import Vulnology.Theories.Material
import Vulnology.Theories.JavaIdentifier
import Vulnology.CWE.JavaObjectMethod

namespace CWE.JavaObjectMethod.Calls

structure ExactSignature extends Signature where
  parameterTypes : List String
  deriving DecidableEq, Lean.FromJson

private def validQualifiedType (revPart : List Char) : List Char → Bool
  | [] => JavaSource.identifier revPart.reverse true
  | '.' :: rest => JavaSource.identifier revPart.reverse false && validQualifiedType [] rest
  | c :: rest => validQualifiedType (c :: revPart) rest

private def validDimensions : List Char → Bool
  | [] => true
  | '[' :: ']' :: rest => validDimensions rest
  | _ => false

/-- javac emits primitive names or qualified ASCII names, followed by array
dimensions. The existence of the named declaration is attested by javac. -/
private def validParameterType (name : String) : Bool :=
  let (base, suffix) := name.toList.span (· != '[')
  suffix.length ≤ 2 * 255 && validDimensions suffix &&
    (JavaSource.primitives.contains (String.mk base) || validQualifiedType [] base)

def ExactSignature.valid (s : ExactSignature) : Bool :=
  s.toSignature.valid && s.parameterTypes.length == s.arity && s.parameterTypes.all validParameterType

structure Call where
  site : Nat
  target : Symbol
  parameterTypes : Option (List String) := none
  deriving Lean.FromJson

def Call.exactTarget (c : Call) : Except Error ExactSignature := do
  let types ← CheckedInput.require (.missingParameterTypes c.site) c.parameterTypes
  let signature : ExactSignature := ⟨c.target.toSignature, types⟩
  if !signature.valid then throw (.invalidParameterTypes c.site)
  return signature

structure Report extends Header where
  calls : List Call
  deriving Lean.FromJson

def Report.checked (r : Report) (format source sr rr : String) (a : Option Approval) : Except Error (List Call) := do
  r.check format source sr rr a
  if r.calls.length > 256 then throw .oversizedInventory
  let mut prior := r.methodSite
  for c in r.calls do
    if !c.target.valid then throw (.invalidSymbol c.site)
    r.token source prior c.site c.target.name
    prior := c.site
  return r.calls

end CWE.JavaObjectMethod.Calls
