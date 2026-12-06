import Vulnology.Theories.Material
import Vulnology.Theories.SourceOperands

namespace MemoryAddressSource

open SourceOperands

/-- One compiler-selected lvalue address. Callers validate the admitted element
type; offset units follow that type. Binding kinds are explicit. -/
structure Address where
  access : SourceByteSpan
  addressing : String
  base : Operand
  offset : Operand
  deriving DecidableEq, Lean.FromJson

def Address.readBase (address : Address) (source : String) (buffer : SourceDeclaration.Parameter) : Except Error Unit := do
  let _ ← readSpan source address.access
  let _ ← address.base.read source address.access buffer false

def Address.readZero (address : Address) : Except Error Term := do
  if address.offset.kind != "zero" || address.offset.span.isSome || address.offset.binding.isSome then throw .invalidOperand
  return .integer 0

def Address.readDirect (address : Address) (source : String) (buffer : SourceDeclaration.Parameter) : Except Error Term := do
  address.readBase source buffer
  if address.addressing != "direct-pointer" then throw .unsupportedAddressing
  address.readZero

def Address.read (address : Address) (source : String) (buffer index : SourceDeclaration.Parameter)
    (indexKind : String := "parameter") (allowInteger : Bool := true) : Except Error Term := do
  address.readBase source buffer
  match address.addressing with
  | "direct-pointer" =>
    if !allowInteger then throw .invalidOperand
    address.readZero
  | "subscript" | "pointer-offset" =>
    address.offset.readWithBindingKind indexKind source address.access index allowInteger
  | _ => throw .unsupportedAddressing

end MemoryAddressSource
