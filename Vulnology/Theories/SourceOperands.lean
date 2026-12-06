import Vulnology.Theories.Material
import Vulnology.Theories.SourceDeclaration
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.Decimal

namespace SourceOperands

structure Operand where
  kind : String
  span : Option SourceByteSpan
  binding : Option Nat
  deriving DecidableEq, Lean.FromJson

inductive Term where
  | parameter (site : Nat)
  | integer (value : Int)
  deriving DecidableEq

def Term.value (parameter : Int) : Term → Int
  | .parameter _ => parameter
  | .integer number => number

inductive Error where
  | wrongFormat | wrongScope | wrongRevision | unsupportedTarget
  | invalidSpan | invalidDeclaration | invalidParameters | invalidAccess
  | unsupportedOperation | unsupportedAddressing | unexpectedValue | missingValue
  | missingSpan | invalidOperand | wrongBinding | wrongSpelling | unknownOperand
  | invalidInteger | unsupportedInteger
  deriving DecidableEq

def signed64 (value : Int) : Bool := -9223372036854775808 ≤ value && value ≤ 9223372036854775807

def readSpan (source : String) (span : SourceByteSpan) : Except Error String := do
  if span.start_byte >= span.end_byte then throw .invalidSpan
  CheckedInput.require .invalidSpan (span.read source)

abbrev contained := SourceByteSpan.containsSpan

def Operand.readWithBindingKind (operand : Operand) (bindingKind : String) (source : String) (parent : SourceByteSpan)
    (parameter : SourceDeclaration.Parameter) (allowInteger : Bool) : Except Error Term := do
  let span ← CheckedInput.require .missingSpan operand.span
  let text ← readSpan source span
  if !contained parent span then throw .invalidOperand
  if operand.kind = bindingKind then
    if operand.binding != some parameter.site then throw .wrongBinding
    if text != parameter.name || !SourceByteSpan.identifier source span.start_byte parameter.name then throw .wrongSpelling
    return .parameter parameter.site
  else if operand.kind = "integer" then
    if !allowInteger || operand.binding.isSome then throw .invalidOperand
    let digits := match text.toList with
      | '-' :: digits => digits
      | digits => digits
    if digits.length > 1 && digits.head? == some '0' then throw .invalidInteger
    let value ← CheckedInput.require .invalidInteger (Decimal.parseInteger text.toList)
    if !signed64 value then throw .unsupportedInteger
    return .integer value
  else throw .unknownOperand

def Operand.read (operand : Operand) (source : String) (parent : SourceByteSpan)
    (parameter : SourceDeclaration.Parameter) (allowInteger : Bool) : Except Error Term :=
  operand.readWithBindingKind "parameter" source parent parameter allowInteger

def readDeclarationHeader (source : String) (declaration : SourceDeclaration.Function) : Except Error Unit := do
  let text ← readSpan source declaration.declaration
  if declaration.site < declaration.declaration.start_byte ||
      declaration.site + declaration.name.utf8ByteSize >= declaration.declaration.end_byte ||
      text.toList.getLast? != some '}' || !SourceByteSpan.identifier source declaration.site declaration.name then
    throw .invalidDeclaration

def readParameterSites (source : String) (declaration : SourceDeclaration.Function) : Except Error Nat := do
  if !(declaration.parameters.map SourceDeclaration.Parameter.name).Nodup then throw .invalidParameters
  let endOfParameters ← declaration.parameters.foldlM (fun prior parameter => do
    if parameter.site <= prior || parameter.site + parameter.name.utf8ByteSize >= declaration.declaration.end_byte ||
        !SourceByteSpan.identifier source parameter.site parameter.name then throw .invalidParameters
    pure (parameter.site + parameter.name.utf8ByteSize)) (declaration.site + declaration.name.utf8ByteSize)
  return endOfParameters

end SourceOperands
