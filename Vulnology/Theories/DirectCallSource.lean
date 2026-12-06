import Vulnology.Theories.Material
import Vulnology.Theories.SourceDeclaration
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.Decimal

namespace DirectCallSource

abbrev Parameter := SourceDeclaration.Parameter
abbrev Function := SourceDeclaration.Function

structure Argument where
  kind : String
  span : SourceByteSpan
  binding : Option Nat
  deriving DecidableEq, Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : Function
  callee : Function
  call : SourceByteSpan
  reference : Nat
  arguments : List Argument
  deriving DecidableEq, Lean.FromJson

inductive ValueType where
  | integer | number | boolean
  deriving DecidableEq

inductive Term where
  | parameter (site : Nat)
  | number (value : Nat)
  | boolean (value : Bool)
  deriving DecidableEq

inductive Error where
  | wrongFormat | wrongScope | wrongRevision
  | invalidSpan (start stop : Nat)
  | invalidFunction (site : Nat)
  | invalidParameter (site : Nat)
  | duplicateParameters (function : Nat)
  | excessiveParameters | excessiveArguments | wrongArgumentCount
  | unsupportedType (site : Nat) (type : String)
  | invalidCall | unorderedArgument (site : Nat)
  | unknownBinding (site : Nat) | missingBinding (site : Nat)
  | wrongArgumentSpelling (site : Nat)
  | unknownArgumentKind (site : Nat) (kind : String)
  | invalidNumber (site : Nat) | inexactNumber (site : Nat)
  | argumentTypeMismatch (site : Nat)
  deriving DecidableEq

def readSpan (source : String) (span : SourceByteSpan) : Except Error String :=
  CheckedInput.require (.invalidSpan span.start_byte span.end_byte) (span.read source)

def parameterType (language : String) (parameter : Parameter) : Except Error ValueType :=
  match language, parameter.type with
  | "go", "int" => .ok .integer
  | "typescript", "number" => .ok .number
  | "go", "bool" | "typescript", "boolean" => .ok .boolean
  | _, _ => .error (.unsupportedType parameter.site parameter.type)

def Function.read (function : Function) (language source : String) : Except Error (List ValueType) := do
  let declaration ← readSpan source function.declaration
  if function.declaration.start_byte >= function.declaration.end_byte ||
      function.site < function.declaration.start_byte ||
      function.site + function.name.utf8ByteSize >= function.declaration.end_byte ||
      declaration.toList.getLast? != some '}' || !SourceByteSpan.identifier source function.site function.name then
    throw (.invalidFunction function.site)
  if function.parameters.length > 64 then throw .excessiveParameters
  if !(function.parameters.map SourceDeclaration.Parameter.name).Nodup || !(function.parameters.map SourceDeclaration.Parameter.site).Nodup then
    throw (.duplicateParameters function.site)
  let (_, kinds) ← function.parameters.foldlM (fun (prior, kinds) parameter => do
    if parameter.site <= prior || parameter.site + parameter.name.utf8ByteSize >= function.declaration.end_byte ||
        !SourceByteSpan.identifier source parameter.site parameter.name then
      throw (.invalidParameter parameter.site)
    let kind ← parameterType language parameter
    return (parameter.site + parameter.name.utf8ByteSize, kinds ++ [kind]))
      (function.site + function.name.utf8ByteSize, [])
  return kinds

private def decimal (text : String) : Option Nat :=
  match text.toList with
  | '0' :: _ :: _ => none
  | characters => Decimal.parseNatural characters

def Argument.read (argument : Argument) (language source : String) (parameters : List Parameter) :
    Except Error (Term × ValueType) := do
  let text ← readSpan source argument.span
  match argument.kind with
  | "parameter" =>
    let binding ← CheckedInput.require (.missingBinding argument.span.start_byte) argument.binding
    let parameter ← CheckedInput.require (.unknownBinding binding) (parameters.find? (fun parameter => parameter.site == binding))
    if text != parameter.name || !SourceByteSpan.identifier source argument.span.start_byte parameter.name then
      throw (.wrongArgumentSpelling argument.span.start_byte)
    return (.parameter binding, ← parameterType language parameter)
  | "number" =>
    if argument.binding.isSome then throw (.wrongArgumentSpelling argument.span.start_byte)
    let value ← CheckedInput.require (.invalidNumber argument.span.start_byte) (decimal text)
    if language == "typescript" && value > 9007199254740991 then throw (.inexactNumber argument.span.start_byte)
    let kind ← match language with
      | "go" => pure ValueType.integer
      | "typescript" => pure ValueType.number
      | _ => throw .wrongScope
    return (.number value, kind)
  | "boolean" =>
    if argument.binding.isSome || parameters.any (fun parameter => parameter.name == text) then
      throw (.wrongArgumentSpelling argument.span.start_byte)
    if text == "true" then return (.boolean true, .boolean)
    if text == "false" then return (.boolean false, .boolean)
    throw (.wrongArgumentSpelling argument.span.start_byte)
  | unknown => throw (.unknownArgumentKind argument.span.start_byte unknown)

structure Evidence where
  report : Report
  callerTypes : List ValueType
  calleeTypes : List ValueType
  arguments : List Term
  deriving DecidableEq

/-- Compiler scope selection, syntax completeness and symbol resolution are
host-approved. Re-read every reported argument from the original source; an
inventory is still not evidence that a caller has run or that a rule applies. -/
def Report.read (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-direct-call-source/1" then throw .wrongFormat
  if (scope.language != "go" && scope.language != "typescript") || report.language != scope.language ||
      report.function != scope.callable || report.caller.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  let callerTypes ← report.caller.read scope.language source
  let calleeTypes ← report.callee.read scope.language source
  let call ← readSpan source report.call
  if report.call.start_byte <= report.caller.declaration.start_byte || report.call.end_byte >= report.caller.declaration.end_byte ||
      report.call.start_byte >= report.call.end_byte || report.reference != report.call.start_byte ||
      call.toList.getLast? != some ')' || !SourceByteSpan.identifier source report.reference report.callee.name then
    throw .invalidCall
  if report.arguments.length > 64 then throw .excessiveArguments
  if report.arguments.length != calleeTypes.length then throw .wrongArgumentCount
  let (_, arguments) ← (report.arguments.zip calleeTypes).foldlM (fun (prior, arguments) (argument, expectedType) => do
    if argument.span.start_byte <= prior || argument.span.start_byte >= argument.span.end_byte ||
        argument.span.end_byte >= report.call.end_byte then throw (.unorderedArgument argument.span.start_byte)
    let (term, actualType) ← argument.read scope.language source report.caller.parameters
    if actualType != expectedType then throw (.argumentTypeMismatch argument.span.start_byte)
    return (argument.span.end_byte, arguments ++ [term])) (report.reference + report.callee.name.utf8ByteSize, [])
  return ⟨report, callerTypes, calleeTypes, arguments⟩

end DirectCallSource
