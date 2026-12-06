import Vulnology.Theories.Material
import Vulnology.Theories.SourceOperands

namespace Ed25519VerifySource

open SourceOperands

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : SourceDeclaration.Function
  packagePath : String
  qualifier : String
  call : SourceByteSpan
  reference : Nat
  arguments : List Operand
  deriving DecidableEq, Lean.FromJson

structure Arguments where
  key : Nat
  message : Nat
  signature : Nat
  deriving DecidableEq

/-- Bind the ordered public key, message and signature operands back to
their original parameter declarations after the Go checker resolves Verify. -/
def Report.bindings (r : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Arguments := do
  if r.format != "witness-ed25519-verify-source/1" then throw .wrongFormat
  if r.language != "go" || scope.language != r.language || scope.callable != r.function ||
      r.function != r.caller.name then throw .wrongScope
  if r.source_sha256 != scope.revision then throw .wrongRevision
  readDeclarationHeader source r.caller
  let endParams ← readParameterSites source r.caller
  let keyType := "crypto/ed25519.PublicKey"
  if r.caller.parameters.length > 64 ||
      !(r.caller.parameters.all fun p => p.type == keyType || p.type == "[]byte") then throw .invalidParameters
  let text ← readSpan source r.call
  if !contained r.caller.declaration r.call || r.call.start_byte ≤ endParams ||
      text.toList.getLast? != some ')' then throw .invalidAccess
  if r.packagePath != "crypto/ed25519" || !SourceByteSpan.identifier source r.call.start_byte r.qualifier ||
      r.reference ≤ r.call.start_byte + r.qualifier.utf8ByteSize ||
      !SourceByteSpan.identifier source r.reference "Verify" then throw .unsupportedOperation
  let [key, message, signature] := r.arguments | throw .invalidOperand
  let readArgument := fun (operand : Operand) (typ : String) (prior : Nat) => do
    let span ← CheckedInput.require .missingSpan operand.span
    if span.start_byte ≤ prior || span.end_byte ≥ r.call.end_byte then throw .invalidOperand
    let param ← CheckedInput.require .wrongBinding (r.caller.parameters.find? fun p => some p.site == operand.binding)
    if param.type != typ then throw .invalidParameters
    let _ ← operand.read source r.call param false
    pure (param.site, span.end_byte)
  let (keySite, afterKey) ← readArgument key keyType (r.reference + "Verify".length)
  let (messageSite, afterMessage) ← readArgument message "[]byte" afterKey
  let (signatureSite, _) ← readArgument signature "[]byte" afterMessage
  return ⟨keySite, messageSite, signatureSite⟩

def Report.keyBinding (r : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Nat :=
  (r.bindings scope source).map Arguments.key

end Ed25519VerifySource
