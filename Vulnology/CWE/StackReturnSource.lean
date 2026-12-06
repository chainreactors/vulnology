import Vulnology.Theories.Material
import Vulnology.CWE.StackReturn
import Vulnology.Theories.SourceOperands
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceTextFields
import Vulnology.Theories.SourceInspectionRule

namespace CWE.StackReturnSource
open SourceOperands FrameReturn

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  «local» : SourceDeclaration.Parameter
  duration : String
  operand : Operand
  returnSite : Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  automaticStorage : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | wrongScope | differentSource | differentReport | wrongTarget
  | unsupportedDuration | unknownPlacement | differentDeclaration | differentReturn | unknownOrigin
  | source (why : SourceOperands.Error)
  deriving DecidableEq

private def gap (source : String) (start stop : Nat) (words : List String) :=
  ((SourceByteSpan.mk start stop).read source).any fun raw =>
    ((SourceTextFields.split Char.isWhitespace raw.toList).filter (!·.isEmpty)).map String.mk == words

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Origin := do
  if r.format != "witness-stack-return-source/1" then throw .wrongFormat
  if r.language != "cpp" || a.scope.language != r.language || a.scope.callable != r.function ||
      r.function != r.declaration.name then throw .wrongScope
  if !SourceDigest.isSha256 sr || sr != r.source_sha256 || sr != a.scope.revision then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if r.target != "x86_64-unknown-linux-gnu" then throw .wrongTarget
  let f := r.declaration
  (readDeclarationHeader source f).mapError Error.source
  let [p] := f.parameters | throw .differentDeclaration
  let endParams ← (readParameterSites source f).mapError Error.source
  let automatic ← match r.duration with
    | "automatic" => pure true
    | "static" => pure false
    | _ => throw .unsupportedDuration
  let storageWords : List String := if automatic then [")","{","long","long"] else [")","{","static","long","long"]
  if !gap source 0 f.declaration.start_byte [] || !gap source f.declaration.start_byte f.site ["long","long","*"] ||
      !gap source (f.site + f.name.utf8ByteSize) p.site ["(long","long","*"] || p.type != "long long *" ||
      !gap source endParams r.local.site storageWords || r.local.type != "long long" || r.local.name == p.name ||
      !SourceByteSpan.identifier source r.local.site r.local.name ||
      !gap source (r.local.site + r.local.name.utf8ByteSize) r.returnSite [";"] then throw .differentDeclaration
  let span ← CheckedInput.require (.source .missingSpan) r.operand.span
  if !SourceByteSpan.identifier source r.returnSite "return" || !gap source span.end_byte f.declaration.end_byte [";","}"] ||
      !gap source f.declaration.end_byte source.utf8ByteSize [] then throw .differentReturn
  let before := r.returnSite + "return".utf8ByteSize
  match r.operand.kind with
    | "local" => do
      if !gap source before span.start_byte ["&"] then throw .differentReturn
      let _ ← (r.operand.readWithBindingKind "local" source f.declaration r.local false).mapError Error.source
      if !automatic then return .addressOfLocal false
      match a.automaticStorage with
      | some "calling convention uses an activation stack" => return .addressOfLocal true
      | some "automatic object uses non-stack storage" => return .addressOfLocal false
      | _ => throw .unknownPlacement
    | "parameter" => do
      if !gap source before span.start_byte [] then throw .differentReturn
      let _ ← (r.operand.read source f.declaration p false).mapError Error.source
      pure Origin.incomingValue
    | "nullptr" => do
      if r.operand.binding.isSome || !gap source before span.start_byte [] || span.read source != some "nullptr" then
        throw .differentReturn
      pure Origin.nullValue
    | _ => throw .unknownOrigin


def rule : SourceInspection.Rule Report Review Error Origin where
  inspect := inspect
  meaning s := ReturnOfStackVariableAddress s.model ()
  decideMeaning _ := inferInstance

end CWE.StackReturnSource
