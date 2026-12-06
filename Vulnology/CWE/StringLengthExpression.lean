import Vulnology.Theories.Material
import Vulnology.CWE.MultibyteStringLength
import Vulnology.CWE.StringParameterExpression
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.StringLengthSource

open SourceOperands UnicodeStringLength

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : SourceDeclaration.Function
  operation : String
  expression : SourceByteSpan
  operand : Operand
  deriving DecidableEq, Lean.FromJson

/-- Both runtime representations can contain sequences outside Unicode scalar
text. Compare the original code units to a lossless encoding of the supplied
text before applying scalar-based measures. -/
inductive Encoding where
  | utf8 | utf16

def Encoding.units : Encoding → String → List Nat
  | .utf8, text => (text.toList.flatMap String.utf8EncodeChar).map UInt8.toNat
  | .utf16, text => text.toList.flatMap fun c =>
      let n := c.toNat
      if n < 0x10000 then [n] else
        let offset := n - 0x10000
        [0xd800 + offset / 1024, 0xdc00 + offset % 1024]

structure Operation where
  encoding : Encoding
  unit : UnitOfLength
  binding : Nat

private def compact (text : String) :=
  String.mk (text.toList.filter fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r'))

def Report.read (r : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Operation := do
  StringParameterExpression.check "witness-string-length-source/1" r.format r.language r.function r.source_sha256
    r.caller r.expression scope source
  let (param, span) ← StringParameterExpression.operand source r.caller r.expression r.operand
  let before ← CheckedInput.require .invalidSpan ((⟨r.expression.start_byte, span.start_byte⟩ : SourceByteSpan).read source)
  let after ← CheckedInput.require .invalidSpan ((⟨span.end_byte, r.expression.end_byte⟩ : SourceByteSpan).read source)
  match r.language, r.operation, compact before, compact after with
  | "go", "utf8Bytes", "len(", ")" => return ⟨.utf8, .utf8Bytes, param.site⟩
  | "go", "scalars", "len([]rune(", "))" => return ⟨.utf8, .scalars, param.site⟩
  | "typescript", "utf16Units", "", ".length" => return ⟨.utf16, .utf16Units, param.site⟩
  | _, _, _, _ => throw .unsupportedOperation

end CWE.StringLengthSource
