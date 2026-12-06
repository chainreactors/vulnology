import Vulnology.Theories.Material
import Vulnology.CWE.CWE1056VariadicSignature
import Vulnology.Theories.SourceByteCursor

namespace CWE.VariadicSignatureSource

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  fixed_parameter_count : Nat
  rest_byte : Option Nat
  deriving Lean.FromJson

inductive Error where
  | missingMarker (site : Nat)
  deriving DecidableEq

/-- The parser resolves the selected signature and reports an unbounded
parameter. Bind an affirmative report to its explicit syntax marker. -/
def Report.arity (report : Report) (source : String) : Except Error CallableArity :=
  match report.rest_byte with
  | none => .ok (.bounded report.fixed_parameter_count)
  | some site =>
      match SourceByteCursor.advance false source.toList site [] with
      | some (_, '.' :: '.' :: '.' :: _) => .ok (.variadic report.fixed_parameter_count .unbounded)
      | _ => .error (.missingMarker site)

end CWE.VariadicSignatureSource
