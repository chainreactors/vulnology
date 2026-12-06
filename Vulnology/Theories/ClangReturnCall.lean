import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan

namespace ClangSource

/-- Direct call returned by a complete C function. The compiler establishes
the target signature and binds each argument to its declared parameter. -/
structure ReturnCall where
  function : String
  functionSite : Nat
  target : String
  signature : String
  callSite : Nat
  parameters : List Nat
  operands : List Nat
  deriving DecidableEq, Lean.FromJson

def ReturnCall.bound (c : ReturnCall) (source : String) (names : List String) : Bool :=
  SourceByteSpan.identifier source c.functionSite c.function &&
  SourceByteSpan.identifier source c.callSite c.target &&
  c.parameters.length == names.length && c.operands.length == names.length &&
  (c.parameters.zip names).all (fun (site,name) => SourceByteSpan.identifier source site name) &&
  (c.operands.zip names).all (fun (site,name) => SourceByteSpan.identifier source site name)

end ClangSource
