import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan

/-! Compiler-resolved source declarations are shared across source operations.
Their byte identities carry no invocation or policy evidence. -/
namespace SourceDeclaration

structure Parameter where
  name : String
  site : Nat
  type : String
  deriving DecidableEq, Lean.FromJson

structure Function where
  name : String
  site : Nat
  declaration : SourceByteSpan
  parameters : List Parameter
  deriving DecidableEq, Lean.FromJson

end SourceDeclaration
