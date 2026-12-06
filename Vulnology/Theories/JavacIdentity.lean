import Vulnology.Theories.Material
import Vulnology.Theories.SourceDigest

namespace CWE.JavaObjectMethod

structure Compiler where
  release : Nat
  jdk : String
  launcher : String
  components : List String
  deriving BEq, Lean.FromJson

def Compiler.matches (c approved : Compiler) (components : Nat) : Bool :=
  c == approved && c.release == 17 && !c.jdk.isEmpty && c.components.length == components &&
    (c.launcher :: c.components).all SourceDigest.isSha256

end CWE.JavaObjectMethod
