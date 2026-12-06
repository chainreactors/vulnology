import Vulnology.Theories.Material
import Vulnology.Theories.SourceDigest

namespace CWE.Win64Data

structure Toolchain where
  compiler : String
  version : String
  target : String
  backend : List String
  sdk : String
  sdkFiles : Nat
  header : String
  deriving Lean.FromJson, DecidableEq

def Toolchain.reviewed (actual approved : Toolchain) (header : String) : Bool :=
  actual == approved && actual.target == "x86_64-w64-mingw32" && !actual.version.isEmpty &&
    actual.backend.length == 2 && actual.sdkFiles != 0 && actual.header == header &&
    (actual.compiler :: actual.sdk :: actual.backend).all SourceDigest.isSha256

end CWE.Win64Data
