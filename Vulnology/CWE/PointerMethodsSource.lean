import Vulnology.Theories.Material
import Vulnology.CWE.PointerMethods
import Vulnology.CWE.ReviewedClassSource

namespace CWE.PointerMethodsSource

open ReviewedClassSource

structure Operation where
  site : Nat
  name : String
  kind : String
  deriving Lean.FromJson

structure Field where
  site : Nat
  name : String
  declaration : SourceByteSpan
  type : String
  operations : List Operation
  deriving Lean.FromJson

def rule : Rule Field (List (DataMember Nat Nat)) where
  format := "witness-cpp-pointer-methods/1"
  entrySite := Field.site
  meaning := PointerWithoutCopyOrConstructor
  decidableMeaning := fun _ => inferInstance
  read source c := c.entries.mapM fun f => do
    if !c.binds source f.site f.name || !(f.operations.map (·.site)).Nodup then throw (.invalidEntry f.site)
    let prefixSpan : SourceByteSpan := ⟨f.declaration.start_byte, f.site⟩
    let syntaxType := String.mk (f.type.toList.filter fun ch => !ch.isWhitespace)
    if !c.declaration.containsSpan f.declaration || !f.declaration.containsSite f.site ||
        syntaxType.isEmpty || compactText prefixSpan source != some syntaxType then throw (.invalidEntry f.site)
    let ops ← f.operations.mapM fun op => do
      if !c.binds source op.site op.name then throw (.invalidEntry op.site)
      match op.kind with
      | "constructor" | "copyCtor" =>
        if op.name != c.name || op.site == c.site then throw (.invalidEntry op.site)
        return (op.site, if op.kind == "constructor" then AssociatedMethod.constructor else .copy)
      | "copyAssign" =>
        if op.name != "operator" then throw (.invalidEntry op.site)
        return (op.site, AssociatedMethod.copy)
      | _ => throw (.invalidEntry op.site)
    return ⟨f.site, f.type.toList.getLast? == some '*', ops⟩

end CWE.PointerMethodsSource
