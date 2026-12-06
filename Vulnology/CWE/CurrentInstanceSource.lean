import Vulnology.Theories.Material
import Vulnology.CWE.CurrentInstance
import Vulnology.CWE.ReviewedClassSource

namespace CWE.CurrentInstanceSource

open ReviewedClassSource

structure Entry where
  site : Nat
  expression : SourceByteSpan
  targetClass : String
  method : String
  methodSite : Nat
  form : String
  target : String
  targetSite : Nat
  deriving Lean.FromJson

def rule : Rule Entry (List (DestructionCall Nat Nat)) where
  format := "witness-cpp-destruction-calls/1"
  entrySite := Entry.site
  meaning := ClassInstanceSelfDestruction
  decidableMeaning := fun _ => inferInstance
  read source c := c.entries.mapM fun e => do
    let binds := c.binds source
    if !binds e.methodSite e.method || !binds e.targetSite e.target || e.site ≤ e.methodSite then
      throw (.invalidEntry e.site)
    let self := e.targetSite == c.site
    let text := compactText e.expression source
    let dtor := "~" ++ e.targetClass ++ "()"
    let valid := match e.form with
      | "delete" => self && e.targetClass == c.name && text == some "deletethis"
      | "destructor" => if self then e.targetClass == c.name && text == some ("this->" ++ dtor)
                        else [e.target ++ "." ++ dtor, "this->" ++ e.target ++ "." ++ dtor].any (some · == text)
      | _ => false
    if !c.declaration.containsSpan e.expression || e.expression.start_byte != e.site || !valid then
      throw (.invalidEntry e.site)
    return ⟨e.site, c.site, e.targetSite⟩

end CWE.CurrentInstanceSource
