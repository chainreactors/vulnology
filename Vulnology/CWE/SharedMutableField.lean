import Vulnology.CWE.ReferenceField

namespace CWE

def PublicStaticFinalFieldReferencesMutableObject (f : ReferenceField C O I V) : Prop :=
  (f.visibility = some .publicAccess ∨ f.visibility = some .protectedAccess) ∧
    f.classConstant ∧ ∃ o, f.referent = some o ∧ f.change o

theorem ReferenceField.preserves_contents {f : ReferenceField C O I V}
    (same : ∀ o i v, f.referent = some o → f.after o i = some v → v = f.before o) :
    ¬ PublicStaticFinalFieldReferencesMutableObject f := by
  rintro ⟨_,_,o,bound,i,v,result,diff⟩
  exact diff (same o i v bound result)

end CWE
