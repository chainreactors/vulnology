import Vulnology.CWE.ReferenceField

namespace CWE

/-- CWE-582 concerns the declaration, including when the array reference has
not been initialized to a nonempty array. -/
def ArrayDeclaredPublicFinalAndStatic (f : ReferenceField C O I V) : Prop :=
  f.visibility = some .publicAccess ∧ f.classConstant ∧ f.arrayType = true

/-- A caller changes an element while the reference stored in the field stays fixed. -/
theorem ReferenceField.array_contents {f : ReferenceField C O I V} {o : O}
    (declaration : ArrayDeclaredPublicFinalAndStatic f) (bound : f.referent = some o)
    (mutable : f.change o) :
    ∃ i v, f.isFinal = true ∧ f.referent = some o ∧ f.after o i = some v ∧ v ≠ f.before o := by
  obtain ⟨i,v,result,diff⟩ := mutable
  exact ⟨i,v,declaration.2.1.2,bound,result,diff⟩

end CWE
