import Vulnology.CWE.SharedMutableField
import Vulnology.CWE.AssumedImmutableData

namespace CWE.ReferenceField

theorem mutable_to_assumed {f : ReferenceField C O I V} {m : AssumedConstant I V}
    (decl : PublicStaticFinalFieldReferencesMutableObject f) (adversarial : Prop) (actor : adversarial)
    (fixed : m.fixed) (original : ∀ o, f.referent = some o → m.original = f.before o)
    (feasible : ∀ o i v, f.referent = some o → f.after o i = some v → m.feasible i) :
    ModificationOfAssumedImmutableData m adversarial (fun i => f.referent.bind (fun o => f.after o i)) := by
  obtain ⟨_,_,o,bound,i,v,result,diff⟩ := decl
  exact ⟨actor,fixed,i,v,feasible o i v bound result,by simp [bound,result],by simpa [original o bound] using diff⟩

end CWE.ReferenceField
