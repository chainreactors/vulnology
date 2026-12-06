import Vulnology.CWE.SharedMutableField

namespace VulnologyTests.Proofs.SharedMutableField

theorem case_607_preserved_contents : (
open CWE in ∀ {C O I V : Type} {f : ReferenceField C O I V} (same : ∀ o i v, f.referent = some o → f.after o i = some v → v = f.before o), ¬ PublicStaticFinalFieldReferencesMutableObject f
) :=
fun same => CWE.ReferenceField.preserves_contents same

end VulnologyTests.Proofs.SharedMutableField
