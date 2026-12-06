import Vulnology.CWE.PublicFinalArray

namespace VulnologyTests.Proofs.PublicFinalArray

theorem case_582_contents_change : (
open CWE in ∀ {C O I V : Type} {f : ReferenceField C O I V} {o : O} (declaration : ArrayDeclaredPublicFinalAndStatic f) (bound : f.referent = some o) (mutable : f.change o), ∃ i v, f.isFinal = true ∧ f.referent = some o ∧ f.after o i = some v ∧ v ≠ f.before o
) :=
fun declaration bound mutable => CWE.ReferenceField.array_contents declaration bound mutable

end VulnologyTests.Proofs.PublicFinalArray
