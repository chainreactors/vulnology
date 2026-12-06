import Vulnology.CWE.MutableFieldAssumption

namespace VulnologyTests.Proofs.MutableFieldAssumption

theorem case_607_to_471 : (
open CWE in ∀ {C O I V : Type} {f : ReferenceField C O I V} {m : AssumedConstant I V} (decl : PublicStaticFinalFieldReferencesMutableObject f) (adversarial : Prop) (actor : adversarial) (fixed : m.fixed) (original : ∀ o, f.referent = some o → m.original = f.before o) (feasible : ∀ o i v, f.referent = some o → f.after o i = some v → m.feasible i), ModificationOfAssumedImmutableData m adversarial (fun i => f.referent.bind (fun o => f.after o i))
) :=
fun decl adversarial actor fixed original feasible => CWE.ReferenceField.mutable_to_assumed decl adversarial actor fixed original feasible

end VulnologyTests.Proofs.MutableFieldAssumption
