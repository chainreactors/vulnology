import Vulnology.CWE.SphereDefinition

namespace VulnologyTests.Proofs.SphereDefinition

theorem case_673_stable_members : (
open CWE in ∀ {O A C M R B : Type} {m : SphereDefinition O A C M R B} {o : O} (_ : ∀ a x y member r b, m.external o a → m.canDefine o a x → m.canDefine o a y → m.grants o x member r b = m.grants o y member r b), ¬ ExternalInfluenceOfSphereDefinition m o
) :=
by intro O A C M R B m o stable; exact CWE.SphereDefinition.invariant (m := m) (o := o) (stable := stable)

end VulnologyTests.Proofs.SphereDefinition
