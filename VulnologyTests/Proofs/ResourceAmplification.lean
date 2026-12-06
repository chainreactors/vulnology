import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.ResourceAmplification

theorem case_405_equivalent_work_or_authority : (
open CWE in ∀ {O R W : Type} {m : ResourceExchange O R W}, (∀ o q, m.inducible o q → m.excessive o q → m.covers o q (m.investment o q) ∨ m.requiresAuthority o q) → ¬ AsymmetricResourceConsumption m
) :=
@CWE.ResourceExchange.controlled

end VulnologyTests.Proofs.ResourceAmplification
