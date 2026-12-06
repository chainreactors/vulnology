import Vulnology.CWE.SphereDefinitionLifecycle

namespace VulnologyTests.Proofs.SphereDefinitionLifecycle

theorem case_673_to_664 : (
open CWE SphereDefinition in ∀ {O A C M R B S E : Type} {m : SphereDefinition O A C M R B} {o : O} {p : ResourceProtocol S E R} {initial : S} (_ : ExternalInfluenceOfSphereDefinition m o) (_ : ∀ a x y member r b, m.external o a → m.alters o a x y member r b → ∃ events final, TransitionSystem.Runs p.step initial events final ∧ p.inScope final r ∧ ¬ p.controlled final r), ImproperResourceControl p initial
) :=
by intro O A C M R B S E m o p initial bad link; exact CWE.SphereDefinition.to_lifecycle (m := m) (o := o) (p := p) (initial := initial) (bad := bad) (link := link)

end VulnologyTests.Proofs.SphereDefinitionLifecycle
