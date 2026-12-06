import Vulnology.CWE.CWE837SingleUniqueAction

namespace VulnologyTests.Proofs.CWE837SingleUniqueAction

theorem case_837_enforced_action_limits : (
open CWE in ∀ {A C O V : Type} {m : ActorAction A C O V} {a c}, (m.operations.onceOnly a c → ∀ i j, m.operations.performs a c i → m.operations.performs a c j → i = j) → (m.requiresUnique a c → ∀ x y, m.active a c x → m.active a c y → x = y) → ¬ ImproperEnforcementOfSingleUniqueAction m a c
) :=
@CWE.enforced_action_limits_exclude_single_action_error

end VulnologyTests.Proofs.CWE837SingleUniqueAction
