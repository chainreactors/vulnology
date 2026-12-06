import Vulnology.CWE.DataManagerRoutingProperties

namespace VulnologyTests.Proofs.DataManagerRoutingProperties

theorem data_manager_routing_compatible_deployment : (
open CWE.DataManagerRouting in ∀ e : Evidence Nat Nat, ∃ d, e.Compatible d
) :=
CWE.DataManagerRouting.Evidence.compatible_exists

theorem data_manager_routing_unresolved_deployment : (
open CWE.DataManagerRouting in ∀ (e : Evidence Nat Nat) rule reason, e.assess rule = .error reason → (∃ d, e.Compatible d ∧ rule.meaning e.routes d) ∧ ∃ d, e.Compatible d ∧ ¬ rule.meaning e.routes d
) :=
by intro e rule reason unresolved; exact e.unresolved_has_both unresolved

theorem data_manager_routing_decision_completeness : (
open CWE.DataManagerRouting in ∀ (e : Evidence Nat Nat) rule b, e.assess rule = .ok b ↔ ∀ d, e.Compatible d → (b = true ↔ rule.meaning e.routes d)
) :=
CWE.DataManagerRouting.Evidence.decision_iff_agreement

end VulnologyTests.Proofs.DataManagerRoutingProperties
