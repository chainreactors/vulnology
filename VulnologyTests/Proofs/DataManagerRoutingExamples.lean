import VulnologyExamples.DataManagerRoutingExamples

namespace VulnologyTests.Proofs.DataManagerRoutingExamples

theorem data_manager_routing_mixed : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in DataAccessOutsideExpectedManager mixed
) :=
by decide

theorem data_manager_routing_wrapped : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in ¬ DataAccessOutsideExpectedManager mediated
) :=
by decide

theorem data_manager_routing_alternative_route : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in DataAccessOutsideExpectedManager alternatives
) :=
by decide

theorem data_manager_routing_same_central_in_use : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in DataAccessOutsideDedicatedCentralManager mixed active
) :=
⟨rfl, rfl, by decide⟩

theorem data_manager_routing_other_manager_used : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in ¬ DataAccessOutsideDedicatedCentralManager mixed elsewhere
) :=
by intro h; exact (by decide : (10 : Nat) ≠ 30) h.2.1

theorem data_manager_routing_no_route : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in ¬ DataAccessOutsideExpectedManager (⟨10, []⟩ : Routes Nat Nat)
) :=
by decide

theorem data_manager_routing_missing_designation : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in (Evidence.mk mixed none [10]).assess .dedicatedCentral = .error .missingDesignation
) :=
rfl

theorem data_manager_routing_unknown_use : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in (Evidence.mk mixed (some true) [30]).assess .dedicatedCentral = .error .expectedUseUnobserved
) :=
rfl

theorem data_manager_routing_general_independent : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in (Evidence.mk mixed none []).assess .expectedManager = .ok true
) :=
rfl

theorem data_manager_routing_no_bypass_independent : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in (Evidence.mk mediated none []).assess .dedicatedCentral = .ok false
) :=
rfl

theorem data_manager_routing_not_central : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in (Evidence.mk mixed (some false) []).assess .dedicatedCentral = .ok false
) :=
rfl

theorem data_manager_routing_shared_witness : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in ∀ (r : Routes Nat Nat) (d : Deployment Nat), DataAccessOutsideDedicatedCentralManager r d → DataAccessOutsideExpectedManager r
) :=
by intro r d h; exact CWE.dedicatedCentralAccess_implies_expectedManager h

theorem data_manager_routing_all_mediated : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in ∀ r : Routes Nat Nat, ¬ DataAccessOutsideExpectedManager r ↔ ∀ access ∈ r.accesses, r.expected ∈ access.2
) :=
by intro r; exact CWE.allAccessesMediated_iff

theorem data_manager_routing_decision_sound : (
open CWE CWE.DataManagerRouting CWE.DataManagerRouting.Examples in ∀ (e : Evidence Nat Nat) (rule : Rule) (d : Deployment Nat) (b : Bool), e.Compatible d → e.assess rule = .ok b → (b = true ↔ rule.meaning e.routes d)
) :=
by intro e rule d b compatible actual; exact e.assessed_iff d compatible actual

end VulnologyTests.Proofs.DataManagerRoutingExamples
