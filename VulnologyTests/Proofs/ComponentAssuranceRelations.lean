import Vulnology.CWE.ComponentAssuranceRelations

namespace VulnologyTests.Proofs.ComponentAssuranceRelations

theorem case_1104_maintenance_required_for_trust : (
open CWE in ∀ {C A E : Type} {m : ComponentMaintenance C A} {t : ComponentTrust C E} {c e}, t.compositeUse c → t.expects c e → (t.sufficient c e → m.serviced c) → UseOfUnmaintainedThirdPartyComponent m c → RelianceOnInsufficientlyTrustworthyComponent t c
) :=
@CWE.unmaintained_component_with_assurance_requirement

theorem case_1104_independent_assurance_boundary : (
open CWE in ∃ (m : ComponentMaintenance Bool Unit) (t : ComponentTrust Bool Unit), t.compositeUse true ∧ UseOfUnmaintainedThirdPartyComponent m true ∧ ¬ RelianceOnInsufficientlyTrustworthyComponent t true
) :=
CWE.maintenance_without_trust_failure

end VulnologyTests.Proofs.ComponentAssuranceRelations
