import Vulnology.CWE.EnterpriseResourceCalls

namespace VulnologyTests.Proofs.EnterpriseResourceCalls

theorem case_245_to_695 : (
open CWE CWE.EnterpriseCalls in ∀ {C S T V Op : Type} [DecidableEq C] [DecidableEq T] {m : EnterpriseCalls.Model C S T V Op} {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}, J2EEDirectManagementOfConnections m use → use ∈ spec.uses → spec.required use → spec.policy.decision use = .ok .prohibited → UseOfLowLevelFunctionality spec (m.direct .connection)
) :=
fun bad entry applies rule => CWE.EnterpriseCalls.Model.bypass_to_695 bad entry applies rule

theorem case_246_to_695 : (
open CWE CWE.EnterpriseCalls in ∀ {C S T V Op : Type} [DecidableEq C] [DecidableEq T] {m : EnterpriseCalls.Model C S T V Op} {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}, J2EEDirectUseOfSockets m use → use ∈ spec.uses → spec.required use → spec.policy.decision use = .ok .prohibited → UseOfLowLevelFunctionality spec (m.direct .socket)
) :=
fun bad entry applies rule => CWE.EnterpriseCalls.Model.bypass_to_695 bad entry applies rule

theorem case_577_to_695 : (
open CWE CWE.EnterpriseCalls in ∀ {C S T V Op : Type} [DecidableEq C] [DecidableEq T] {m : EnterpriseCalls.Model C S T V Op} {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}, EJBUseOfSockets m spec use → use ∈ spec.uses → UseOfLowLevelFunctionality spec (m.direct .socket)
) :=
fun bad entry => CWE.EnterpriseCalls.Model.bean_to_695 bad entry

end VulnologyTests.Proofs.EnterpriseResourceCalls
