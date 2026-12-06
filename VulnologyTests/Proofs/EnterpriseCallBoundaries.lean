import Vulnology.CWE.EnterpriseCallBoundaries

namespace VulnologyTests.Proofs.EnterpriseCallBoundaries

theorem case_245_without_695 : (
open CWE CWE.EnterpriseCalls in let e := exampleCall .connection; J2EEDirectManagementOfConnections e.model e.use ∧ ¬ UseOfLowLevelFunctionality (e.spec .permitted true true) (e.model.direct .connection)
) :=
CWE.EnterpriseCalls.permitted_bypass .connection

theorem case_246_without_695 : (
open CWE CWE.EnterpriseCalls in let e := exampleCall .socket; J2EEDirectUseOfSockets e.model e.use ∧ ¬ UseOfLowLevelFunctionality (e.spec .permitted true true) (e.model.direct .socket)
) :=
CWE.EnterpriseCalls.permitted_bypass .socket

theorem case_577_without_695 : (
open CWE CWE.EnterpriseCalls in EJBUseOfSockets serverCall.model (serverCall.spec .prohibited true false) serverCall.use ∧ ¬ UseOfLowLevelFunctionality (serverCall.spec .prohibited true false) (serverCall.model.direct .socket)
) :=
CWE.EnterpriseCalls.bean_source_without_entry

theorem case_246_without_577 : (
open CWE CWE.EnterpriseCalls in J2EEDirectUseOfSockets clientCall.model clientCall.use ∧ ¬ EJBUseOfSockets clientCall.model (clientCall.spec .permitted true true) clientCall.use
) :=
CWE.EnterpriseCalls.direct_client_allowed

theorem case_577_without_246 : (
open CWE CWE.EnterpriseCalls in EJBUseOfSockets serverCall.model (serverCall.spec .prohibited true false) serverCall.use ∧ ¬ J2EEDirectUseOfSockets serverCall.model serverCall.use
) :=
CWE.EnterpriseCalls.bean_without_framework_alternative

theorem case_246_standard_guidance : (
open CWE CWE.EnterpriseCalls in ∃ p : ProtocolReview, p.needsScrutiny ∧ p.sharedGuidance ∧ p.confirmedIssues = []
) :=
CWE.EnterpriseCalls.standard_risk_without_confirmed_issue

theorem case_246_reviewed_custom : (
open CWE CWE.EnterpriseCalls in ∃ p : ProtocolReview, p.protocol = .custom ∧ ¬ p.needsScrutiny ∧ 1 ∈ p.confirmedIssues
) :=
CWE.EnterpriseCalls.reviewed_custom_can_have_issue

end VulnologyTests.Proofs.EnterpriseCallBoundaries
