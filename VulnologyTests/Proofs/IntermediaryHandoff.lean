import Vulnology.CWE.IntermediaryHandoff

namespace VulnologyTests.Proofs.IntermediaryHandoff

theorem case_441_receipt_iff : (
open CWE CWE.Intermediary.Handoff in ∀ e : Evidence,
    e.check = true ↔ UnintendedProxyOrIntermediary e.model ()
) :=
CWE.Intermediary.Handoff.Evidence.check_iff

end VulnologyTests.Proofs.IntermediaryHandoff
