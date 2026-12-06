import Vulnology.CWE.StoredMemberSource

namespace VulnologyTests.Proofs.StoredMemberSource

theorem case_1070_default_stream_failure_equivalence : (
open CWE.StoredMembers.Source in ∀ r : Report, r.serializable = true → r.writeConsistent = true → ((r.evidence storedValues).meaning ↔ r.writeResult.succeeded = false)
) :=
CWE.StoredMembers.Source.stored_values_iff_write_rejected

end VulnologyTests.Proofs.StoredMemberSource
